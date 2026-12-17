#!/usr/bin/env python3
"""
Home Network Devices - helper
=============================

Lists every device on your network, including phones and laptops that a web
page can't see on its own, then opens the control page (wifi-devices.html,
keep it in the same folder as this file) with the full list.

    python3 wifi-helper.py          scan, then open the page in your browser
    python3 wifi-helper.py --list   just print the devices in this window

On Windows, run "py wifi-helper.py" (or "python wifi-helper.py").

Options
    --subnet 192.168.1.0/24   network to scan (default: the one this computer is on)
    --port 8765               port for the page; it only answers this computer
    --no-browser              don't open the browser
    --no-vendors              don't download the list of network-card makers

Needs only Python 3.8 or newer: no extra packages. The only internet request
it makes is a one-time download of the public list of network-card makers
(turn it off with --no-vendors).

How it finds devices: it sends a tiny packet to every address so your computer
asks "who has this address?" (ARP), which every awake device answers, even
phones with a firewall. It also listens for Bonjour/mDNS and UPnP
announcements, reads your router's name records, and checks which services
each device offers.
"""

import argparse
import base64
import concurrent.futures as cf
import html
import ipaddress
import json
import os
import platform
import random
import re
import select
import shutil
import socket
import ssl
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from collections import defaultdict
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

VERSION = '1.0'
HERE = os.path.dirname(os.path.abspath(__file__))
PAGE_FILE = os.path.join(HERE, 'wifi-devices.html')
DATA_DIR = os.path.join(os.path.expanduser('~'), '.home-network-devices')
VENDOR_FILE = os.path.join(DATA_DIR, 'mac-vendors.txt')
VENDOR_URLS = (
    'https://www.wireshark.org/download/automated/data/manuf',
    'https://standards-oui.ieee.org/oui/oui.txt',
)
SYSTEM = platform.system()
IS_WIN = SYSTEM == 'Windows'
IS_MAC = SYSTEM == 'Darwin'
NO_WINDOW = 0x08000000 if IS_WIN else 0  # stops ping/arp from flashing console windows on Windows
IPV4 = r'\b(?:\d{1,3}\.){3}\d{1,3}\b'
_ALLOW_LOOPBACK = False  # only for automated tests

# Ports that tell us what a device is.
PORTS = (22, 53, 80, 139, 443, 445, 548, 554, 631, 1400, 1883, 1925, 1926, 3000, 3001, 3389, 5000, 5001,
         6053, 6668, 7000, 8001, 8002, 8008, 8009, 8060, 8080, 8096, 8123, 8443, 9100, 9999, 32400,
         49153, 55443, 62078)

TYPE_LABELS = {
    'wled': 'WLED light strip', 'shelly': 'Shelly switch/dimmer', 'tasmota': 'Tasmota device',
    'esphome': 'ESPHome device', 'hue': 'Philips Hue Bridge', 'roku': 'Roku', 'samsung': 'Samsung TV',
    'philipstv': 'Philips TV', 'cast': 'Google Cast / Nest', 'sonos': 'Sonos speaker',
    'airplay': 'AirPlay device', 'plex': 'Plex server', 'jellyfin': 'Jellyfin server',
    'homeassistant': 'Home Assistant', 'wemo': 'Belkin Wemo', 'kasa': 'TP-Link Kasa',
    'yeelight': 'Yeelight bulb', 'printer': 'Printer', 'nas': 'NAS / server', 'router': 'Router',
    'phone': 'Phone/tablet/laptop', 'computer': 'Computer', 'console': 'Game console',
    'tv': 'Smart TV / streamer', 'speaker': 'Smart speaker', 'camera': 'Camera',
    'iot': 'Smart-home gadget', 'web': 'Has a web page', 'unknown': 'Unidentified',
}


def say(msg=''):
    print(msg, flush=True)


def run(cmd, timeout=15):
    """Run a system command and return its output ('' if it's missing or fails)."""
    try:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=timeout,
                           creationflags=NO_WINDOW)
    except (OSError, subprocess.SubprocessError):
        return ''
    return p.stdout.decode('oem' if IS_WIN else 'utf-8', 'replace')


# --------------------------------------------------------------------------- this computer's network

def local_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(('8.8.8.8', 53))  # only picks the outgoing network card; nothing is sent
        return s.getsockname()[0]
    except OSError:
        return None
    finally:
        s.close()


def prefix_length(ip):
    """Size of the local network (24 for the usual 255.255.255.0)."""
    try:
        if IS_WIN:
            out = run(['ipconfig'])
            m = re.search(re.escape(ip) + r'(?!\d)', out)
            if m:
                mask = re.search(r'(255\.\d{1,3}\.\d{1,3}\.\d{1,3})', out[m.end():m.end() + 400])
                if mask:
                    return ipaddress.ip_network('0.0.0.0/' + mask.group(1)).prefixlen
        elif IS_MAC:
            m = re.search(r'inet ' + re.escape(ip) + r' netmask 0x([0-9a-fA-F]{8})', run(['ifconfig']))
            if m:
                return bin(int(m.group(1), 16)).count('1')
        else:
            m = re.search(r'inet ' + re.escape(ip) + r'/(\d+)', run(['ip', '-o', '-f', 'inet', 'addr', 'show']))
            if m:
                return int(m.group(1))
    except (ValueError, OSError):
        pass
    return 24


def pick_network(me, cidr=None):
    if cidr:
        net = ipaddress.ip_network(cidr, strict=False)
        if net.version != 4 or net.num_addresses > 4096:
            raise ValueError('Give an IPv4 network of at most 4096 addresses, e.g. 192.168.1.0/24.')
        return net
    net = ipaddress.ip_network('%s/%d' % (me, prefix_length(me)), strict=False)
    if net.num_addresses > 1024:  # big office networks: stick to the nearby addresses to keep it quick
        net = ipaddress.ip_network(me + '/24', strict=False)
    return net


def default_gateway():
    commands = [['netstat', '-rn']] + ([] if IS_WIN else [['ip', 'route']])
    for cmd in commands:
        for line in run(cmd).splitlines():
            s = line.strip()
            if s.startswith(('default', '0.0.0.0')):
                ips = [x for x in re.findall(IPV4, s) if x != '0.0.0.0']
                if ips:
                    return ips[0]
    try:  # Linux without netstat or ip
        with open('/proc/net/route') as f:
            for line in f.readlines()[1:]:
                parts = line.split()
                if len(parts) > 2 and parts[1] == '00000000':
                    return socket.inet_ntoa(struct.pack('<I', int(parts[2], 16)))
    except (OSError, ValueError):
        pass
    return None


def lan_ip(value):
    """Only allow addresses on the local network (used for everything the page asks us to contact)."""
    try:
        ip = ipaddress.ip_address(str(value).strip())
    except ValueError:
        raise ValueError('Use the IP address of a device on your network, e.g. 192.168.1.20.')
    ok = (ip.version == 4 and (ip.is_private or ip.is_link_local) and not ip.is_multicast
          and not ip.is_unspecified and ip.packed[0] != 0 and str(ip) != '255.255.255.255')
    if ip.is_loopback and not _ALLOW_LOOPBACK:
        ok = False
    if not ok:
        raise ValueError('%s is not an address on your local network.' % ip)
    return str(ip)


# --------------------------------------------------------------------------- finding who is there

MAC_RE = re.compile(r'(?<![0-9A-Fa-f:-])((?:[0-9A-Fa-f]{1,2}[:-]){5}[0-9A-Fa-f]{1,2})(?![0-9A-Fa-f:-])')


def norm_mac(m):
    return ':'.join(p.zfill(2) for p in re.split('[:-]', m)).upper()


def arp_table():
    """IP -> MAC for every device this computer has talked to recently."""
    texts = [run(['arp', '-a'] if IS_WIN else ['arp', '-an'])]
    if not IS_WIN and not IS_MAC:
        texts.append(run(['ip', 'neigh']))
        try:
            with open('/proc/net/arp') as f:
                texts.append(f.read())
        except OSError:
            pass
    table = {}
    for text in texts:
        for line in text.splitlines():
            ip, mac = re.search(IPV4, line), MAC_RE.search(line)
            if not ip or not mac:
                continue
            mac = norm_mac(mac.group(1))
            if mac in ('00:00:00:00:00:00', 'FF:FF:FF:FF:FF:FF') or int(mac[:2], 16) & 1:  # empty, broadcast, multicast
                continue
            table[ip.group(0)] = mac
    return table


HAVE_PING = shutil.which('ping') is not None


def wake(ip):
    """Any packet makes the computer look the device up (ARP), and awake devices always answer that."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.sendto(b'\0', (ip, 9))
    except OSError:
        pass


def ping(ip, timeout_ms=900):
    if not HAVE_PING:
        return tcp_alive(ip)
    if IS_WIN:
        cmd = ['ping', '-n', '1', '-w', str(timeout_ms), ip]
    elif IS_MAC:
        cmd = ['ping', '-c', '1', '-W', str(timeout_ms), ip]
    else:
        cmd = ['ping', '-c', '1', '-W', str(max(1, round(timeout_ms / 1000))), ip]
    try:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                           timeout=timeout_ms / 1000 + 3, creationflags=NO_WINDOW)
    except (OSError, subprocess.SubprocessError):
        return False
    return b'ttl=' in p.stdout.lower()  # a real reply; Windows also "succeeds" on unreachable messages


def tcp_alive(ip, timeout=0.8):
    """Fallback when there's no ping command: a refused connection still proves someone is there."""
    for port in (80, 443):
        try:
            with socket.create_connection((ip, port), timeout=timeout):
                return True
        except ConnectionRefusedError:
            return True
        except OSError:
            continue
    return False


def port_open(ip, port, timeout=0.7):
    try:
        with socket.create_connection((ip, port), timeout=timeout):
            return True
    except OSError:
        return False


def reverse_name(ip):
    try:
        name = socket.gethostbyaddr(ip)[0]
    except (OSError, UnicodeError):
        return None
    return None if not name or name == ip else name


def clean_host(name):
    if not name or re.fullmatch(IPV4, name):
        return None
    first = name.split('.')[0]
    if re.fullmatch(r'(\d+-){3}\d+|(host|dhcp|ip|client)-?\d+|localhost|unknown', first, re.I):
        return None
    return first or None


# --------------------------------------------------------------------------- Bonjour / mDNS

MDNS_GROUP = '224.0.0.251'
QTYPE_A, QTYPE_PTR, QTYPE_TXT, QTYPE_SRV = 1, 12, 16, 33
MDNS_TYPES = (
    '_googlecast._tcp', '_airplay._tcp', '_raop._tcp', '_companion-link._tcp', '_device-info._tcp',
    '_apple-mobdev2._tcp', '_hap._tcp', '_homekit._tcp', '_matter._tcp', '_matterc._udp', '_meshcop._udp',
    '_spotify-connect._tcp', '_sonos._tcp', '_hue._tcp', '_esphomelib._tcp', '_shelly._tcp', '_wled._tcp',
    '_home-assistant._tcp', '_http._tcp', '_ipp._tcp', '_ipps._tcp', '_printer._tcp', '_pdl-datastream._tcp',
    '_scanner._tcp', '_uscan._tcp', '_smb._tcp', '_afpovertcp._tcp', '_adisk._tcp', '_workstation._tcp',
    '_ssh._tcp', '_sftp-ssh._tcp', '_rfb._tcp', '_androidtvremote2._tcp', '_amzn-wplay._tcp',
    '_plexmediasvr._tcp', '_axis-video._tcp', '_rtsp._tcp', '_nanoleafapi._tcp', '_elg._tcp', '_miio._udp',
    '_mediaremotetv._tcp', '_touch-able._tcp', '_viziocast._tcp', '_sleep-proxy._udp',
)
TXT_KEYS = {'fn', 'md', 'model', 'am', 'rpmd', 'ty', 'product', 'gen', 'app', 'bridgeid', 'modelid',
            'friendly_name', 'version', 'platform', 'ci', 'board', 'manufacturer'}


def dns_query(name, qtype):
    labels = b''.join(bytes([len(p.encode())]) + p.encode() for p in name.rstrip('.').split('.'))
    return struct.pack('!HHHHHH', random.randint(1, 0xFFFF), 0, 1, 0, 0, 0) + labels + b'\0' + struct.pack('!HH', qtype, 1)


def _read_name(data, off):
    labels, end, jumps = [], None, 0
    while True:
        if off >= len(data):
            raise ValueError('truncated name')
        n = data[off]
        if n == 0:
            off += 1
            break
        if n & 0xC0 == 0xC0:
            if end is None:
                end = off + 2
            off = ((n & 0x3F) << 8) | data[off + 1]
            jumps += 1
            if jumps > 30:
                raise ValueError('name loop')
            continue
        labels.append(data[off + 1:off + 1 + n].decode('utf-8', 'replace'))
        off += 1 + n
    return '.'.join(labels), (end if end is not None else off)


def parse_dns(data):
    """Records of an mDNS answer as (name, type, value); questions and other packets give []."""
    if len(data) < 12:
        return []
    flags, qd, an, ns, ar = struct.unpack('!HHHHH', data[2:12])
    if not flags & 0x8000:  # not a response
        return []
    off = 12
    for _ in range(qd):
        off = _read_name(data, off)[1] + 4
    out = []
    for _ in range(an + ns + ar):
        name, off = _read_name(data, off)
        rtype, _cls, _ttl, rdlen = struct.unpack('!HHIH', data[off:off + 10])
        off += 10
        rd_off, rd = off, data[off:off + rdlen]
        off += rdlen
        if rtype == QTYPE_A and rdlen == 4:
            out.append((name, rtype, socket.inet_ntoa(rd)))
        elif rtype == QTYPE_PTR:
            out.append((name, rtype, _read_name(data, rd_off)[0]))
        elif rtype == QTYPE_SRV and rdlen >= 7:
            port = struct.unpack('!H', rd[4:6])[0]
            out.append((name, rtype, (port, _read_name(data, rd_off + 6)[0])))
        elif rtype == QTYPE_TXT:
            txt, i = {}, 0
            while i < len(rd):
                n = rd[i]
                k, _, v = rd[i + 1:i + 1 + n].decode('utf-8', 'replace').partition('=')
                if k:
                    txt[k.lower()] = v
                i += 1 + n
            out.append((name, rtype, txt))
    return out


def _udp_socket(me, group=None):
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    if group:
        if hasattr(socket, 'SO_REUSEPORT'):
            try:
                s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
            except OSError:
                pass
        s.bind(('', group[1]))
        s.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP,
                     struct.pack('4s4s', socket.inet_aton(group[0]), socket.inet_aton(me)))
    else:
        s.bind(('', 0))
    try:
        s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(me))
    except OSError:
        pass
    s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 255)
    return s


def _collect(socks, seconds, sink):
    end = time.time() + seconds
    while True:
        remaining = end - time.time()
        if remaining <= 0:
            return
        try:
            ready, _, _ = select.select(socks, [], [], remaining)
        except (OSError, ValueError):
            return
        for s in ready:
            try:
                data, addr = s.recvfrom(9000)
            except OSError:
                continue
            sink(data, addr)


def mdns_discover(me, wait=2.5):
    """Ask for the common Bonjour services and return {ip: {services, names, txt, hosts}}."""
    records = []
    socks = []
    try:
        socks.append(_udp_socket(me))  # replies come straight back to this socket ("legacy" queries)
    except OSError:
        return {}
    try:
        socks.append(_udp_socket(me, (MDNS_GROUP, 5353)))  # also hear the normal multicast answers
    except OSError:
        pass

    def sink(data, addr):
        try:
            records.extend((addr[0],) + r for r in parse_dns(data))
        except (ValueError, IndexError, struct.error):
            pass

    def ask(questions):
        for name, qtype in questions:
            pkt = dns_query(name, qtype)
            for s in socks:
                try:
                    s.sendto(pkt, (MDNS_GROUP, 5353))
                except OSError:
                    pass

    try:
        ask([('_services._dns-sd._udp.local', QTYPE_PTR)] + [(t + '.local', QTYPE_PTR) for t in MDNS_TYPES])
        _collect(socks, wait, sink)
        # Second round: service types we didn't know about, and details missing from the first answers.
        known = {t.lower() + '.local' for t in MDNS_TYPES}
        q = [(v, QTYPE_PTR) for v in sorted({v for (_, n, t, v) in records if t == QTYPE_PTR and
             n.lower() == '_services._dns-sd._udp.local' and v.lower() not in known})][:40]
        have_srv = {n.lower() for (_, n, t, _) in records if t == QTYPE_SRV}
        q += [(v, QTYPE_SRV) for v in sorted({v for (_, n, t, v) in records if t == QTYPE_PTR and
              n.lower() != '_services._dns-sd._udp.local'}) if v.lower() not in have_srv][:80]
        have_a = {n.lower() for (_, n, t, _) in records if t == QTYPE_A}
        q += [(h, QTYPE_A) for h in sorted({v[1] for (_, _, t, v) in records if t == QTYPE_SRV})
              if h.lower() not in have_a][:80]
        if q:
            ask(q)
            _collect(socks, 1.5, sink)
    finally:
        for s in socks:
            s.close()
    return digest_mdns(records)


def digest_mdns(records):
    ptr, srv, txt, addr, src_of = defaultdict(set), {}, defaultdict(dict), {}, {}
    for src, name, rtype, value in records:
        key = name.lower()
        if rtype == QTYPE_PTR:
            ptr[key].add(value)
            src_of.setdefault(value.lower(), src)
        elif rtype == QTYPE_SRV:
            srv[key] = (value[0], value[1].lower())
            src_of[key] = src
        elif rtype == QTYPE_TXT:
            txt[key].update(value)
        elif rtype == QTYPE_A:
            addr[key] = value
    out = {}
    for stype, instances in ptr.items():
        if stype == '_services._dns-sd._udp.local':
            continue
        short = stype.split('.')[0].lstrip('_')
        for inst in instances:
            il = inst.lower()
            host = srv.get(il, (None, None))[1]
            ip = (addr.get(host) if host else None) or src_of.get(il)
            if not ip:
                continue
            e = out.setdefault(ip, {'services': set(), 'names': {}, 'txt': {}, 'hosts': set()})
            e['services'].add(short)
            label = inst[:-(len(stype) + 1)] if il.endswith('.' + stype) else inst.split('.')[0]
            e['names'].setdefault(short, label)
            e['txt'].update({k: v for k, v in txt.get(il, {}).items() if k in TXT_KEYS and v})
            if host:
                e['hosts'].add(host[:-6] if host.endswith('.local') else host)
    return out


# --------------------------------------------------------------------------- UPnP / SSDP

SSDP_TARGETS = ('ssdp:all', 'upnp:rootdevice', 'roku:ecp', 'urn:dial-multiscreen-org:service:dial:1')


def ssdp_discover(me, wait=3.0):
    """Ask UPnP devices to announce themselves; returns {ip: {st, server, info}}."""
    found = {}
    try:
        s = _udp_socket(me)
        s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 2)
    except OSError:
        return {}
    try:
        for st in SSDP_TARGETS:
            msg = ('M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: "ssdp:discover"\r\n'
                   'MX: 2\r\nST: %s\r\n\r\n' % st).encode()
            for _ in range(2):
                try:
                    s.sendto(msg, ('239.255.255.250', 1900))
                except OSError:
                    pass

        def sink(data, a):
            lines = data.decode('utf-8', 'replace').split('\r\n')
            headers = {}
            for line in lines[1:]:
                k, sep, v = line.partition(':')
                if sep:
                    headers[k.strip().upper()] = v.strip()
            e = found.setdefault(a[0], {'st': set(), 'server': None, 'locations': []})
            st = headers.get('ST') or headers.get('NT')
            if st:
                e['st'].add(st)
            e['server'] = e['server'] or headers.get('SERVER')
            loc = headers.get('LOCATION')
            if loc and loc not in e['locations']:
                e['locations'].append(loc)

        _collect([s], wait, sink)
    finally:
        s.close()

    def describe(ip):
        e = found[ip]
        info = {}
        for loc in e['locations'][:3]:
            u = urllib.parse.urlparse(loc)
            if u.scheme != 'http' or u.hostname != ip:
                continue
            status, _, data = http_request(loc, timeout=2.5, limit=400000)
            if status != 200:
                continue
            x = data.decode('utf-8', 'replace')
            for tag in ('friendlyName', 'manufacturer', 'modelName', 'modelNumber', 'modelDescription',
                        'deviceType', 'roomName'):
                if tag not in info:
                    v = xml_tag(x, tag)
                    if v:
                        info[tag] = v
            if 'friendlyName' in info and 'manufacturer' in info:
                break
        e['info'] = info

    with cf.ThreadPoolExecutor(16) as ex:
        list(ex.map(describe, list(found)))
    return found


def xml_tag(text, tag):
    m = re.search(r'<(?:\w+:)?%s\b[^>]*>([^<]*)</' % tag, text or '')
    return html.unescape(m.group(1)).strip() or None if m else None


# --------------------------------------------------------------------------- talking to devices

class _SameHostRedirect(urllib.request.HTTPRedirectHandler):
    """Follow redirects only within the same device; never off to the internet."""
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if urllib.parse.urlparse(newurl).hostname != urllib.parse.urlparse(req.full_url).hostname:
            return None
        return super().redirect_request(req, fp, code, msg, headers, newurl)


# Local devices are contacted directly, never through a proxy configured on this computer.
LAN_OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}), _SameHostRedirect)


def http_request(url, method='GET', headers=None, body=None, timeout=2.5, limit=2000000):
    if isinstance(body, str):
        body = body.encode('utf-8')
    req = urllib.request.Request(url, data=body, method=method, headers=headers or {})
    try:
        with LAN_OPENER.open(req, timeout=timeout) as r:
            return r.status, r.headers.get('Content-Type', ''), r.read(limit)
    except urllib.error.HTTPError as e:
        try:
            data = e.read(limit)
        except Exception:
            data = b''
        return e.code, (e.headers.get('Content-Type', '') if e.headers else ''), data
    except Exception:
        return None, '', b''


def get_json(url, timeout=2.5):
    status, _, data = http_request(url, timeout=timeout)
    if status != 200:
        return None
    try:
        return json.loads(data.decode('utf-8', 'replace'))
    except ValueError:
        return None


def get_text(url, timeout=2.5):
    status, _, data = http_request(url, timeout=timeout)
    return data.decode('utf-8', 'replace') if status == 200 else None


def page_title(ip):
    status, _, data = http_request('http://%s/' % ip, timeout=2.5, limit=200000)
    m = re.search(rb'<title[^>]*>(.*?)</title>', data or b'', re.I | re.S)
    if not m:
        return None
    t = re.sub(r'\s+', ' ', html.unescape(m.group(1).decode('utf-8', 'replace'))).strip()
    if not t or t.lower() in ('login', 'log in', 'index', 'home', 'redirect', 'redirecting', 'loading', 'document',
                              'web server', '404 not found', 'not found', 'untitled', 'welcome'):
        return None
    return t[:80]


def tcp_exchange(host, port, payload, mode='until-close', timeout=3.0):
    """Send bytes to a device and read the answer. mode: none, line, length-prefixed, until-close."""
    deadline = [time.time() + timeout]
    with socket.create_connection((host, port), timeout=timeout) as s:
        if payload:
            s.sendall(payload)
        if mode == 'none':
            return b''

        def recv():
            remaining = deadline[0] - time.time()
            if remaining <= 0:
                raise socket.timeout()
            s.settimeout(remaining)
            return s.recv(65536)

        buf = b''
        try:
            if mode == 'length-prefixed':
                while len(buf) < 4:
                    chunk = recv()
                    if not chunk:
                        return b''
                    buf += chunk
                need = 4 + min(struct.unpack('>I', buf[:4])[0], 1000000)
                while len(buf) < need:
                    chunk = recv()
                    if not chunk:
                        break
                    buf += chunk
                return buf[4:need]
            while len(buf) < 1000000:
                chunk = recv()
                if not chunk:
                    break
                buf += chunk
                if mode == 'line' and b'\n' in buf:
                    deadline[0] = min(deadline[0], time.time() + 0.25)  # take any lines that follow right away
        except OSError:
            pass
        return buf


def kasa_encrypt(text):
    key, out = 171, bytearray()
    for c in text.encode('utf-8'):
        key ^= c
        out.append(key)
    return struct.pack('>I', len(out)) + bytes(out)


def kasa_decrypt(data):
    key, out = 171, bytearray()
    for c in data:
        out.append(c ^ key)
        key = c
    return out.decode('utf-8', 'replace')


def kasa_info(ip):
    try:
        data = tcp_exchange(ip, 9999, kasa_encrypt(json.dumps({'system': {'get_sysinfo': {}}})), 'length-prefixed', 3)
        return json.loads(kasa_decrypt(data))['system']['get_sysinfo'] if data else None
    except (OSError, ValueError, KeyError, TypeError):
        return None


# --------------------------------------------------------------------------- Google Cast (Chromecast, Google TV, Nest)

NS_CONN = 'urn:x-cast:com.google.cast.tp.connection'
NS_HEARTBEAT = 'urn:x-cast:com.google.cast.tp.heartbeat'
NS_RECEIVER = 'urn:x-cast:com.google.cast.receiver'
NS_MEDIA = 'urn:x-cast:com.google.cast.media'


def _varint(n):
    out = bytearray()
    while True:
        b, n = n & 0x7F, n >> 7
        out.append(b | 0x80 if n else b)
        if not n:
            return bytes(out)


def _read_varint(buf, i):
    value = shift = 0
    while True:
        b = buf[i]
        i += 1
        value |= (b & 0x7F) << shift
        shift += 7
        if not b & 0x80:
            return value, i


def cast_encode(src, dst, namespace, payload):
    def text(field, value):
        data = value.encode('utf-8')
        return _varint(field << 3 | 2) + _varint(len(data)) + data
    msg = (_varint(1 << 3) + _varint(0) + text(2, src) + text(3, dst) + text(4, namespace)
           + _varint(5 << 3) + _varint(0) + text(6, json.dumps(payload)))
    return struct.pack('>I', len(msg)) + msg


def cast_decode(msg):
    fields, i = {}, 0
    while i < len(msg):
        key, i = _read_varint(msg, i)
        field, wire = key >> 3, key & 7
        if wire == 0:
            _, i = _read_varint(msg, i)
        elif wire == 2:
            n, i = _read_varint(msg, i)
            fields[field] = msg[i:i + n]
            i += n
        elif wire == 1:
            i += 8
        elif wire == 5:
            i += 4
        else:
            break
    payload = fields.get(6, b'').decode('utf-8', 'replace')
    try:
        data = json.loads(payload) if payload else {}
    except ValueError:
        data = {}
    return {'src': fields.get(2, b'').decode('utf-8', 'replace'), 'ns': fields.get(4, b'').decode('utf-8', 'replace'),
            'data': data if isinstance(data, dict) else {}}


class CastClient:
    """Speaks the Google Cast protocol, the same way your phone or Chrome controls a Chromecast."""

    def __init__(self, ip, timeout=6.0):
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        # Cast devices identify with their own self-signed certificate, so every Cast app connects without
        # checking it. Only ever used for addresses on the local network.
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        self.sock = ctx.wrap_socket(socket.create_connection((ip, 8009), timeout=timeout))
        self.sock.settimeout(timeout)
        self.request_id = 0
        self.connected = set()
        self._connect('receiver-0')

    def close(self):
        try:
            self.sock.close()
        except OSError:
            pass

    def _send(self, dst, namespace, payload):
        self.sock.sendall(cast_encode('sender-0', dst, namespace, payload))

    def _connect(self, dst):
        if dst not in self.connected:
            self._send(dst, NS_CONN, {'type': 'CONNECT'})
            self.connected.add(dst)

    def _read(self, n):
        buf = b''
        while len(buf) < n:
            chunk = self.sock.recv(n - len(buf))
            if not chunk:
                raise ConnectionError('The device closed the connection.')
            buf += chunk
        return buf

    def _receive(self):
        size = struct.unpack('>I', self._read(4))[0]
        if size > 2000000:
            raise ConnectionError('Unexpected answer from the device.')
        m = cast_decode(self._read(size))
        if m['ns'] == NS_HEARTBEAT and m['data'].get('type') == 'PING':
            self._send(m['src'] or 'receiver-0', NS_HEARTBEAT, {'type': 'PONG'})
        return m

    def request(self, dst, namespace, payload, timeout=6.0):
        self._connect(dst)
        self.request_id += 1
        self._send(dst, namespace, dict(payload, requestId=self.request_id))
        end = time.time() + timeout
        while time.time() < end:
            m = self._receive()
            if m['data'].get('requestId') == self.request_id:
                return m['data']
        raise TimeoutError('The device didn’t answer.')

    def status(self):
        r = self.request('receiver-0', NS_RECEIVER, {'type': 'GET_STATUS'})
        st = r.get('status') or {}
        vol = st.get('volume') or {}
        out = {'volume': round((vol.get('level') or 0) * 100), 'muted': bool(vol.get('muted')), 'app': None, 'media': None}
        app = next((a for a in st.get('applications') or [] if not a.get('isIdleScreen')), None)
        if not app:
            return out
        out['app'] = {'name': app.get('displayName'), 'text': app.get('statusText'), 'sessionId': app.get('sessionId'),
                      'transportId': app.get('transportId')}
        if app.get('transportId'):
            try:
                m = self.request(app['transportId'], NS_MEDIA, {'type': 'GET_STATUS'}, timeout=4)
                ms = (m.get('status') or [None])[0]
                if ms:
                    media = ms.get('media') or {}
                    meta = media.get('metadata') or {}
                    out['media'] = {'sessionId': ms.get('mediaSessionId'), 'state': ms.get('playerState'),
                                    'title': meta.get('title'),
                                    'subtitle': meta.get('subtitle') or meta.get('artist') or meta.get('seriesTitle'),
                                    'time': ms.get('currentTime'), 'duration': media.get('duration')}
            except (OSError, TimeoutError, ValueError):
                pass
        return out


def cast_command(ip, action, value=None):
    c = CastClient(ip)
    try:
        st = c.status()
        app, media = st['app'], st['media']
        if action == 'volume':
            c.request('receiver-0', NS_RECEIVER, {'type': 'SET_VOLUME', 'volume': {'level': max(0.0, min(100.0, float(value))) / 100}})
        elif action == 'mute':
            c.request('receiver-0', NS_RECEIVER, {'type': 'SET_VOLUME', 'volume': {'muted': bool(value)}})
        elif action == 'quit':
            if not app:
                raise ValueError('Nothing is playing.')
            c.request('receiver-0', NS_RECEIVER, {'type': 'STOP', 'sessionId': app['sessionId']})
        elif action in ('play', 'pause', 'stop', 'seek', 'next', 'previous'):
            if not media or not media.get('sessionId'):
                raise ValueError('Nothing is playing that can be controlled from here.')
            base = {'mediaSessionId': media['sessionId']}
            if action == 'seek':
                attempts = [dict(base, type='SEEK', currentTime=max(0.0, (media.get('time') or 0) + float(value)))]
            elif action in ('next', 'previous'):
                step = 1 if action == 'next' else -1
                attempts = [dict(base, type='QUEUE_UPDATE', jump=step),
                            dict(base, type='QUEUE_NEXT' if step == 1 else 'QUEUE_PREV')]
            else:
                attempts = [dict(base, type=action.upper())]
            for payload in attempts:
                r = c.request(app['transportId'], NS_MEDIA, payload)
                if r.get('type') not in ('INVALID_REQUEST', 'INVALID_PLAYER_STATE', 'LOAD_FAILED', 'ERROR'):
                    break
            else:
                if action in ('next', 'previous'):
                    raise ValueError('This app doesn’t let other devices skip. Try the +30 s button instead.')
                raise ValueError('The app on the device refused that.')
        elif action != 'status':
            raise ValueError('Unknown action.')
        if action != 'status':
            time.sleep(0.4)
            st = c.status()
        return st
    finally:
        c.close()


# --------------------------------------------------------------------------- MAC address makers

def short_vendor(name):
    n = re.sub(r'\s*\(.*?\)', '', name).split(',')[0]
    n = re.sub(r'\b(Co|Corp|Corporation|Inc|Incorporated|Ltd|Limited|LLC|GmbH|AG|S\.?A|B\.?V|Technologies|Technology|'
               r'Electronics|Communications|International|Industrial|Holdings|Trading)\b\.?', '', n, flags=re.I)
    return re.sub(r'\s+', ' ', n).strip(' .-') or name.strip()


def parse_vendor_file(text):
    table = {}
    for line in text.splitlines():
        m = re.match(r'^([0-9A-Fa-f]{2})-([0-9A-Fa-f]{2})-([0-9A-Fa-f]{2})\s+\(hex\)\s+(.+?)\s*$', line)  # IEEE oui.txt
        if m:
            table[(m.group(1) + m.group(2) + m.group(3)).upper()] = m.group(4)
            continue
        m = re.match(r'^([0-9A-Fa-f]{2}(?::[0-9A-Fa-f]{2}){2,5})(?:/(\d+))?\t([^\t]+)(?:\t(.+))?$', line)  # Wireshark manuf
        if m:
            hexes = m.group(1).replace(':', '').upper()
            digits = int(m.group(2)) // 4 if m.group(2) else len(hexes)
            table[hexes[:digits]] = (m.group(4) or m.group(3)).strip()
    return table


class Vendors:
    def __init__(self):
        self.table = {}

    def load(self, allow_download):
        fresh = os.path.exists(VENDOR_FILE) and time.time() - os.path.getmtime(VENDOR_FILE) < 120 * 86400
        if not fresh and allow_download:
            say('Downloading the list of network-card makers (only needed once)...')
            for url in VENDOR_URLS:
                try:
                    req = urllib.request.Request(url, headers={'User-Agent': 'Mozilla/5.0 (home network helper)'})
                    with urllib.request.urlopen(req, timeout=30) as r:
                        data = r.read()
                    if len(data) > 100000 and parse_vendor_file(data[:200000].decode('utf-8', 'replace')):
                        os.makedirs(DATA_DIR, exist_ok=True)
                        with open(VENDOR_FILE + '.tmp', 'wb') as f:
                            f.write(data)
                        os.replace(VENDOR_FILE + '.tmp', VENDOR_FILE)
                        break
                except Exception:
                    continue
            else:
                say('  Could not download it; device makers will be missing. That is fine.')
        if os.path.exists(VENDOR_FILE):
            try:
                with open(VENDOR_FILE, encoding='utf-8', errors='replace') as f:
                    self.table = parse_vendor_file(f.read())
            except OSError:
                pass

    def lookup(self, mac):
        """Full company name for a MAC address, or None."""
        if not mac or not self.table:
            return None
        h = mac.replace(':', '').upper()
        for n in (9, 7, 6):
            v = self.table.get(h[:n])
            if v:
                return v
        return None


# --------------------------------------------------------------------------- deciding what each device is

APPLE_MODEL = re.compile(r'^(iPhone|iPad|iPod|Watch|AppleTV|AudioAccessory|MacBookAir|MacBookPro|MacBook|iMac|Macmini|MacPro|Mac)\d')
APPLE_NAMES = {'iPhone': 'iPhone', 'iPad': 'iPad', 'iPod': 'iPod', 'Watch': 'Apple Watch', 'AppleTV': 'Apple TV',
               'AudioAccessory': 'HomePod', 'MacBookAir': 'MacBook Air', 'MacBookPro': 'MacBook Pro', 'MacBook': 'MacBook',
               'iMac': 'iMac', 'Macmini': 'Mac mini', 'MacPro': 'Mac Pro', 'Mac': 'Mac'}
PRINTER_SERVICES = {'ipp', 'ipps', 'printer', 'pdl-datastream', 'scanner', 'uscan'}
COMPUTER_SERVICES = {'smb', 'workstation', 'rfb', 'afpovertcp', 'adisk', 'ssh', 'sftp-ssh'}
HOST_HINTS = (
    (r'tasmota', 'tasmota'), (r'^shelly', 'shelly'), (r'^wled', 'wled'), (r'esphome', 'esphome'),
    (r'iphone|ipad|android|galaxy|pixel|oneplus|redmi|xiaomi|huawei|oppo|vivo|motorola|moto-|honor', 'phone'),
    (r'macbook|imac|mac-?mini|^desktop-|^laptop-|thinkpad|surface|raspberrypi|ubuntu|debian|-pc$|^pc-', 'computer'),
    (r'chromecast|google-?home|google-?nest|nest-?(mini|hub|audio)', 'cast'), (r'roku', 'roku'), (r'sonos', 'sonos'),
    (r'^echo|amazon-|kindle|fire-?tv', 'speaker'),
    (r'^brw|^brn|printer|epson|canon|^hp[0-9a-f]{6}|laserjet|officejet|deskjet', 'printer'),
    (r'xbox|playstation|^ps[345]\b|nintendo', 'console'),
    (r'bravia|webos|samsung-?tv|smart-?tv|androidtv|tizen|-tv$|^tv-', 'tv'),
    (r'\bcam|^ipc|doorbell|^ring-', 'camera'), (r'yeelink|yeelight', 'yeelight'), (r'^hs1\d\d|^kp\d\d\d|kasa', 'kasa'),
    (r'^esp[-_]|esp32|esp8266|tuya|tapo|^lwip', 'iot'),
)
VENDOR_HINTS = (
    ('camera', ('hikvision', 'dahua', 'reolink', 'ezviz', 'amcrest', 'wyze', 'arlo', 'ring', 'axis communications',
                'foscam', 'uniview', 'blink')),
    ('iot', ('espressif', 'tuya', 'beken', 'nest labs', 'ecobee', 'lifx', 'wiz connected', 'signify', 'meross',
             'itead', 'broadlink', 'chamberlain', 'irobot', 'tado', 'netatmo', 'roborock', 'ecovacs', 'shelly',
             'allterco', 'silicon labs', 'gaoshengda')),
    ('console', ('nintendo', 'sony interactive', 'valve')),
    ('printer', ('brother', 'canon', 'seiko epson', 'epson', 'lexmark', 'kyocera', 'xerox', 'ricoh', 'hp inc')),
    ('nas', ('synology', 'qnap', 'western digital', 'asustor')),
    ('tv', ('roku', 'vizio', 'tcl king', 'hisense', 'lg electronics', 'sony visual', 'skyworth')),
    ('speaker', ('amazon', 'google', 'bose', 'harman', 'denon', 'yamaha', 'bang & olufsen', 'sonos')),
    ('computer', ('raspberry pi', 'intel', 'liteon', 'lite-on', 'azurewave', 'hon hai', 'foxconn', 'dell', 'lenovo',
                  'asustek', 'hewlett packard', 'microsoft', 'realtek', 'chicony', 'quanta', 'compal', 'wistron',
                  'giga-byte', 'micro-star', 'rivet networks')),
    ('phone', ('apple', 'samsung', 'xiaomi', 'oneplus', 'oppo', 'vivo mobile', 'huawei', 'honor device', 'motorola',
               'realme', 'nothing technology', 'fairphone', 'hmd global', 'htc')),
)


def _hint(text, table):
    for kind, words in table:
        for w in ([words] if isinstance(words, str) else words):
            if re.search(r'\b' + w if table is VENDOR_HINTS else w, text):
                return kind
    return None


def _first_word_hint(host):
    for pattern, kind in HOST_HINTS:
        if re.search(pattern, host):
            return kind
    return None


def classify(ip, ctx, ports, md, up, api, hints, title, vendor, random_mac, hostname):
    P, S = set(ports), set(md.get('services', ()))
    txt, names = md.get('txt', {}), md.get('names', {})
    upi = (up or {}).get('info') or {}
    upnp_text = ' '.join(str(upi.get(k, '')) for k in ('manufacturer', 'modelName', 'friendlyName', 'deviceType')).lower()
    upnp_text += ' ' + ((up or {}).get('server') or '').lower()
    sts = ' '.join((up or {}).get('st', ())).lower()
    vend = (vendor or '').lower()
    host = (hostname or '').lower()
    apple = next((txt[k] for k in ('model', 'am', 'rpmd') if APPLE_MODEL.match(txt.get(k, ''))), None)

    def kind():
        if api:
            return api['type']
        if ip == ctx.gateway or 'internetgatewaydevice' in sts or 'internetgatewaydevice' in upnp_text:
            return 'router'
        if ip == ctx.me:
            return 'computer'
        if 'esphomelib' in S or 6053 in P:
            return 'esphome'
        for svc in ('shelly', 'hue', 'wled'):
            if svc in S:
                return svc
        if 8060 in P or 'roku:ecp' in sts:
            return 'roku'
        if 'sonos' in S or 1400 in P:
            return 'sonos'
        if 'googlecast' in S or 8008 in P or 8009 in P:
            return 'cast'
        if 'home-assistant' in S or 8123 in P:
            return 'homeassistant'
        if 'plexmediasvr' in S or 32400 in P:
            return 'plex'
        if 8096 in P:
            return 'jellyfin'
        if 8001 in P or 8002 in P:
            return 'samsung'
        if 1925 in P or 1926 in P:
            return 'philipstv'
        if 9999 in P:
            return 'kasa'
        if 55443 in P:
            return 'yeelight'
        if apple:
            if apple.startswith(('AppleTV', 'AudioAccessory')):
                return 'airplay'
            return 'phone' if apple.startswith(('iPhone', 'iPad', 'iPod', 'Watch')) else 'computer'
        if 62078 in P:
            return 'phone'
        if S & PRINTER_SERVICES or 631 in P or 9100 in P:
            return 'printer'
        if 'belkin' in vend or 'belkin' in upnp_text:
            return 'wemo'
        if 'amzn-wplay' in S or 'androidtvremote2' in S or 'dial-multiscreen' in sts:
            return 'tv'
        if (3000 in P or 3001 in P) and ('lg' in upnp_text.split() or 'lg electronics' in vend):
            return 'tv'
        if 'airplay' in S or 'raop' in S:
            return 'airplay'
        if re.search(r'synology|qnap|western digital|asustor|\bnas\b', vend + ' ' + upnp_text):
            return 'nas'
        if 554 in P or S & {'axis-video', 'rtsp'}:
            return 'camera'
        h = _first_word_hint(host)
        if h:
            return h
        if S & {'hap', 'homekit', 'matter', 'matterc', 'nanoleafapi', 'elg', 'miio'}:
            return 'iot'
        if S & COMPUTER_SERVICES or P & {445, 139, 3389, 548}:
            return 'computer'
        v = _hint(vend, VENDOR_HINTS)
        if v:
            return v
        if 22 in P:
            return 'computer'
        if random_mac:
            return 'phone'
        if P & {80, 443, 8080, 8443}:
            return 'web'
        return 'unknown'

    t = kind()

    def clean_instance(svc, label):
        if svc in ('raop', 'sonos') and '@' in label:
            label = label.split('@', 1)[1]
        if svc == 'workstation':
            label = re.sub(r'\s*\[[0-9a-f:]+\]$', '', label, flags=re.I)
        return label.strip() or None

    name = (api or {}).get('name') or hints.get('name') or txt.get('fn') or txt.get('friendly_name') or upi.get('roomName')
    if not name:
        for svc in ('device-info', 'companion-link', 'airplay', 'raop', 'spotify-connect', 'hap', 'esphomelib', 'ipp',
                    'printer', 'smb', 'workstation', 'afpovertcp', 'sonos'):
            if svc in names and clean_instance(svc, names[svc]):
                name = clean_instance(svc, names[svc])
                break
    if not name and upi.get('friendlyName'):
        name = re.sub(r'^\[\w+\]\s*', '', upi['friendlyName'])
    name = name or clean_host(hostname) or (next(iter(names.values())) if names else None)

    maker = short_vendor(upi['manufacturer']) if upi.get('manufacturer') else None
    upnp_model = ' '.join(x for x in (maker, upi.get('modelName')) if x)
    if maker and upi.get('modelName', '').lower().startswith(maker.lower().split()[0]):
        upnp_model = upi['modelName']
    model = ((api or {}).get('model') or hints.get('model')
             or (APPLE_NAMES[APPLE_MODEL.match(apple).group(1)] if apple else None)
             or txt.get('md') or txt.get('ty') or (txt.get('product') or '').strip('()') or upnp_model
             or (title if t in ('web', 'router', 'printer', 'nas', 'camera', 'unknown') else None) or None)
    if t == 'phone' and random_mac and not model:
        model = 'Uses a private Wi-Fi address'

    info = dict((api or {}).get('info') or {})
    if t == 'shelly' and 'gen' not in info and str(txt.get('gen', '')).isdigit():
        info['gen'] = int(txt['gen'])
    if t == 'hue' and txt.get('bridgeid'):
        info.setdefault('bridgeid', txt['bridgeid'])
    return t, name, model, info


def identify_http(ip):
    """Read the local APIs that some devices offer on their web port."""
    b = 'http://%s' % ip
    with cf.ThreadPoolExecutor(4) as ex:
        wled, shelly, hue, tas = ex.map(get_json, [b + '/json/info', b + '/shelly', b + '/api/config', b + '/cm?cmnd=Status%200'])
    if isinstance(wled, dict) and wled.get('ver') and 'leds' in wled:
        return {'type': 'wled', 'name': wled.get('name'),
                'model': 'WLED %s%s' % (wled.get('ver'), ' · ' + wled['arch'] if wled.get('arch') else '')}
    if isinstance(shelly, dict) and (shelly.get('type') or shelly.get('gen') or shelly.get('model')):
        gen = shelly.get('gen') or 1
        out = {'type': 'shelly', 'info': {'gen': gen}, 'fw': shelly.get('fw') or shelly.get('ver')}
        if gen >= 2:
            di = get_json(b + '/rpc/Shelly.GetDeviceInfo') or {}
            st = get_json(b + '/rpc/Shelly.GetStatus') or {}
            keys = list(st) if isinstance(st, dict) else []
            out['name'] = di.get('name') or shelly.get('name')
            out['model'] = 'Shelly ' + (di.get('app') or shelly.get('app') or di.get('model') or shelly.get('model') or '')
            out['info']['light'] = (any(re.match(r'(light|rgb|rgbw):', k) for k in keys)
                                    and not any(k.startswith('switch:') for k in keys))
        else:
            s = get_json(b + '/settings') or {}
            out['name'] = s.get('name')
            out['model'] = 'Shelly ' + (shelly.get('type') or '')
            out['info']['light'] = isinstance(s.get('lights'), list) and not isinstance(s.get('relays'), list)
        return out
    if isinstance(hue, dict) and hue.get('bridgeid'):
        return {'type': 'hue', 'name': hue.get('name'), 'model': ('Hue Bridge ' + (hue.get('modelid') or '')).strip(),
                'fw': hue.get('swversion'), 'info': {'bridgeid': hue['bridgeid']}}
    if isinstance(tas, dict) and (tas.get('Status') or tas.get('StatusFWR')):
        st = tas.get('Status') or {}
        fn = st.get('FriendlyName')
        return {'type': 'tasmota', 'name': st.get('DeviceName') or (fn[0] if isinstance(fn, list) and fn else None),
                'model': ('Tasmota ' + ((tas.get('StatusFWR') or {}).get('Version') or '')).strip()}
    return None


def port_hints(ip, ports):
    """Names and models that some devices give out on their special ports."""
    h = {}
    if 8060 in ports:
        x = get_text('http://%s:8060/query/device-info' % ip)
        h = {'name': xml_tag(x, 'user-device-name') or xml_tag(x, 'friendly-device-name'), 'model': xml_tag(x, 'model-name')}
    elif 8001 in ports:
        j = get_json('http://%s:8001/api/v2/' % ip) or {}
        dev = j.get('device') or {}
        h = {'name': dev.get('name') or j.get('name'), 'model': dev.get('modelName')}
    elif 8008 in ports:
        j = get_json('http://%s:8008/setup/eureka_info?params=name,device_info' % ip) or {}
        h = {'name': j.get('name'), 'model': (j.get('device_info') or {}).get('model_name')}
    elif 1925 in ports:
        j = get_json('http://%s:1925/1/system' % ip) or {}
        h = {'name': j.get('name'), 'model': j.get('model')}
    elif 1400 in ports:
        x = get_text('http://%s:1400/xml/device_description.xml' % ip)
        h = {'name': xml_tag(x, 'roomName'), 'model': xml_tag(x, 'displayName') or xml_tag(x, 'modelName')}
    elif 9999 in ports:
        k = kasa_info(ip) or {}
        h = {'name': k.get('alias'), 'model': ('TP-Link ' + k['model'].split('(')[0]) if k.get('model') else None}
    return {k: v for k, v in h.items() if v}


# --------------------------------------------------------------------------- the scan

class Context:
    """Everything learned about the network during one scan."""

    def __init__(self, cidr, vendors):
        self.me = local_ip()
        if not self.me:
            raise RuntimeError('This computer doesn’t seem to be connected to a network.')
        self.net = pick_network(self.me, cidr)
        self.gateway = default_gateway()
        self.vendors = vendors
        self.arp, self.names, self.mdns, self.ssdp = {}, {}, {}, {}
        self.seen = defaultdict(set)
        self.pool = cf.ThreadPoolExecutor(96)
        self.network = {'ip': self.me, 'subnet': str(self.net), 'gateway': self.gateway,
                        'hostname': socket.gethostname(), 'broadcast': str(self.net.broadcast_address)}

    def inside(self, ip):
        try:
            return ipaddress.ip_address(ip) in self.net
        except ValueError:
            return False


def inspect_host(ip, ctx):
    mac = ctx.arp.get(ip)
    random_mac = bool(mac) and bool(int(mac[:2], 16) & 2)  # "private Wi-Fi address" used by phones and laptops
    vendor_full = None if random_mac else ctx.vendors.lookup(mac)
    ports = [p for p, ok in zip(PORTS, ctx.pool.map(lambda p: port_open(ip, p), PORTS)) if ok]
    md = ctx.mdns.get(ip, {})
    up = ctx.ssdp.get(ip, {})
    api = identify_http(ip) if 80 in ports else None
    hints = port_hints(ip, ports) if not api else {}
    title = page_title(ip) if (80 in ports and not api) else None
    hostname = ctx.names.get(ip) or (sorted(md['hosts'])[0] if md.get('hosts') else None)
    kind, name, model, info = classify(ip, ctx, ports, md, up, api, hints, title, vendor_full, random_mac, hostname)
    if ip == ctx.me:
        name = name or ctx.network['hostname']
    seen = set(ctx.seen.get(ip, ()))
    if ports:
        seen.add('ports')
    return {
        'ip': ip, 'mac': mac, 'randomMac': random_mac, 'vendor': short_vendor(vendor_full) if vendor_full else None,
        'hostname': clean_host(hostname) if hostname else None, 'type': kind, 'name': name, 'model': model,
        'fw': (api or {}).get('fw'), 'info': info, 'ports': ports, 'services': sorted(md.get('services', ())),
        'bonjour': sorted(set(md.get('names', {}).values())), 'upnp': (up.get('info') or None) if up else None,
        'title': title, 'seenBy': sorted(seen), 'self': ip == ctx.me,
    }


def full_scan(cidr, vendors, report):
    ctx = Context(cidr, vendors)
    hosts = [str(h) for h in ctx.net.hosts() if str(h) != ctx.me]
    report('Scanning %s' % ctx.net, 1)

    def sweep(ip):
        wake(ip)
        return ping(ip)

    with cf.ThreadPoolExecutor(2) as background:  # Bonjour and UPnP listen while the sweep runs
        f_mdns = background.submit(mdns_discover, ctx.me)
        f_ssdp = background.submit(ssdp_discover, ctx.me)
        with cf.ThreadPoolExecutor(64) as ex:
            futures = {ex.submit(sweep, ip): ip for ip in hosts}
            for n, f in enumerate(cf.as_completed(futures), 1):
                if f.result():
                    ctx.seen[futures[f]].add('ping')
                if n % 8 == 0 or n == len(hosts):
                    report('Asking every address on the network (%d of %d)' % (n, len(hosts)), 1 + 44 * n / max(1, len(hosts)))
        report('Listening for Bonjour and UPnP announcements', 46)
        time.sleep(1.0)  # late ARP replies
        ctx.mdns = {ip: v for ip, v in f_mdns.result().items() if ctx.inside(ip)}
        ctx.ssdp = {ip: v for ip, v in f_ssdp.result().items() if ctx.inside(ip)}

    ctx.arp = {ip: mac for ip, mac in arp_table().items() if ctx.inside(ip) and ip != ctx.me}
    for ip in ctx.arp:
        ctx.seen[ip].add('arp')
    for ip in ctx.mdns:
        ctx.seen[ip].add('bonjour')
    for ip in ctx.ssdp:
        ctx.seen[ip].add('upnp')
    if ctx.inside(ctx.me):
        ctx.seen[ctx.me].add('self')
    ips = sorted(ctx.seen, key=ipaddress.ip_address)

    report('Looking up device names', 52)
    ex = cf.ThreadPoolExecutor(32)
    futures = {ex.submit(reverse_name, ip): ip for ip in ips}
    done, _ = cf.wait(futures, timeout=5)
    for f in done:
        if f.result():
            ctx.names[futures[f]] = f.result()
    ex.shutdown(wait=False)  # slow lookups finish (or not) in the background

    report('Working out what each device is', 58)
    devices = []
    with cf.ThreadPoolExecutor(16) as ex:
        futures = [ex.submit(inspect_host, ip, ctx) for ip in ips]
        for n, f in enumerate(cf.as_completed(futures), 1):
            try:
                devices.append(f.result())
            except Exception as e:  # one odd device mustn't sink the scan
                say('  (skipped a device: %s)' % e)
            report('Working out what each device is (%d of %d)' % (n, len(ips)), 58 + 41 * n / max(1, len(ips)))
    devices.sort(key=lambda d: ipaddress.ip_address(d['ip']))
    return ctx, devices


class Scanner:
    def __init__(self, vendors, cidr=None, verbose=True):
        self.vendors, self.cidr, self.verbose = vendors, cidr, verbose
        self.lock = threading.Lock()
        self.scanning, self.phase, self.progress = False, 'Not started', 0
        self.devices, self.network, self.finished, self.error, self.hint, self.ctx = [], None, None, None, None, None
        self._said = None

    def report(self, phase, pct):
        with self.lock:
            self.phase, self.progress = phase, int(pct)
        short = phase.split(' (')[0]
        if self.verbose and short != self._said:
            self._said = short
            say('  ' + short + '...')

    def status(self):
        with self.lock:
            return {'helper': True, 'version': VERSION, 'scanning': self.scanning, 'phase': self.phase,
                    'progress': self.progress, 'finishedAt': self.finished, 'error': self.error,
                    'network': self.network, 'count': len(self.devices)}

    def results(self):
        with self.lock:
            return {'devices': self.devices, 'network': self.network, 'finishedAt': self.finished, 'hint': self.hint}

    def start(self, cidr=None):
        if cidr:
            pick_network('0.0.0.0', cidr)  # validates
        with self.lock:
            if self.scanning:
                return False
            self.scanning, self.error, self.progress, self.phase = True, None, 0, 'Starting'
            if cidr:
                self.cidr = cidr
        threading.Thread(target=self._run, daemon=True).start()
        return True

    def run_blocking(self):
        with self.lock:
            self.scanning = True
        self._run()

    def _run(self):
        try:
            ctx, devices = full_scan(self.cidr, self.vendors, self.report)
            others = [d for d in devices if not d['self']]
            hint = None
            if not others:
                hint = ('Nothing answered. On a Mac, allow your terminal app under System Settings > Privacy & Security > '
                        'Local Network, then scan again.' if IS_MAC else
                        'Nothing answered. Check that this computer is on the same Wi-Fi as your devices and that no VPN is on.')
            with self.lock:
                old, self.ctx = self.ctx, ctx
                self.devices, self.network, self.hint = devices, ctx.network, hint
                self.finished, self.phase, self.progress = time.time(), 'Found %d devices' % len(devices), 100
            if old:
                old.pool.shutdown(wait=False)
            if self.verbose:
                say('  Found %d devices.%s' % (len(devices), (' ' + hint) if hint else ''))
        except Exception as e:
            with self.lock:
                self.error, self.phase = str(e) or e.__class__.__name__, 'The scan failed'
            say('  The scan failed: %s' % self.error)
        finally:
            with self.lock:
                self.scanning = False

    def check(self, ip):
        """Look at one device again."""
        ip = lan_ip(ip)
        with self.lock:
            ctx = self.ctx
        if ctx is None:
            ctx = Context(self.cidr, self.vendors)
        wake(ip)
        alive = ping(ip)
        time.sleep(0.3)
        mac = arp_table().get(ip)
        if mac:
            ctx.arp[ip] = mac
            ctx.seen[ip].add('arp')
        if alive:
            ctx.seen[ip].add('ping')
        name = reverse_name(ip)
        if name:
            ctx.names[ip] = name
        d = inspect_host(ip, ctx)
        online = bool(alive or mac or d['ports'] or ip == ctx.me)
        with self.lock:
            self.devices = sorted([x for x in self.devices if x['ip'] != ip] + ([d] if online else []),
                                  key=lambda x: ipaddress.ip_address(x['ip']))
        return {'device': d if online else None}


# --------------------------------------------------------------------------- actions the page can ask for

def wake_on_lan(mac, broadcast=None):
    digits = re.sub(r'[^0-9A-Fa-f]', '', mac or '')
    if len(digits) != 12:
        raise ValueError('That isn’t a valid MAC address.')
    packet = b'\xff' * 6 + bytes.fromhex(digits) * 16
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        for addr in dict.fromkeys([broadcast, '255.255.255.255']):
            if addr:
                for port in (9, 7):
                    try:
                        s.sendto(packet, (addr, port))
                    except OSError:
                        pass


def proxy_request(b):
    url = str(b.get('url') or '')
    u = urllib.parse.urlparse(url)
    if u.scheme != 'http' or not u.hostname:
        raise ValueError('Only http:// addresses are supported.')
    lan_ip(u.hostname)
    method = str(b.get('method') or 'GET').upper()
    if method not in ('GET', 'POST', 'PUT', 'DELETE', 'HEAD'):
        raise ValueError('Unsupported method.')
    headers = {str(k): str(v) for k, v in (b.get('headers') or {}).items()
               if str(k).lower() not in ('host', 'content-length', 'connection', 'transfer-encoding')}
    body = b.get('body')
    timeout = min(float(b.get('timeout') or 5), 15)
    status, ctype, data = http_request(url, method, headers, body if isinstance(body, str) else None, timeout)
    if status is None:
        return {'status': 0, 'body': '', 'error': 'The device didn’t answer.'}
    return {'status': status, 'contentType': ctype, 'body': data.decode('utf-8', 'replace')}


def tcp_request(b):
    host = lan_ip(b.get('host'))
    port = int(b.get('port') or 0)
    if not 0 < port < 65536:
        raise ValueError('Bad port.')
    mode = b.get('read') or 'until-close'
    if mode not in ('none', 'line', 'length-prefixed', 'until-close'):
        raise ValueError('Bad read mode.')
    data = base64.b64decode(b.get('data') or '')
    try:
        out = tcp_exchange(host, port, data, mode, min(float(b.get('timeout') or 3), 10))
    except OSError as e:
        return {'ok': False, 'error': str(e)}
    return {'ok': True, 'data': base64.b64encode(out).decode()}


# --------------------------------------------------------------------------- the local web server

NO_PAGE = ('<!DOCTYPE html><meta charset="utf-8"><title>Home Network Devices</title><body style="font:16px system-ui;'
           'margin:40px"><h1>Page not found</h1><p>Put <b>wifi-devices.html</b> in the same folder as '
           '<b>wifi-helper.py</b>, then reload this page.</p>').encode()


class Handler(BaseHTTPRequestHandler):
    server_version = 'HomeNetworkHelper/' + VERSION

    def log_message(self, *args):
        pass

    def send_json(self, obj, code=200):
        body = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header('Content-Type', 'application/json')
        self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', 'no-store')
        self.end_headers()
        self.wfile.write(body)

    def allowed(self, api):
        # Only this computer's own browser, on this page, may use the helper. Other websites are refused, including
        # tricks that point a web address at 127.0.0.1 (the Host check).
        if (self.headers.get('Host') or '').lower() not in self.server.hosts:
            self.send_error(403)
            return False
        if api:
            origin = self.headers.get('Origin')
            site = self.headers.get('Sec-Fetch-Site')
            if ((origin and origin.lower() not in self.server.origins) or (site and site not in ('same-origin', 'none'))
                    or (self.command == 'POST' and self.headers.get('X-Helper') != '1')):
                self.send_error(403)
                return False
        return True

    def do_GET(self):
        path = urllib.parse.urlparse(self.path).path
        if path in ('/', '/index.html'):
            if not self.allowed(False):
                return
            try:
                with open(PAGE_FILE, 'rb') as f:
                    data = f.read()
            except OSError:
                data = NO_PAGE
            self.send_response(200)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.send_header('Content-Length', str(len(data)))
            self.send_header('Cache-Control', 'no-store')
            self.end_headers()
            self.wfile.write(data)
        elif path == '/api/status':
            if self.allowed(True):
                self.send_json(self.server.scanner.status())
        elif path == '/api/devices':
            if self.allowed(True):
                self.send_json(self.server.scanner.results())
        else:
            self.send_error(404)

    def do_POST(self):
        path = urllib.parse.urlparse(self.path).path
        if not path.startswith('/api/'):
            return self.send_error(404)
        if not self.allowed(True):
            return
        try:
            n = int(self.headers.get('Content-Length') or 0)
            if n > 5000000:
                raise ValueError
            body = json.loads(self.rfile.read(n) or b'{}') if n else {}
            if not isinstance(body, dict):
                raise ValueError
        except ValueError:
            return self.send_json({'error': 'Bad request.'}, 400)
        scanner = self.server.scanner
        try:
            if path == '/api/scan':
                self.send_json({'started': scanner.start(body.get('subnet'))})
            elif path == '/api/check':
                self.send_json(scanner.check(body.get('ip')))
            elif path == '/api/wol':
                wake_on_lan(body.get('mac'), (scanner.network or {}).get('broadcast'))
                self.send_json({'ok': True})
            elif path == '/api/proxy':
                self.send_json(proxy_request(body))
            elif path == '/api/tcp':
                self.send_json(tcp_request(body))
            elif path == '/api/cast':
                self.send_json({'status': cast_command(lan_ip(body.get('ip')), str(body.get('action') or 'status'), body.get('value'))})
            else:
                self.send_error(404)
        except ValueError as e:
            self.send_json({'error': str(e) or 'Bad request.'}, 400)
        except (OSError, TimeoutError) as e:
            self.send_json({'error': 'The device didn’t answer (%s).' % (e.strerror or e.__class__.__name__ if isinstance(e, OSError) else 'timeout')}, 502)
        except Exception as e:
            self.send_json({'error': str(e) or e.__class__.__name__}, 500)


def start_server(scanner, port):
    for p in range(port, port + 10):
        try:
            server = ThreadingHTTPServer(('127.0.0.1', p), Handler)
        except OSError:
            # Already running? Then just use that one.
            try:
                with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(
                        urllib.request.Request('http://127.0.0.1:%d/api/status' % p, headers={'Host': '127.0.0.1:%d' % p}), timeout=2) as r:
                    if json.loads(r.read()).get('helper'):
                        return None, p
            except Exception:
                pass
            continue
        server.daemon_threads = True
        server.scanner = scanner
        server.hosts = {'127.0.0.1:%d' % p, 'localhost:%d' % p}
        server.origins = {'http://127.0.0.1:%d' % p, 'http://localhost:%d' % p}
        threading.Thread(target=server.serve_forever, daemon=True).start()
        return server, p
    raise RuntimeError('Could not find a free port near %d. Try --port 9876.' % port)


def print_table(devices):
    rows = [('IP address', 'Type', 'Name', 'Model', 'Maker', 'MAC address')]
    for d in devices:
        rows.append((d['ip'] + (' (you)' if d['self'] else ''), TYPE_LABELS.get(d['type'], d['type']),
                     d.get('name') or '', d.get('model') or '',
                     'private address' if d['randomMac'] else (d.get('vendor') or ''), d.get('mac') or ''))
    rows = [tuple(c if len(c) <= 30 else c[:29] + '…' for c in r) for r in rows]
    widths = [max(len(r[i]) for r in rows) for i in range(len(rows[0]))]
    for i, r in enumerate(rows):
        say('  '.join(c.ljust(w) for c, w in zip(r, widths)).rstrip())
        if i == 0:
            say('  '.join('-' * w for w in widths))


def main():
    if sys.version_info < (3, 8):
        print('Python 3.8 or newer is needed.')
        sys.exit(1)
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(errors='replace')
        except (AttributeError, ValueError):
            pass
    ap = argparse.ArgumentParser(description='Find every device on your network and control them from wifi-devices.html.')
    ap.add_argument('--subnet', help='network to scan, e.g. 192.168.1.0/24 (default: this computer’s network)')
    ap.add_argument('--port', type=int, default=8765, help='port for the page (default 8765)')
    ap.add_argument('--no-browser', action='store_true', help='don’t open the browser')
    ap.add_argument('--no-vendors', action='store_true', help='don’t download the list of network-card makers')
    ap.add_argument('--list', action='store_true', help='print the devices here and quit')
    args = ap.parse_args()
    if args.subnet:
        try:
            pick_network('0.0.0.0', args.subnet)
        except ValueError as e:
            ap.error(str(e))

    say('Home Network Devices helper %s' % VERSION)
    vendors = Vendors()
    vendors.load(not args.no_vendors)

    if args.list:
        scanner = Scanner(vendors, args.subnet)
        scanner.run_blocking()
        if scanner.error:
            sys.exit(1)
        say()
        print_table(scanner.devices)
        return

    scanner = Scanner(vendors, args.subnet)
    server, port = start_server(scanner, args.port)
    url = 'http://127.0.0.1:%d/' % port
    if server is None:
        say('The helper is already running at %s' % url)
        if not args.no_browser:
            webbrowser.open(url)
        return
    if not os.path.exists(PAGE_FILE):
        say('Note: wifi-devices.html is not next to this file, so the page can’t be shown. Put them in the same folder.')
    say('The page is at %s (only this computer can open it).' % url)
    say('Keep this window open while you use the page. Press Ctrl+C to stop.')
    scanner.start()
    if not args.no_browser:
        threading.Timer(0.8, lambda: webbrowser.open(url)).start()
    try:
        while True:
            time.sleep(3600)
    except KeyboardInterrupt:
        say('Stopped.')


if __name__ == '__main__':
    main()
