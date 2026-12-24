"""Sealed handles: handshake, key schedule, notes, block tree, stream, scan, sync and recovery.
n = 256, tau = 128. Epochs and lifetimes are short; the shielded core is one hash."""

import ctypes, os, subprocess, tempfile
from functools import lru_cache
from blake3 import blake3

N, TAU = 32, 16
EPOCH, FINAL, GAP, REACH, KEEP = 8, 2, 4, 1, 6  # blocks, blocks, counters, epochs, blocks
MODES = 'SSPPMMMMCCCC'  # mode by index j; S is a self handle of mode P
MEMO = (0, 32, 128, 512)
EK = CT = 1568

_dir = tempfile.TemporaryDirectory()
_so = os.path.join(_dir.name, 'kem.so')
subprocess.check_call(
    [
        'cc',
        '-O2',
        '-shared',
        '-fPIC',
        '-o',
        _so,
        os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'trial-decapsulation', 'mlkem_plain.c'),
    ]
)
_kem = ctypes.CDLL(_so).kem


def kem(op, a, b, n):
    o = ctypes.create_string_buffer(EK + 64)
    if _kem(op, a, ctypes.c_long(len(a)), b, ctypes.c_long(len(b)), o) != n:
        raise ValueError('KEM input of the wrong length')
    return o.raw[:n]


def gen(rho):
    return kem(0, rho, b'', EK)


def enc(ek, m):
    o = kem(1, ek, m, CT + 32)
    return o[:CT], o[CT:]


def dec(rho, c):
    return kem(2, rho, c, 32)


def H(tag, *xs, n=N):
    h = blake3()
    for x in (tag.encode(),) + xs:
        if isinstance(x, int):
            x = x.to_bytes(8, 'big')
        h.update(len(x).to_bytes(4, 'big'))
        h.update(x)
    return h.digest(length=n)


def xor(a, b):
    return bytes(x ^ y for x, y in zip(a, b))


def epoch(h):
    return h // EPOCH


def com(r, pk, v):
    return H('cm', r, pk, v)


# handles and handshakes
def life(mode, a):
    return (a + 2, 0) if mode == 'S' else (a + 4, 5)  # deadline, idle life


class Handle:
    def __init__(s, seed, a, j):
        o = H('prf', seed, a, j, n=N + 64)
        s.a, s.j, s.mode, s.s, s.rho = a, j, MODES[j], o[:N], o[N:]
        s.D, s.idle = life(s.mode, a)
        s.pk = H('pk', H('sub', seed), a, j)
        s.box = H('box', s.s)[:16]

    def seal(s):
        meta = bytes([1, ord(s.mode)]) + s.a.to_bytes(3, 'big') + bytes([s.idle])
        body = meta + s.pk + s.s + (gen(s.rho) if s.mode in 'MC' else b'')
        eta = H('cap', body)
        return eta, H('loc', eta), xor(body, H('dir', eta, n=len(body)))


def unseal(eta, ent):
    body = xor(ent, H('dir', eta, n=len(ent)))
    if H('cap', body) != eta or len(body) < 70 or len(body) != 70 + (EK if chr(body[1]) in 'MC' else 0):
        return None
    return chr(body[1]), int.from_bytes(body[2:5], 'big'), body[6:38], body[38:70], body[70:]


def conf(s, K, nu, c, beta):
    return H('conf', s, K, nu, c, beta)[:TAU]


def make_blob(box, s, pk, ek, nu, coins, beta):
    c, k = enc(ek, coins)
    K = H('key', pk, nu, c, k)
    return K, (box, nu, c, beta, conf(s, K, nu, c, beta))


def open_handle(eta, ent, last_final, nu, coins):
    b = unseal(eta, ent)
    if b is None:
        return None
    mode, a, pk, s, ek = b
    D, idle = life(mode, a)
    if not a <= epoch(last_final) < D - REACH:
        return None
    if mode in 'SP':
        return H('keyP', s), None, pk, D, idle
    beta = (last_final + 1).to_bytes(4, 'big') if mode == 'M' else b''
    return make_blob(H('box', s)[:16], s, pk, ek, nu, coins, beta) + (pk, D, idle)


def accept(h, blob):
    box, nu, c, beta, cf = blob
    if box != h.box or len(c) != CT or len(beta) != (4 if h.mode == 'M' else 0):
        return None
    K = H('key', h.pk, nu, c, dec(h.rho, c))
    return K if conf(h.s, K, nu, c, beta) == cf else None


# key schedule and notes
@lru_cache(None)
def chain(K, xi, e):
    cid, T = H('cid', K), H(xi, K)
    for d in range(1, 21):
        T = H('node', cid, xi.encode(), d, e >> (20 - d), T)
    return [cid, H('ch0', cid, xi.encode(), e, T), []]


def link(K, xi, e, m):
    c = chain(K, xi, e)
    while len(c[2]) <= m:
        o = H('ch', c[0], xi.encode(), e, len(c[2]), c[1], n=2 * N)
        c[2].append(o[:N])
        c[1] = o[N:]
    return c[2][m]


def tag(K, e, m):
    return link(K, 'det', e, m)[:8]


def feistel(k, x):
    a, b = x[:4], x[4:]
    for i in (1, 2, 3, 4):
        a, b = b, xor(a, H('f', k, i, b)[:4])
    return a + b


def feistel_inv(k, w):
    a, b = w[:4], w[4:]
    for i in (4, 3, 2, 1):
        a, b = xor(b, H('f', k, i, a)[:4]), a
    return a + b


def note(K, pk, e, m, v, cls, memo, ad, low=0):
    k = link(K, 'view', e, m)
    hdr = tag(K, e, m) + feistel(k, (v << 13 | cls << 11 | low).to_bytes(8, 'big'))
    c = com(H('rcm', k, hdr), pk, v)
    mac = H('mac', k, c, ad, memo)[:TAU]
    return (c, e, hdr), (ad, xor(memo, H('pad', k, mac, n=len(memo))), mac)


def leaf(out):
    return out[0] + out[1].to_bytes(3, 'big') + out[2]


def nd(salt, l, i, x):
    return H('nd', salt, l, i, x)[:TAU]


def prefix(t, u):
    return int.from_bytes(t, 'big') >> (64 - u)


def try_note(K, pk, e, m, u, p, w, salt, i, f):
    t = tag(K, e, m)
    if p != prefix(t, u):
        return None
    k = link(K, 'view', e, m)
    x = int.from_bytes(feistel_inv(k, w), 'big')
    if x & 2047:
        return None
    v, cls, hdr = x >> 13, x >> 11 & 3, t + w
    r = H('rcm', k, hdr)
    c = com(r, pk, v)
    return (v, cls, hdr, r, c) if nd(salt, 0, i, leaf((c, e, hdr))) == f else None


def open_memo(K, e, m, c, ad, ct, mac):
    k = link(K, 'view', e, m)
    memo = xor(ct, H('pad', k, mac, n=len(ct)))
    return memo if H('mac', k, c, ad, memo)[:TAU] == mac else None


# block tree and stream
def lg(B):
    return (B - 1).bit_length() if B else 0


def depth(B):
    return (lg(B) + 1) // 2


def levels(salt, f):
    L = [f]
    for l in range(1, depth(len(f)) + 1):
        p = L[-1] + [bytes(TAU)] * (-len(L[-1]) % 4)
        L.append([nd(salt, l, i, b''.join(p[4 * i : 4 * i + 4])) for i in range(len(p) // 4)])
    return L


def path(salt, f, i):
    out = []
    for row in levels(salt, f)[:-1]:
        p = row + [bytes(TAU)] * (-len(row) % 4)
        out.append([p[x] for x in range(i & ~3, (i & ~3) + 4) if x != i])
        i >>= 2
    return out


def check_path(salt, root, B, i, y, pth):
    if not 0 <= i < B or len(pth) != depth(B):
        return False
    v = nd(salt, 0, i, y)
    for l, sib in enumerate(pth, 1):
        sib = list(sib)
        sib.insert(i & 3, v)
        i >>= 2
        v = nd(salt, l, i, b''.join(sib))
    return v == root


def build_block(height, outs):
    """Returns sorted outputs, (salt, root, B) and the stream; prefixes are in Elias-Fano code."""
    outs = sorted(outs, key=lambda o: (o[2][:8], o[0]))
    B = len(outs)
    ys = [leaf(o) for o in outs]
    salt = H('salt', height, b''.join(ys))
    f = [nd(salt, 0, i, y) for i, y in enumerate(ys)]
    root = levels(salt, f)[-1][0] if B else bytes(TAU)
    u = lg(B) + 6
    up = B + (1 << lg(B)) if B else 0
    bits = bytearray(b'0' * up)
    for i, o in enumerate(outs):
        bits[(prefix(o[2][:8], u) >> 6) + i] = 49
    bits = bits.decode() + ''.join(format(prefix(o[2][:8], u) & 63, '06b') for o in outs)
    bits += '0' * (-len(bits) % 8)
    ef = bytes(int(bits[x : x + 8], 2) for x in range(0, len(bits), 8))
    head = height.to_bytes(4, 'big') + epoch(height).to_bytes(3, 'big') + salt + B.to_bytes(4, 'big')
    return outs, (salt, root, B), head + ef + b''.join(o[2][8:] + x for o, x in zip(outs, f))


@lru_cache(None)
def read_stream(s):
    e0, salt, B = int.from_bytes(s[4:7], 'big'), s[7:39], int.from_bytes(s[39:43], 'big')
    up = B + (1 << lg(B)) if B else 0
    n = (up + 6 * B + 7) // 8
    bits = ''.join(format(x, '08b') for x in s[43 : 43 + n])
    hi = [x for x in range(up) if bits[x] == '1']
    by, f = {}, []
    for i in range(B):
        p = (hi[i] - i) << 6 | int(bits[up + 6 * i : up + 6 * i + 6], 2)
        rec = s[43 + n + 24 * i : 43 + n + 24 * i + 24]
        by.setdefault(p, []).append((i, rec[:8], rec[8:]))
        f.append(rec[8:])
    return e0, salt, lg(B) + 6, by, f


tried = set()  # (height, record) on which Try ran


class Scan:
    def __init__(s, K, h, start):
        s.K, s.pk, s.D, s.idle, s.start = K, h.pk, h.D, h.idle, start
        s.top, s.live = {}, True  # epoch -> largest accepted counter

    def block(s, height, stream):
        if height < s.start or not s.live:
            return []
        e0, salt, u, by, _ = read_stream(stream)
        end = max([s.D] + [e + s.idle for e in s.top])
        pairs = [(e, m) for e in range(e0, e0 + REACH + 1) if e < end for m in range(s.top.get(e, -1) + GAP + 1)]
        if not pairs:
            s.live = False
        got = []
        for e, m in pairs:
            p = prefix(tag(s.K, e, m), u)
            for i, w, f in by.get(p, ()):
                tried.add((height, i))
                r = try_note(s.K, s.pk, e, m, u, p, w, salt, i, f)
                if r:
                    got.append((height, i, s.K, s.pk, e, m) + r)
        for x in got:
            s.top[x[4]] = max(s.top.get(x[4], -1), x[5])
        return got


class Wallet:
    def __init__(s, seed, smaller_start=True):
        s.seed, s.zeta, s.handles, s.used, s.scans = seed, -1, {}, set(), {}
        s.kept, s.accepted, s.credit, s.records, s.polled = {}, [], {}, {}, {}
        s.smaller_start = smaller_start

    def issue(s, a, mode):
        for j, m in enumerate(MODES):
            if m == mode and (a, j) not in s.used:
                s.used.add((a, j))
                h = Handle(s.seed, a, j)
                s.handles[h.box] = h
                if mode in 'SP':
                    K = H('keyP', h.s)
                    s.scans[h.box, K] = Scan(K, h, max(a * EPOCH, s.zeta + 1))
                return h

    def take(s, got):
        for x in got:
            s.accepted.append(x)
            s.credit.setdefault(x[10], x)

    def sync(s, last_final, streams, lists, mail):
        for blob in mail:
            h = s.handles.get(blob[0])
            if not h or h.mode != 'M' or blob in s.polled:
                continue
            beta = int.from_bytes(blob[3], 'big')
            s.polled[blob] = beta > s.zeta - KEEP
            K = accept(h, blob)
            if K is None or not s.polled[blob] or not h.a <= epoch(beta) < h.D:
                continue
            known = s.scans.get((h.box, K))
            if known and not (s.smaller_start and beta < known.start):
                continue
            sc = s.scans[h.box, K] = Scan(K, h, beta)
            s.records[h.a, h.j, K] = beta
            for b in range(beta, s.zeta + 1):
                s.take(sc.block(b, s.kept[b]))
        for b in range(s.zeta + 1, last_final + 1):
            for blob in lists[b]:
                h = s.handles.get(blob[0])
                if h and h.mode == 'C' and h.a <= epoch(b) < h.D:
                    K = accept(h, blob)
                    if K and (h.box, K) not in s.scans:
                        s.scans[h.box, K] = Scan(K, h, b)
            for sc in s.scans.values():
                s.take(sc.block(b, streams[b]))
            s.kept[b] = streams[b]
            s.kept.pop(b - KEEP, None)
            s.zeta = b


def recover(seed, last_final, streams, lists, records):
    scans, boxes, credit = {}, {}, set()
    for a in range(epoch(last_final) + 1):
        for j, mode in enumerate(MODES):
            h = Handle(seed, a, j)
            if mode in 'SP':
                K = H('keyP', h.s)
                scans[h.box, K] = Scan(K, h, a * EPOCH)
            if mode == 'C':
                boxes[h.box] = h
    for (a, j, K), beta in records.items():
        h = Handle(seed, a, j)
        scans[h.box, K] = Scan(K, h, beta)
    for b in range(last_final + 1):
        for blob in lists[b]:
            h = boxes.get(blob[0])
            if h and h.a <= epoch(b) < h.D:
                K = accept(h, blob)
                if K and (h.box, K) not in scans:
                    scans[h.box, K] = Scan(K, h, b)
        for sc in scans.values():
            credit.update(x[10] for x in sc.block(b, streams[b]))
    return credit
