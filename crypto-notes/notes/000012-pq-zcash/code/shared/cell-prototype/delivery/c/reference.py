#!/usr/bin/env python3
# Second implementation of the Gaussian sets from their texts ../src/SET.txt, checked against ../vectors.txt (standard library only).
import os, re, hashlib, bisect
os.chdir(os.path.dirname(os.path.abspath(__file__)))
M64 = (1 << 64) - 1
def _rc():
    r, out = 1, []
    for _ in range(24):
        c = 0
        for j in range(7):
            if r & 1: c |= 1 << ((1 << j) - 1)
            r = ((r << 1) ^ (0x71 if r & 0x80 else 0)) & 0xff
        out.append(c)
    return out
RC = _rc()
ROT = [0] * 25; x, y = 1, 0
for t in range(24):
    ROT[x + 5 * y] = ((t + 1) * (t + 2) // 2) % 64; x, y = y, (2 * x + 3 * y) % 5
PI = [(i // 5) + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5) for i in range(25)]
def f1600(a):
    for rc in RC:
        c = [a[i] ^ a[i+5] ^ a[i+10] ^ a[i+15] ^ a[i+20] for i in range(5)]
        d = [c[i-1] ^ (((c[(i+1) % 5] << 1) | (c[(i+1) % 5] >> 63)) & M64) for i in range(5)]
        b = [0] * 25
        for i in range(25):
            v = a[i] ^ d[i % 5]; r = ROT[i]
            b[PI[i]] = ((v << r) | (v >> (64 - r))) & M64
        a = [b[i] ^ (~b[i - i % 5 + (i+1) % 5] & b[i - i % 5 + (i+2) % 5]) for i in range(25)]
        a[0] ^= rc
    return a
def sponge(m, ds, n, R=136):
    m = bytearray(m) + bytes([ds]); m += bytes(-len(m) % R); m[-1] |= 0x80
    a = [0] * 25
    for o in range(0, len(m), R):
        for i in range(R // 8): a[i] ^= int.from_bytes(m[o+8*i:o+8*i+8], 'little')
        a = f1600(a)
    out = b''
    while True:
        out += b''.join(v.to_bytes(8, 'little') for v in a[:R // 8])
        if len(out) >= n: return out[:n]
        a = f1600(a)
def lenc(v):
    b = v.to_bytes(max(1, (v.bit_length() + 7) // 8), 'big'); return bytes([len(b)]) + b
def cshake(xx, S, n):
    p = lenc(136) + lenc(0) + lenc(8 * len(S)) + S
    return sponge(p + bytes(-len(p) % 136) + xx, 0x04, n)
assert sponge(b'abc' * 99, 0x1f, 300) == hashlib.shake_256(b'abc' * 99).digest(300)
assert cshake(bytes([0,1,2,3]), b'Email Signature', 8).hex() == 'd008828e2b80ac9d'  # SP 800-185 sample 3

h_ = open('table23.h').read()
C1 = [int(v) for v in re.findall(r'\d+', re.search(r'C1\[\]=\{(.*?)\};', h_).group(1))]
L2 = [int(v) for v in re.findall(r'\d+', re.search(r'C2\[\]\[3\]=\{(.*)\};', h_).group(1))]
assert len(C1) == 139 and len(L2) == 1200 and max(L2) < 1 << 63
C2 = [(L2[3*i] << 126) + (L2[3*i+1] << 63) + L2[3*i+2] for i in range(400)]

def tables(P):
    from math import isqrt
    one = 1 << P
    def atan_inv(n):
        s, t, k = 0, one // n, 0
        while t: s += (t // (2*k+1)) * (-1 if k & 1 else 1); t //= n*n; k += 1
        return s
    pi = 16 * atan_inv(5) - 4 * atan_inv(239)
    c = isqrt(((2 * one) << (2 * P)) // pi)           # sqrt(2/pi) * 2^P
    def F(num, den):                                   # Pr[|g| <= num/den] * 2^P
        s, t, k = 0, one * num // den, 0
        while t:
            s += (t // (2*k+1)) * (-1 if k & 1 else 1); k += 1
            t = t * num * num // (den * den * 2 * k)
        return s * c >> P
    cum = [F(2*i+1, 46) for i in range(400)]
    p = [cum[0]] + [cum[i] - cum[i-1] for i in range(1, 400)]
    a = [v >> (P - 31) for v in p]
    c1, s = [], 0
    for i in range(400): s += a[i]; c1.append(s)
    pe = (1 << 31) - c1[138]
    c2 = [((cum[i] - (c1[i] << (P - 31))) << 189) // (pe << (P - 31)) for i in range(400)]
    return c1[:139], c2, a

q, h, net = 65537, 32768, b'pq shielded test'
def unpack(b, B, n):
    assert len(b) * 8 == B * n
    v = int.from_bytes(b, 'little'); return [(v >> (B*i)) & ((1 << B) - 1) for i in range(n)]
def pack(v, B): return sum(t << (B*i) for i, t in enumerate(v)).to_bytes(len(v) * B // 8, 'little')
def ent(v): return [v[i:i+256] for i in range(0, len(v), 256)]
def mul(a, b):
    A = pack([v % q for v in a], 48); Bb = pack([v % q for v in b], 48)
    p = unpack((int.from_bytes(A, 'little') * int.from_bytes(Bb, 'little')).to_bytes(512 * 6, 'little'), 48, 512)
    return [(p[i] - p[i+256]) % q for i in range(256)]
def dot(xs, ys):
    r = [0] * 256
    for a, b in zip(xs, ys): r = [(u + v) % q for u, v in zip(r, mul(a, b))]
    return r
add = lambda a, b: [(u + v) % q for u, v in zip(a, b)]
Rd = lambda B, y, j, t: [((((a % q) << B) + b + c) // q) % (1 << B) for a, b, c in zip(y, j, t)]
Lf = lambda B, b, t: [((q * a - c + h) >> B) % q for a, c in zip(b, t)]
rev = lambda p: int(format(p, '08b')[::-1], 2)
W = [pow(3, 128 * k, q) for k in range(512)]; INV = pow(256, -1, q)
IM = [[W[(-(2 * rev(p) + 1) * k) % 512] for p in range(256)] for k in range(256)]
def interp(v): return [sum(map(int.__mul__, row, v)) * INV % q for row in IM]
def chi(l, w, setw=(), Y=None):
    assert len(w) == 4 * l + 384
    xs = unpack(w[:4*l], 32, l); ys = unpack(w[4*l:], 64, 48)
    for i in setw: xs[i] |= 0xfffffffe
    if Y is None: Y = [((ys[j] >> 1) << 126) + ((ys[16+j] >> 1) << 63) + (ys[32+j] >> 1) for j in range(11)]
    f = [sum(v >= c for c in C2) for v in Y]; out, j = [], 0
    for v in xs:
        m = bisect.bisect_right(C1, v >> 1)
        if m == 139:
            if j < 11: m = f[j]
            j += 1
        out.append(-m if v & 1 else m)
    return out
NS = [4, 8, 16, 32, 64, 128]
def code(mu):
    b = unpack(mu, 1, 256); assert not any(b[247:])
    w, p = [b[0]] * 4, 1
    for n in NS:
        g = b[p:p+n-1]; g.append(sum(g) & 1); w = [u ^ v for u, v in zip(w, g)] + g; p += n - 1
    return w
def decode(L256):
    L = {256: L256}
    for n in NS[::-1]:
        L[n] = [min(abs(a), abs(b)) * (-1 if (a < 0) != (b < 0) else 1) for a, b in zip(L[2*n][:n], L[2*n][n:])]
    b = [int(sum(L[4]) < 0)]; w = b * 4
    for n in NS:
        y = [L[2*n][n+i] + (-L[2*n][i] if w[i] else L[2*n][i]) for i in range(n)]
        g = [int(v < 0) for v in y]
        if sum(g) & 1: g[min(range(n), key=lambda i: (abs(y[i]), i))] ^= 1
        b += g[:-1]; w = [u ^ v for u, v in zip(w, g)] + g
    return pack(b + [0] * 9, 1)
xor = lambda a, b: bytes(u ^ v for u, v in zip(a, b))

class Set:
    def __init__(s, name, L, eta, Bk, Bu, Bv):
        s.L, s.m, s.eta, s.Bk, s.Bu, s.Bv = L, 256 * L, eta, Bk, Bu, Bv
        text = open('../src/%s.txt' % name.lower(), 'rb').read()
        s.vec = [l.split(' ', 1) for l in open('../vectors.txt').read().split('# %s KAT\n' % name)[1].split('#')[0].split('\n') if l]
        s.tab = cshake(pack(C1, 32) + pack(L2, 64), net + b'/H/dk.tab', 32)
        s.id = cshake(bytes([0x10 + L]) + s.tab + text, net + b'/H/dk.id', 32)
        T = [v for v in (u % (1 << 17) for u in unpack(s.O('T', b'', 12000), 32, 3000)) if v < q]
        assert len(T) >= 1024
        s.Tu, s.Tv = ent(T[:768]), T[768:1024]; s.clen = 96 * Bu + 32 * Bv + 16
    def O(s, tag, xx, n): return cshake(xx, net + b'/K/' + tag.encode() + b'/' + s.id, n)
    def O4(s, tag, xx, n): return b''.join(s.O(tag, bytes([i]) + xx, n // 4) for i in range(4))
    def key(s, sd): return ent(chi(768, s.O4('S', sd, 3456)))
    def X(s, d, sg):
        w = ent(unpack(s.O4('X', d + sg, 8 * s.m), 16, 4 * s.m))
        return [[interp([v + 1 for v in w[3*i+j]]) for j in range(3)] for i in range(s.L)], w[3*s.L:]
    def Ew(s, sd, d, sg): return s.O4('E', sd + d + sg, 4 * s.m + 384 + s.m // 8 * s.Bk)
    def addr(s, sd, d, sg, X):
        A, t = X; w = s.Ew(sd, d, sg); e = ent(chi(s.m, w[:4*s.m+384])); jk = ent(unpack(w[4*s.m+384:], s.Bk, s.m)); k = s.key(sd)
        return pack(sum((Rd(s.Bk, add(dot(A[i], k), e[i]), jk[i], t[i]) for i in range(s.L)), []), s.Bk)
    def enc(s, d, sg, ek, mu, ad, X):
        A, t = X; b = ent(unpack(ek, s.Bk, s.m)); n0 = 64 * (s.L + 4) * s.eta; n1 = n0 + 96 * s.Bu
        G = s.O4('Gc', mu + ad + d + sg + s.O('Hb', ek, 32), n1 + 32 * s.Bv)
        N = ent([bin(v).count('1') - s.eta for v in unpack(G[:n0], 2 * s.eta, s.m + 1024)]); r = N[:s.L]
        ju = ent(unpack(G[n0:n1], s.Bu, 768)); jv = unpack(G[n1:], s.Bv, 256)
        u = sum((Rd(s.Bu, add(dot(r, [A[i][j] for i in range(s.L)]), N[s.L+j]), ju[j], s.Tu[j]) for j in range(3)), [])
        v = Rd(s.Bv, add(dot(r, [Lf(s.Bk, b[i], t[i]) for i in range(s.L)]), N[s.L+3]), jv, s.Tv)
        v = [(a + (c << (s.Bv - 1))) % (1 << s.Bv) for a, c in zip(v, code(mu))]
        return pack(u, s.Bu) + pack(v, s.Bv) + xor(d, s.O('M', mu + ad, 16))
    def dec(s, sd, c, ad, sg):
        assert len(c) == s.clen
        u = ent(unpack(c[:96*s.Bu], s.Bu, 768)); v = unpack(c[96*s.Bu:-16], s.Bv, 256)
        us = dot([Lf(s.Bu, u[j], s.Tu[j]) for j in range(3)], s.key(sd))
        z = [(a - b + h) % q - h for a, b in zip(Lf(s.Bv, v, s.Tv), us)]
        mu = decode([q - 4 * abs(a) for a in z]); d = xor(c[-16:], s.O('M', mu + ad, 16))
        X = s.X(d, sg); ok = s.enc(d, sg, s.addr(sd, d, sg, X), mu, ad, X) == c
        return '%d %s %s' % (ok, d.hex(), mu.hex())
    def run(s, name):
        I, first, good, bad = {}, None, 0, []
        def chk(k, got, want):
            nonlocal good
            ok = got == want
            if ok: good += 1
            else: bad.append(k)
        for k, val in s.vec:
            if k in ('sd', 'd', 'sg', 'mu', 'ad'):
                I[k] = bytes.fromhex(val)
                if k == 'ad' and first is None: first = dict(I)
                continue
            if k == 'tab': g = s.tab.hex()
            elif k == 'id': g = s.id.hex()
            elif k == 'Tu0': g = str(s.Tu[0][:4])
            elif k == 'Tv255': g = str(s.Tv[255])
            elif k == 'ek': X = s.X(I['d'], I['sg']); ek = s.addr(I['sd'], I['d'], I['sg'], X); g = ek.hex()
            elif k == 'c':
                c = s.enc(I['d'], I['sg'], ek, I['mu'], I['ad'], X); g = c.hex()
                chk('Dec(c)', s.dec(I['sd'], bytes.fromhex(val), I['ad'], I['sg']), '1 %s %s' % (I['d'].hex(), I['mu'].hex()))
            elif k == 'dec.zero': g = s.dec(I['sd'], bytes(s.clen), I['ad'], I['sg'])
            elif k.startswith('dec.ek'): g = s.dec(I['sd'], (ek + bytes(s.clen))[:s.clen], I['ad'], I['sg'])
            elif k == 'chi.esc': g = str(chi(768, s.O4('S', first['sd'], 3456), range(13))[:16])
            elif k == 'chi.edge': g = str(chi(768, s.O4('S', first['sd'], 3456), range(13), [C2[39*j+9] - j % 2 for j in range(11)])[:16])
            elif k == 'chi.long':
                ix = [s.m - 1 - 80 * (12 - j) for j in range(13)]
                o = chi(s.m, s.Ew(first['sd'], first['d'], first['sg'])[:4*s.m+384], ix); g = str([o[i] for i in ix])
            elif k.startswith('decode.'):
                m = int(k[7:]); g = decode([(i**3 // 11 + i // 3) % m - m // 2 for i in range(256)]).hex()
            else: g = 'unknown line'
            chk(k, g, val)
        print(name, 'matched', good, 'mismatched', bad)
        out = b''
        for n in range(256):
            x = n.to_bytes(32, 'little'); X = s.X(x[:16], x); ek = s.addr(x, x[:16], x, X); out += ek + s.enc(x[:16], x, ek, x, x, X)
        print(name, 'bulk.256', hashlib.sha3_256(out).hexdigest())

if __name__ == '__main__':
    for Pb in (1200, 2000):
        c1, c2, a = tables(Pb)
        print('tables at', Pb, 'bits: C1', c1 == C1, 'C2', c2 == C2, 'a_138', a[138], 'a_j=0 for j>=139', not any(a[139:]),
              'C2 diffs', [i for i in range(400) if c2[i] != C2[i]][:10], '2^189-C2[399]', (1 << 189) - C2[399])
    for a in (('L34', 4, 2, 11, 14, 4), ('L35', 5, 3, 11, 14, 4)): Set(*a).run(a[0])
