#!/usr/bin/env python3
"""The centred row of Glaze in exact integers (w, centres and score in 70 digits), written from specs/glaze-centred.md.

Run: python3 glaze_centred.py [TRIALS]   prints the vectors of section 9, with TRIALS trials of Rate on each line
(default 0, about two minutes; 16 gives the last column in about ten). It needs numpy and mpmath, and reads the file
glaze-centred-reduced.bin beside it. The counts and digests over all 4,096 trials take hours here and are left out, so
the names take the two digests pd from the specification. code/glaze/core/reference/printed.py compares the output.
"""
import hashlib, os, re, sys
from math import factorial, isqrt
import mpmath as mp
import numpy as np

q = 8380417; G1 = 1 << 19; G2 = (q - 1) // 32; P = 240 * q * 2**13 + 1; SIZE = 619072
# format: k, l, tau, beta, omega, bytes of ctilde, spread, smoothing
FM = {65: (6, 5, 49, 196, 55, 48, 4476, 1183), 87: (8, 7, 60, 120, 75, 64, 5490, 941)}
# number, format, key widths in thousandths, T, N, T', bits, dev1, dev2, dev0, B, Lambda, n, K_b, bar
TABLES = {int(r.split()[0]): [int(v) for v in r.split()] for r in '''
1 65 7200 1475 5 7 5 11 112500 24000 45000 798 1751 11 6 4038, 2 65 7200 1475 6 9 6 11 117500 25000 50000 880 2090 12 8 3984,
3 65 7200 1475 7 10 7 11 115000 25000 50000 969 2465 13 12 3997, 4 65 7200 1475 8 12 8 11 120000 25500 50000 1045 2826 14 17 3945,
5 65 7200 1475 9 13 9 11 120000 26000 55000 1106 3161 15 24 3906, 6 65 7200 1475 11 15 11 11 125000 27000 50000 1197 3764 17 44 3764,
7 65 7200 1475 13 19 13 11 130000 28000 50000 1327 4518 19 95 3553, 8 65 7200 1475 13 19 14 11 125000 26500 55000 1084 3846 17 48 3807,
9 65 7200 1475 13 19 16 11 120000 25500 55000 890 3392 16 31 3940, 10 65 7200 1475 13 19 19 11 117500 25000 45000 758 3164 15 24 3983,
11 65 7200 1475 14 20 14 11 130000 28000 50000 1384 4881 20 136 3554, 12 65 7200 1475 17 25 17 11 135000 29000 60000 1533 5930 23 388 3212,
13 65 7200 1475 17 25 18 11 130000 28000 50000 1250 5005 20 154 3574, 14 65 7200 1475 17 25 19 11 127500 27500 55000 1107 4570 19 100 3645,
15 65 7200 1475 17 25 21 11 125000 26500 50000 961 4189 18 68 3824, 16 65 7200 1475 17 25 25 11 122500 26000 50000 810 3877 17 50 3892,
17 65 7200 1475 8 8 8 11 112500 24000 50000 774 2102 12 8 4036, 18 65 7200 1475 12 12 12 11 117500 25500 50000 905 2986 15 20 3950,
19 65 7200 1475 16 16 16 11 122500 26500 50000 1012 3844 17 48 3851, 20 65 7200 1475 17 17 17 11 125000 26500 55000 1032 4038 18 58 3815,
21 65 7200 1475 20 20 20 11 127500 27500 55000 1094 4635 19 106 3664, 22 87 1000 1000 13 19 13 11 110000 25000 50000 966 3312 16 28 3770,
23 87 1000 1000 17 25 17 11 110000 26500 50000 1100 4297 18 76 3402, 24 87 1000 1000 17 17 17 11 105000 24000 45000 748 2952 15 20 3924,
25 87 1000 663 13 19 13 11 105000 23000 45000 715 2468 13 12 4005, 26 87 1000 663 17 25 17 11 110000 24500 45000 806 3175 15 25 3858,
27 87 1000 663 17 25 25 11 100000 21500 45000 452 2212 13 9 4064, 28 87 1000 663 17 17 17 11 105000 22500 40000 550 2189 13 9 4032,
101 65 7200 1475 5 7 5 10 115000 20250 0 910 2000 12 8 0, 102 65 7200 1475 6 9 6 10 117500 20750 0 1030 2440 13 12 0,
103 65 7200 1475 7 10 7 10 120000 21250 0 1100 2790 14 18 0, 104 65 7200 1475 8 12 8 10 122500 22000 0 1190 3210 15 28 0,
105 65 7200 1475 9 13 9 10 125000 22500 0 1250 3560 16 41 0, 106 65 7200 1475 11 15 11 10 127500 23500 0 1360 4260 18 90 0,
107 65 7200 1475 13 19 13 10 132500 24250 0 1520 5150 21 249 0, 108 65 7200 1475 13 19 19 11 120000 21250 0 858 3569 16 39 0,
109 65 7200 1475 14 20 14 10 132500 24750 0 1570 5520 22 375 0, 110 65 7200 1475 17 25 18 11 132500 24000 0 1399 5583 22 372 0,
111 65 7200 1475 17 25 25 11 122500 22000 0 931 4435 19 95 0, 112 65 7200 1475 8 8 8 10 115000 20500 0 890 2410 13 12 0,
113 65 7200 1475 12 12 12 10 122500 22000 0 1040 3420 16 35 0, 114 65 7200 1475 16 16 16 10 127500 23250 0 1160 4390 19 100 0,
115 65 7200 1475 20 20 20 10 130000 24500 0 1260 5310 21 296 0, 116 87 1000 1000 13 19 13 11 115000 22750 0 1115 3812 17 59 0,
117 87 1000 1000 17 25 17 11 120000 23750 0 1287 5006 20 228 0, 118 87 1000 663 13 19 13 11 112500 21250 0 808 2781 14 18 0,
119 87 1000 663 13 19 19 11 105000 19500 0 466 1975 12 8 0, 120 87 1000 663 17 25 17 11 120000 22750 0 908 3565 16 47 0,
121 87 1000 663 17 25 25 11 107500 20250 0 496 2418 13 12 0, 122 87 1000 663 17 17 17 11 110000 20750 0 619 2456 13 13 0'''.split(',')}
# number: format, signers, dev1, dev2, dev0 (dev2 on a plain row), B, level, chain, block, bits
ROW = {n: (r[1], r[6], r[8], r[9], r[10] or r[9], *r[11:15], r[7]) for n, r in TABLES.items()}
le = lambda x, n: x.to_bytes(n, 'little')
num = lambda b: int.from_bytes(b, 'little')

# ---- H_label: cSHAKE256 on encode_string of each part
M64 = 2**64 - 1; RC = []; ROT = [0] * 25; x = 1
for r in range(24):
    c = 0
    for j in range(7):
        c |= (x & 1) << (1 << j) - 1
        x = ((x << 1) ^ (0x71 if x & 0x80 else 0)) & 0xff
    RC.append(c)
a, b = 1, 0
for t in range(24):
    ROT[a + 5 * b] = ((t + 1) * (t + 2) // 2) % 64; a, b = b, (2 * a + 3 * b) % 5

def keccak(s):
    for rc in RC:
        c = [s[i] ^ s[i + 5] ^ s[i + 10] ^ s[i + 15] ^ s[i + 20] for i in range(5)]
        d = [c[(i + 4) % 5] ^ (((c[(i + 1) % 5] << 1) | (c[(i + 1) % 5] >> 63)) & M64) for i in range(5)]
        B = [0] * 25
        for i in range(5):
            for j in range(5):
                v = s[i + 5 * j] ^ d[i]; r = ROT[i + 5 * j]
                B[j + 5 * ((2 * i + 3 * j) % 5)] = ((v << r) | (v >> (64 - r))) & M64
        s = [B[i + 5 * j] ^ (~B[(i + 1) % 5 + 5 * j] & B[(i + 2) % 5 + 5 * j] & M64) for j in range(5) for i in range(5)]
        s[0] ^= rc
    return s

def left(x): n = max(1, (x.bit_length() + 7) // 8); return bytes([n]) + x.to_bytes(n, 'big')
def string(x): return left(8 * len(x)) + x

class H:
    def __init__(s, label, *parts):
        head = left(136) + string(b'') + string(label.encode()); head += bytes(-len(head) % 136)
        m = bytearray(head + b''.join(string(p) for p in parts) + b'\x04'); m += bytes(-len(m) % 136); m[-1] |= 0x80
        st = [0] * 25
        for o in range(0, len(m), 136):
            for i in range(17): st[i] ^= num(m[o + 8 * i:o + 8 * i + 8])
            st = keccak(st)
        s.st, s.buf, s.first = st, b'', True
    def read(s, n):
        out, have = [s.buf], len(s.buf)
        while have < n:
            if not s.first: s.st = keccak(s.st)
            s.first = False; out.append(b''.join(le(v, 8) for v in s.st[:17])); have += 136
        z = b''.join(out); s.buf = z[n:]; return z[:n]
    def u64(s): return num(s.read(8))
    def below(s, n):
        while True:
            v = s.u64()
            if v < 2**64 - 2**64 % n: return v % n

# ---- m and pair of Glaze's integer programs
quot = lambda a, b: abs(a) // b * (1 if a >= 0 else -1)
m = lambda a, b: (a * b + 2**47) >> 48
LN2, PI2 = 195103586505167, 1768559438007110
def lnf(x):
    e = x.bit_length() - 1; y = (x << 48) >> e; t = ((y - 2**48) << 48) // (y + 2**48); s, u = 0, t
    for i in range(16): s += quot(u, 2 * i + 1); u = m(u, m(t, t))
    return 2 * s + (e - 64) * LN2
def cossin(v):
    o = v // 2**45; w = v - o * 2**45
    if o % 2: w = 2**45 - w
    a = m(w, PI2); c, s, tc, ts = 2**48, a, 2**48, a
    for j in range(1, 9):
        tc = -quot(m(tc, m(a, a)), (2 * j - 1) * 2 * j); ts = -quot(m(ts, m(a, a)), 2 * j * (2 * j + 1)); c += tc; s += ts
    if o % 2: c, s = s, c
    return [(c, s), (-s, c), (-c, -s), (s, -c)][o // 2]
def pair(D):
    while True:
        x, y = D.u64(), D.u64()
        if x >= 2**28: break
    r = isqrt((-2 * lnf(x + 1)) << 48); c, s = cossin(y >> 16); return m(r, c), m(r, s)
def noise(D, dev): return [m(dev, g) for _ in range(128) for g in pair(D)]

# ---- FIPS 204
Z = [pow(1753, int('{:08b}'.format(i)[::-1], 2), q) for i in range(256)]
def intt(w):
    w = list(w); k = 256; n = 1
    while n < 256:
        for s in range(0, 256, 2 * n):
            k -= 1
            for j in range(s, s + n): t = w[j]; w[j] = (t + w[j + n]) % q; w[j + n] = -Z[k] * (t - w[j + n]) % q
        n *= 2
    return [v * 8347681 % q for v in w]
def entry(rho, r, s):
    b = hashlib.shake_128(rho + bytes([s, r])).digest(1200)
    return intt([v for v in (num(b[i:i + 3]) & 0x7fffff for i in range(0, 1200, 3)) if v < q][:256])
def mul(a, b):
    f = np.convolve(np.array(a, dtype=object), np.array(b, dtype=object))
    return [int(f[i]) - (int(f[i + 256]) if i < 255 else 0) for i in range(256)]
def rot(a, e): return [a[i - e] if i >= e else -a[i + 256 - e] for i in range(256)]
def adjoint(p): return [p[0]] + [-v for v in p[:0:-1]]
def decompose(r):
    r0 = r % (2 * G2); r0 -= 2 * G2 if r0 > G2 else 0
    return (0, r0 - 1) if r - r0 == q - 1 else ((r - r0) // (2 * G2), r0)
def ball(ct, tau):
    b = hashlib.shake_256(ct).digest(400); sg = num(b[:8]); c = [0] * 256; p = 8
    for i in range(256 - tau, 256):
        while b[p] > i: p += 1
        j = b[p]; p += 1; c[i] = c[j]; c[j] = 1 - 2 * (sg & 1); sg >>= 1
    return c
def pack(v, bits): return le(sum(a << (bits * i) for i, a in enumerate(v)), len(v) * bits // 8)

# ---- the file, Centre, SteerC and one trial of Rate (sections 4 to 6)
sgn = lambda x, n: (x + 2**(n - 1)) % 2**n - 2**(n - 1)
phase = lambda v: ((v << 16) + q // 2) // q % 2**16
coarse = lambda v: ((v + 8) >> 4) % 256
def parse(f):
    assert len(f) == SIZE
    D = [[f[128 * j + p // 2] >> (4 * (p % 2)) & 15 for p in range(256)] for j in range(512)]; at = 65536; Mu = []
    for j in range(192):
        Mu.append([sgn(num(f[at + 2 * i:at + 2 * i + 2]), 16) for i in range(511 - j)]); at += 2 * (511 - j)
    R = [[sgn(num(f[at + 768 * j + 3 * p:at + 768 * j + 3 * p + 3]), 24) for p in range(256)] for j in range(513)]
    return D, Mu, R[:512], R[512]
def centre(F, w, saturate=False, most=2**16):
    D, Mu, Y, _ = F; f = [((phase(v) + 128) >> 8) % 16 for v in w]
    g = [(min(sum(a * b for a, b in zip(D[j], f)), most) + 8) % 16 - 8 for j in range(512)]; g2 = list(g)
    for j in range(191, -1, -1):
        a = 512 * g[j] + sum(x * y for x, y in zip(Mu[j], g[j + 1:])) + 4096
        a = max(-2**31, min(2**31 - 1, a)) if saturate else sgn(a, 32); g[j] = sgn(g[j] - 16 * (a >> 13), 16)
    return f, g2, g, [sgn(int(v), 24) >> 4 for v in np.array(g, dtype=object) @ np.array(Y, dtype=object)]
def steer(fm, F, A0, A1, t0, T, bits, dev2, mu, x):
    k, l, tau, beta, om, cl, sp, _ = FM[fm]; cell = (q - 1) >> bits
    W = [[(cell * v + cell // 2 * T) % q for v in r] for r in x]
    r0 = (((isqrt(dev2**2 + tau * 2**26 // 12) * 24 // 10) << 16) // q) >> 4; r1 = dev2 * 24 // 10
    v0 = F[3] if F else [1] + [0] * 255                      # with no file this is Steer
    pp = np.array([[phase(v % q) for v in mul(a, v0)] for a in A0]); best = None; C0 = []
    cost = np.array([max(r0 - min(u, 256 - u), 0)**2 for u in range(256)])
    for e in range(512):
        z = np.concatenate([-pp[:, 256 - e % 256:], pp[:, :256 - e % 256]], 1) * (1 if e < 256 else -1)
        C0.append(((z % 2**16 + 8) >> 4) % 256)
    for b in range(8):
        V = [[(u + v) % q for u, v in zip(W[r], rot(A1[r], b))] for r in range(k)]; y = centre(F, V[0])[3] if F else [0] * 256
        if F: c1 = np.array([[coarse(phase((u + v) % q) + 2048) for u, v in zip(V[r], mul(A0[r], y))] for r in range(k)])
        else: c1 = np.array([[coarse(phase(u) + phase(v % q) + 2048) for u, v in zip(W[r], rot(A1[r], b))] for r in range(k)])
        for e in range(512):
            s = int(cost[(c1 + C0[e]) % 256].sum())
            if best is None or s < best[0]: best = (s, b, e, y)
    s0, b, e, y = best; h = (q - 1) // 2
    U0 = [(u + (1 if e < 256 else -1) * v + h) % q - h for u, v in zip(y, rot(v0, e % 256))]
    V = [[(u + v + w) % q for u, v, w in zip(W[r], mul(A0[r], U0), rot(A1[r], b))] for r in range(k)]
    hl = [decompose(v) for r in V for v in r]; near = sorted(range(256 * k), key=lambda p: (-abs(hl[p][1]), p))[:6]; win = None
    for ch in range(64):
        mv = [0] * (256 * k)
        for n in range(6):
            if ch >> n & 1: mv[near[n]] = 1 if hl[near[n]][1] >= 0 else -1
        w1 = [(hi + a) % 16 for (hi, _), a in zip(hl, mv)]; ct = hashlib.shake_256(mu + pack(w1, 4)).digest(cl); c = ball(ct, tau)
        if 10**4 * (sum(v * v for v in mul(c, adjoint(c))) - tau * tau) > sp * sp: continue
        if x[0][0] % 16 == 0: win = (0, ch, ct, c, w1); break
        ct0 = [v for r in t0 for v in mul(c, r)]; s = 0
        for p in range(256 * k):
            g = G2 - abs(hl[p][1] - 2 * G2 * mv[p] + ct0[p]); co = max(r1 - abs(g), 0)**2; s += co if g >= 0 else 2 * r1 * r1 - co
        if win is None or s < win[0]: win = (s, ch, ct, c, w1)
    return None if win is None else (b, e, s0, U0, near, V) + win[1:]
def name(fm, bits, T, d1, d2, d0): return bytes([fm, bits]) + le(T, 2) + le(d1, 4) + le(d2, 4) + le(d0, 4)
def trial(F, A, bd, fm, bits, T, d1, d2, d0, r):
    k, l, tau, beta, om = FM[fm][:5]; D = H('glaze/rate', bd, name(fm, bits, T, d1, d2, d0), le(r, 2)); mu = D.read(64)
    x = [[num(D.read(2)) % 2**bits for _ in range(256)] for _ in range(k)]
    t0 = [[num(D.read(2)) % 8192 - 4095 for _ in range(256)] for _ in range(k)]
    p = steer(fm, F, A[0][:k], A[1][:k], t0, T, bits, d2, mu, x)
    if p is None or max(abs(a + b) for a, b in zip(noise(D, d1), p[3])) >= G1 - beta: return 0, p
    n = 0
    for i in range(k):
        e = noise(D, d0 if i == 0 else d2); c = mul(p[8], t0[i])
        for j in range(256):
            r1, r0 = decompose((p[5][i][j] - e[j] + c[j]) % q); w = p[9][256 * i + j]
            if r1 != w:
                n += 1
                if (r1 + (1 if r0 > 0 else -1)) % 16 != w: return 0, p
    return int(n <= om), p

# ---- Rime's Sample, Sample1 and the key check with three widths (section 3)
THETA = (26000000, 750000, 75000, 15500, 5200, 1950, 920, 600, 360, 260, 0); ONE = 2**256
TAN = (1, 2, 16, 272, 7936, 353792, 22368256, 1903757312, 209865342976, 29088885112832)
def table(top, den):
    J = min(j for j in range(13) if top <= 496 * 4**j * den); mu = lambda a, b: a * b >> 256
    lad = [min(k for k in range(4, 15) if top >= THETA[k - 4] * (4**l + 2) * den) for l in range(J)]; lad[:1] = [k + k % 2 for k in lad[:1]]
    A = [sum(lad[l] * 4**(r * l) for l in range(J)) for r in range(11)]; w = ONE * den * 4**(J + 1) // (4 * top - den * A[1])
    c = {r: ONE * TAN[r - 1] * A[r] // (factorial(2 * r) * 4**(r * (J + 1))) for r in range(2, 11)}; d = [ONE, 0]
    for n in range(2, 11): d.append(sum(r * mu(c[r], d[n - r]) for r in range(2, n + 1)) // n)
    a = u = ONE
    for i in range(1, 81): u = -mu(u, w) // (2 * i); a += u
    e, b, p = ONE, mu(a, a), [0] * 256
    for y in range(256):
        if y**2 * 4**J * den > 144 * top: break
        h0, h1, s = ONE, y * w, ONE
        for n in range(1, 20):
            h0, h1 = h1, mu(y * h1 - n * h0, w)
            if n % 2: s += (-1)**((n + 1) // 2) * mu(d[(n + 1) // 2], h1)
        p[y] = mu(e, s) * (2 if y else 1); e, a = mu(e, a), mu(a, b)
    n = [x * 2**104 // sum(p) for x in p[1:]]; n = [2**104 - sum(n)] + n
    small = [y for y in range(256) if n[y] < 2**96]; large = [y for y in range(256) if n[y] >= 2**96]; thr = [0] * 256; al = list(range(256))
    while small:
        s = small.pop(); g = large.pop(); thr[s] = n[s]; al[s] = g; n[g] -= 2**96 - n[s]; (small if n[g] < 2**96 else large).append(g)
    return thr, al, J, [l for l, k in enumerate(lad) for _ in range(k)]
def lanes(X, L, parts, out, i):
    ties = first = 0; at = 48 * L + 177; bit = lambda b: (X >> b) & 1
    for (thr, al, J, lev), count in parts:
        for p in range(first, first + count):
            idx = sum(bit(p + L * r) << r for r in range(8)); hi = sum(bit(9 * L + p + L * r) << r for r in range(36))
            lo = ((X >> 45 * L) ^ (X >> 45 * L + 60 + p) ^ (X >> 46 * L + 119 + 2 * p)) % 2**60
            size = idx if hi * 2**60 + lo < thr[idx] else al[idx]; ties += hi == thr[idx] >> 60
            fair = sum(bit(at + p - first + count * r) << v for r, v in enumerate(lev))
            out[64 * p + i] = 2**J * size * (1 - 2 * bit(8 * L + p)) + fair - sum(2**v for v in lev) // 2
        at += count * len(lev); first += count
    return ties < 4
def sample(D, v1, v2, l, k):
    parts = ((table(*v1), 4 * l), (table(*v2), 4 * k)); L = 4 * (l + k)
    while True:
        out = [0] * (64 * L)
        if all([lanes(num(D.read(136 * (L // 8))), L, parts, out, i) for i in range(64)]): return [out[256 * j:256 * j + 256] for j in range(l + k)]
def sample1(D, v):
    t = table(*v); n = 369 + 4 * len(t[3])
    while True:
        w = [D.u64() for _ in range(n)]; out = [0] * 256
        if all([lanes(sum((w[p] >> i & 1) << p for p in range(n)), 4, ((t, 4),), out, i) for i in range(64)]): return out
def variances(r): g = lambda d: (12 * d * d - r[1] * ((q - 1) >> r[9])**2, 12 * r[1]); return (r[2]**2, r[1]), g(r[3]), g(r[4])
less = lambda v: (v[0] - 256 * v[1], v[1])
L2 = 12786308645202655660; units = lambda x: (x * 2 * 3 * 2**37 // L2 + 1) // 2
fmul = lambda a, b: quot(a * b + (2**63 if a * b >= 0 else -2**63), 2**64)
COS = [cossin(i << 39)[0] for i in range(512)]
at = lambda p: [2**48 * p[0] + 2 * sum(p[t] * COS[t * (2 * z + 1) % 512] for t in range(1, 128)) for z in range(128)]
def key_check(r, x, wide=True, D=1, show=None):
    k, l, tau, _, _, _, sp, c = FM[r[0]]; v1, v2, v0 = map(less, variances(r)); v0 = v0 if wide else v2; show = {} if show is None else show
    m0 = (702 * r[5] + 99999) // 100000; S = 9**6 * 6 * 2**128 // (m0 * L2); b = fmul(S, r[5] * 2**64 // 10000) >> 64; Bq = b * 2**128 // S; half = fmul(Bq, Bq) // 2
    om = max(1200**2 * v2[1] * 2**64 // v2[0], 32 * c * c * v1[1] * 2**64 // v1[0]); inv = 2**128 // (2**64 - om)
    a = [mul(p, adjoint(p)) for p in x]; parts = ((a[:l], v1), (a[l:l + 1], v0), (a[l + 1:], v2))
    G = [sum(quot(sum(p[t] for p in ps) * 2**64 * v[1], D * D * v[0]) for ps, v in parts) for t in range(128)]
    room = 2 * half - 2**72 // 10**6 - 2**12 - tau * G[0]; sd = isqrt(2 * sum(g * g for g in G[1:])); show.update(G0=G[0], room=room, sd=sd)
    if room < 0 or sp * sd > 100 * room: return None, 'K4'
    target = [((S >> 20) * isqrt(max(fmul(g >> 48, inv), 2**44) << 64)) >> 76 for g in at(G)]; show.update(target=target)
    ka = [(sum(target[z] * COS[t * (2 * z + 1) % 512] for z in range(128)) + 2**86) >> 87 for t in range(128)]
    ka = ka[:1] + [max(-364, min(364, v)) for v in ka[1:]]
    ka[0] += 1 - (min(v - 2**16 * t for t, v in zip(target, at(ka))) >> 48)
    ka = ka + [0] + [-v for v in ka[:0:-1]]; M2 = sum(v * v for v in ka); V = sum(v * v for v in mul(ka, ka)) - M2 * M2; R = b * b - tau * M2
    return ka, 'K1' if abs(ka[0]) > 29524 else 'K3' if R < 0 or sp * sp * V > (100 * R)**2 else 'pass'
def test_rest(fm, a):
    k, l = FM[fm][:2]; D = H('glaze/test-rest', bytes([fm])); x = [[D.below(2 * a[j >= l] + 1) - a[j >= l] for _ in range(256)] for j in range(l + k)]
    return x if fm == 65 else x[:l] + [[0 if i % 3 == 2 else v for i, v in enumerate(p)] for p in x[l:]]

def record(r):
    m0 = (702 * r[11] + 99999) // 100000; s = 9**6 * 6 * 2**128 // (m0 * L2)
    b = fmul(s, r[11] * 2**64 // 10000) >> 64; bq = (b << 128) // s; level = units(r[12] * 2**64 // 1000)
    more = [m0, b, units(fmul(bq, bq) // 2), level, (level + units(350 * 2**64 // 100) // 2 + P // 2) % P]
    return b''.join(le(v, 8) for v in r + more), more

# ---- w, phi, the centres and the score, as reals of 70 digits through the values at the roots
scale = lambda r: 9**6 * 6 / ((702 * r[5] + 99999) // 100000 * mp.log(2))
def centres(r, x, D, ka, g0, n0, vg, vw, nw):
    """vg and vw divide (first part, polynomial l, the others) in the Gamma behind phi and in w, and w reads the draw nw."""
    l = FM[r[0]][1]; root = [mp.expjpi(mp.mpf(i) / 256) for i in range(512)]
    def weigh(y, v, div):
        s = [mul(b, adjoint(a)) for a, b in zip(x, y)]
        return [sum(mp.mpf(sum(p[t] for p in ps)) * d / (n * div) for ps, (n, d) in zip((s[:l], s[l:l + 1], s[l + 1:]), v)) for t in range(256)]
    values = lambda p: [mp.fdot(p, [root[t * (2 * z + 1) % 512] for t in range(256)]) for z in range(128)]
    w = weigh(nw, vw, D); K = [v.real / scale(r) for v in values(ka)]
    phi = [1 / (c * c * (1 + mp.sqrt(max(1 - g.real / (c * c), 0)))) for g, c in zip(values(weigh(x, vg, D * D)), K)]
    h = [g / c - f * u for g, c, f, u in zip(values(g0), K, phi, values(w))]
    h = [int(mp.fdot(h, [root[-t * (2 * z + 1) % 512] for z in range(128)]).real * 2**153) for t in range(256)]
    return w, sum(phi) / 128, [a + mp.mpf(b) / (D * 2**160) for j in range(len(x)) for a, b in zip(n0[j], mul(x[j], h))]
def score(r, ka, c, g):
    m0 = (702 * r[5] + 99999) // 100000; b = fmul(9**6 * 6 * 2**128 // (m0 * L2), r[5] * 2**64 // 10000) >> 64; kc = mul(ka, c)
    return -(mp.fdot(kc, g[:256]) + mp.sqrt(b * b - sum(v * v for v in kc)) * g[256] + b * b / (2 * scale(r))) / scale(r)
nearest = lambda v, s: [int(mp.floor(a * 2**s + 0.5)) for a in v]
tie = lambda v, s: round(float(mp.log(min(abs(mp.frac(a * 2**s) - 0.5) for a in v), 2)) - s, 1)

digest = lambda v: H('glaze/test-digest', b''.join(le(a % 2**32, 4) for a in v)).read(16).hex()
if __name__ == '__main__':
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 0; rho = bytes([1]) * 32; s = H('glaze/test-file').read(SIZE)
    def hostile(mu, y):
        b = bytearray(s); b[65536:225088] = mu * 79776
        for i in range((SIZE - 225088) // 3 if y else 0):
            if i % 3 != 2: b[225088 + 3 * i:225091 + 3 * i] = y
        return bytes(b)
    raw = dict(stream=s, ones=b'\xff' * SIZE, least=hostile(b'\0\x80', b'\0\0\x80'), most=hostile(b'\xff\x7f', b'\xff\xff\x7f'),
               leastM=hostile(b'\0\x80', None), unit=bytes(618304) + b'\1' + bytes(767),
               reduced=open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'glaze-centred-reduced.bin'), 'rb').read())
    F = {n: parse(b) for n, b in raw.items()}; BD = {n: H('glaze/basis', rho, b).read(64) for n, b in raw.items()}
    A = [[entry(rho, r, c) for r in range(8)] for c in (0, 1)]
    print('stream begins', s[:8].hex(), 'SHA-256 of reduced', hashlib.sha256(raw['reduced']).hexdigest())
    D = H('glaze/test-w'); w = [D.u64() % q for _ in range(256)]
    print('w', w[:4], 'f', centre(F['ones'], w)[0][:16], 'noise', noise(H('glaze/test-noise'), 50000)[:6])
    for n in raw:
        _, g2, g, y = centre(F[n], w); print('Centre', n, BD[n][:16].hex(), g2[:6], g[:4], y[:4], digest(g), digest(y))
    one = lambda most: [set(v) for v in centre(F['ones'], [491040] * 256, most=most)]
    print('Centre, ones, every w_p = 491040: f, g, y', *(one(2**16)[i] for i in (0, 2, 3)), 'control, step 2 saturates:', *one(2**15 - 1)[2:])
    print('control, a saturating sum changes y on', [n for n in raw if centre(F[n], w, True)[3] != centre(F[n], w)[3]])
    for tag, fm, bits, T, d1, d2, d0 in (('12', 65, 11, 17, 135000, 29000, 60000), ('26', 87, 11, 17, 110000, 24500, 45000), ('C', 65, 10, 8, 115000, 24000, 50000)):
        k = FM[fm][0]; D = H('glaze/test-t', b'1'); t0 = [[(D.below(q) + 4095) % 8192 - 4095 for _ in range(256)] for _ in range(k)]
        D = H('glaze/test-x', bytes([fm])); mu = D.read(64); x = [[D.u64() % 2**bits for _ in range(256)] for _ in range(k)]
        for n in ('stream', 'most', 'least', 'unit', 'reduced'):
            p = steer(fm, F[n], A[0][:k], A[1][:k], t0, T, bits, d2, mu, x)
            bitsum = sum(trial(F[n], A, BD[n], fm, bits, T, d1, d2, d0, r)[0] << r for r in range(trials))
            print('SteerC', tag, n, p[0], p[1], p[2], p[3][:3], digest(p[3]), p[4], p[6], p[7][:16].hex(), '%04x' % bitsum if trials else 'not run', flush=True)
        if tag == '12': print('void:', steer(fm, F['reduced'], A[0][:k], A[1][:k], t0, T, bits, d2, le(322642, 64), x) is None)
    for no, r in ((12, 3), (12, 15), (12, 629), (12, 2157), (24, 2779), (26, 2373)):
        p = trial(F['reduced'], A, BD['reduced'], ROW[no][0], 11, *ROW[no][1:5], r)[1]; print('Rate, row', no, 'trial', r, p[0], p[1], p[6], p[7][:16].hex(), flush=True)
    bitsum = sum(trial(F['reduced'], A, BD['reduced'], 65, 11, 8, 112500, 10000, 170000, r)[0] << r for r in range(trials))
    print('Rate, row 17 with dev2 10000 and dev0 170000, as in tests/centred.rs of the crate:', '%04x' % bitsum if trials else 'not run', flush=True)
    for no in (12, 26):
        r = ROW[no]; k, l = FM[r[0]][:2]; v1, v2, v0 = map(less, variances(r)); D = H('glaze/test-n0'); a = sample(D, v1, v2, l, k); old = a[l]; a[l] = sample1(D, v0)
        print('n_0, row', no, variances(r)[2], a[0][:3], old[:3], a[l][:3], digest([v for p in a for v in p]))
    spike = [[100, 100] + [0] * 254] + [[0] * 256] * 10; tied = test_rest(65, (47000, 9500)); tied[0][37] -= 1; tied[1][205] -= 3; tied[6][234] -= 1500
    for no, D, a in ((20, 1, (12, 2)), (28, 1, (1, 1)), (12, 2520, (47000, 9500)), (12, 2520, 'tie'), (20, 1, 'spike'), (112, 1, (12, 2)), (101, 6, (85, 15)), (120, 2520, (6000, 4500)),
                     (12, 2520, (47000, 12500)), (28, 100, (100, 150)), (20, 1, (12, 3))):
        x = {'tie': tied, 'spike': spike}.get(a) or test_rest(ROW[no][0], a); s = {}; ka, verdict = key_check(ROW[no], x, True, D, s); kb = key_check(ROW[no], x, False, D)[0]
        print('KeyCheck, row', no, 'D', D, a, verdict, s['G0'], s['room'], s['sd'], *((digest(s['target']), ka[:6], digest(ka)) if ka else ()),
              *(('control, var2 on polynomial l:', kb[:4]) if verdict == 'pass' and a not in ('tie', 'spike') and no < 100 else ()))
    print('control, the cell of 11 bits on row 112:', key_check(ROW[112][:9] + (11,), test_rest(65, (12, 2)))[0][:4])
    mp.mp.dps = 70; D = H('glaze/test-g'); g = [v for _ in range(129) for v in pair(D)][:257]; print('g', g[0], g[1], g[256]); g = [mp.mpf(v) / 2**48 for v in g]
    for no, sc, a in ((20, 1, (12, 2)), (28, 1, (1, 1)), (12, 2520, (47000, 9500))):
        r = ROW[no]; k, l, tau, _, _, cl, sp, _ = FM[r[0]]; f1, f2, f0 = variances(r); v1, v2, v0 = map(less, (f1, f2, f0)); x = test_rest(r[0], a); ka = key_check(r, x, True, sc)[0]
        D = H('glaze/test-n0'); old = sample(D, v1, v2, l, k); n0 = old[:l] + [sample1(D, v0)] + old[l + 1:]; D = H('glaze/test-c', bytes([r[0]])); n = 0
        while n == 0 or 10**4 * (sum(v * v for v in mul(c, adjoint(c))) - tau * tau) > sp * sp: c = ball(D.read(cl), tau); n += 1
        v, by_part, full = (v1, v0, v2), (v1, v2, v2), (f1, f0, f2); th = [score(r, ka, c, g)]; w, phi, cs = centres(r, x, sc, ka, g[:256], n0, v, v, n0); c24 = nearest(cs, 24)
        print('nonce, row', no, digest([u for p in n0 for u in p]), nearest(w, 40)[:2], digest(nearest(w, 40)), nearest([phi], 24), nearest(th, 48), 'challenge', n)
        print('centres, row', no, c24[0], c24[256 * l], c24[256 * l + 256], digest(c24), 'log2 of the distance to a tie:', tie(cs, 24), tie(w, 40), tie([phi], 24), tie(th, 48))
        for tag, vg, vw, nw in (('var2 in w', v, by_part, n0), ('w from the first draw', v, v, old), ('var2 in Gamma', by_part, v, n0), ('no 16^2 in w', v, full, n0), ('no 16^2 in Gamma', full, v, n0)):
            u = nearest(centres(r, x, sc, ka, g[:256], n0, vg, vw, nw)[2], 24); print('  control,', tag, u[256 * l], 'fails' if digest(u) != digest(c24) else 'PASSES', flush=True)
    text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'glaze-centred.md'), encoding='utf-8').read()
    PD = {int(no): pd for no, pd in re.findall(r'^pd, row (\d+) +([0-9a-f]{128})$', text, re.M)}
    for no in PD:
        r = ROW[no]; rec, more = record(TABLES[no]); far = more[4]
        sn = bytes([no]) + H('glaze/steer-name', rec, BD['reduced'], bytes.fromhex(PD[no])).read(64)
        members = [p for i in (0, 1) for p in (le(i, 2), bytes([16 + i]) * 64, bytes([32 + i]) * 64, bytes([48 + i]) * 32)]
        print('names, row', no, more, sn[:17].hex(), H('glaze/pool-task', le(40 * r[8], 4), le(r[7], 2), le(far, 8), sn).read(16).hex(),
              H('glaze/toss', bytes([2]) * 64, sn, bytes([3]) * 32, *members).read(16).hex())
    print('pick-view', *(H('glaze/pick-view', bytes([4]) * 64, bytes([5]) * n).read(16).hex() for n in (48, 64)))
    print('control, the row name in sn:', '0c' + H('glaze/steer-name', name(65, 11, *ROW[12][1:5]), BD['reduced'], bytes.fromhex(PD[12])).read(16).hex())
    recs = [record(r)[0] for r in TABLES.values()]; print('records', H('glaze/test-rows', *recs).read(16).hex())
    print('each', *[H('glaze/test-rows', r).read(4).hex() for r in recs])
    slip = [record(r[:11] + [r[11] + (r[0] == 12)] + r[12:])[0] for r in TABLES.values()]
    print('control, B of row 12 one more:', H('glaze/test-rows', *slip).read(16).hex())
    for no in (110, 120):
        r = TABLES[no]; k, cl = FM[r[1]][0], FM[r[1]][5]; D = H('glaze/test-t', b'1')
        t0 = [[(D.below(q) + 4095) % 8192 - 4095 for _ in range(256)] for _ in range(k)]; D = H('glaze/test-x', bytes([r[1]])); picks = []
        for i in range(1 + trials):
            mu = D.read(64); x = [[D.u64() % 2**r[7] for _ in range(256)] for _ in range(k)]
            if i == 0: wrong = steer(r[1], None, A[0][:k], A[1][:k], t0, 2 * r[6], r[7], r[9], mu, x)[:2]
            picks.append(steer(r[1], None, A[0][:k], A[1][:k], t0, r[6], r[7], r[9], mu, x))
        more = H('glaze/rate-picks', b''.join(p[7] if p else bytes(cl) for p in picks[1:])).read(16).hex() if trials else 'not run'
        print('Steer, row', no, picks[0][0], picks[0][1], picks[0][6], picks[0][7][:16].hex(), more, 'control', wrong, flush=True)
    for rows, sets in (([12, 13, 16, 110, 111], []), ([26, 27, 120, 121], [2**17 - 1, 2**25 - 1])):
        b = bytes([len(rows)] + rows); s = b''.join(le(v, 4) for v in [len(sets)] + sets)
        print('list', b.hex(), 'sets', s.hex(), H('glaze/deal-list', bytes([7]) * 32, b, s).read(32).hex())
    D = H('glaze/deal', H('glaze/deal-list', bytes([7]) * 32, bytes([2, 17, 112]), le(0, 4)).read(32),
          b'ML-DSA-65' + b''.join(le(v, 8) for v in (8, 8, 48, 5184, 100, 2175625, 10**6)))
    pieces = [sample(D, (5184, 100), (2175625, 10**6), 5, 6) for _ in range(8)]; rho = D.read(32)
    pairs = {(i, j): D.read(32) for i in range(8) for j in range(i + 1, 8)}; pairs.update({(i, i): D.read(32) for i in range(8)}); s = [[sum(v) for v in zip(*p)] for p in zip(*pieces)]
    t = [[(sum(v) + e) % q for *v, e in zip(*[mul(entry(rho, r, c), s[c]) for c in range(5)], s[5 + r])] for r in range(6)]
    g = H('glaze/pool-group', rho + b''.join(pack([(v + 4095) >> 13 for v in r], 10) for r in t)).read(64)
    x = b''.join(le(v % 2**64, 8) for p in pieces[1] for v in p); ka = key_check(ROW[17], pieces[1])[0]
    print('deal, list 021170: g', g[:16].hex(), 'entry of party 1 on row 17', H('glaze/entry', g, bytes([1]), bytes([1]), bytes([17]), le(255, 4), le(1, 4), x, x,
          b''.join(le(v % 2**32, 4) for v in ka[:128]), b''.join(pairs[min(1, j), max(1, j)] for j in range(8))).read(16).hex())
    x = test_rest(65, (85, 15)); wide = lambda add: b''.join(le((v + add) % 2**64, 8) for p in x for v in p); ka = key_check(ROW[101], x, True, 6)[0]
    print('entry, row 101', H('glaze/entry', bytes([6]) * 64, bytes([1]), bytes([2]), bytes([101]), le(31, 4), le(6, 4), wide(1), wide(0),
          b''.join(le(v % 2**32, 4) for v in ka[:128]), b''.join(bytes([64 + j]) * 32 for j in range(5))).read(64).hex())
    for no in (12, 26):
        v1, v2, v0 = map(less, variances(ROW[no])); print('tables, row', no, *(digest(table(*v)[0] + table(*v)[1]) for v in (v1, v0, v2)))
