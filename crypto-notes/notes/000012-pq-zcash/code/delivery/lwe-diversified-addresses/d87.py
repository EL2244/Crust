#!/usr/bin/env python3
"""A second implementation of D87, written from d87.txt with plain integers. It recomputes the sampler
tables and every line of d87_vectors.txt, which the C code prints."""
import os
from bisect import bisect_right
from decimal import Decimal, getcontext
from Crypto.Hash import cSHAKE256

os.chdir(os.path.dirname(os.path.abspath(__file__)))
q, NET = 8380417, b'pq shielded test/'


def cshake(custom, x, n):
    return cSHAKE256.new(x, NET + custom).read(n)


def unpack(b, bits):
    v, m = bin(int.from_bytes(b + b'\1', 'little'))[:2:-1], len(b) * 8 // bits
    return [int(v[bits * i:bits * i + bits][::-1], 2) for i in range(m)]


def pack(values, bits):
    return int(''.join(format(v, '0%db' % bits) for v in reversed(values)), 2).to_bytes(len(values) * bits // 8, 'little')


def tables():
    getcontext().prec = 200
    w = [(1 + (i > 0)) * (Decimal(-i * i) / 392).exp() for i in range(700)]
    p = [x / sum(w) for x in w[:230]]
    a = [int(x * 2 ** 31) for x in p]
    assert a[85] and not any(a[86:])
    pe = 1 - Decimal(sum(a)) / 2 ** 31
    return ([sum(a[:i + 1]) for i in range(86)],
            [int(2 ** 189 * (sum(p[:i + 1]) - Decimal(sum(a[:i + 1])) / 2 ** 31) / pe) for i in range(230)])


C1, C2 = tables()
TAB = cshake(b'H/dk.tab', pack(C1, 32) + pack([c >> s & (2 ** 63 - 1) for c in C2 for s in (126, 63, 0)], 64), 32)
ID = cshake(b'H/dk.id', b'\x37' + TAB + open('d87.txt', 'rb').read(), 32)


def O(tag, x, n):
    return cshake(b'K/' + tag + b'/' + ID, x, n)


def O4(tag, x, n):
    parts = [O(tag, bytes([i]) + x, n // 4) for i in range(4)]
    return b''.join(p[k:k + 8] for k in range(0, n // 4, 8) for p in parts)


def digits(w, n, base, m):
    words, out = unpack(w, 32), [0] * (n * m)
    for b in range(n):
        v = sum(words[n * l + b] << 32 * l for l in range(16)) * base ** m >> 512
        for d in reversed(range(m)):
            v, out[n * d + b] = divmod(v, base)
    return out


def lists(values, count):
    return [[values[1792 * k + i:1792 * (k + 1):7] for i in range(7)] for k in range(count)]


def flat(entries):
    return [entries[i][p] for p in range(256) for i in range(7)]


def mul(a, b):
    """The product in R, by one multiplication of integers."""
    x, y = (int.from_bytes(pack([v % q for v in z], 56), 'little') for z in (a, b))
    p = unpack((x * y).to_bytes(512 * 7, 'little'), 56)
    return [(p[i] - p[i + 256]) % q for i in range(256)]


def add(*terms):
    return [sum(t) % q for t in zip(*terms)]


def times(c, a):
    return [c * v for v in a]


def interpolate(values):
    """The element of R with value values[p] at 1753^(2 rev(p) + 1)."""
    return [sum(map(int.__mul__, row, values)) * pow(256, -1, q) % q for row in INVERSE]


POWER = [pow(1753, k, q) for k in range(512)]
INVERSE = [[POWER[-(2 * int(format(p, '08b')[::-1], 2) + 1) * k % 512] for p in range(256)] for k in range(256)]


def smp(w):
    x, y = unpack(w[:129024], 32), unpack(w[129024:], 64)
    pool = [bisect_right(C2, (y[j] >> 1 << 126) + (y[16 + j] >> 1 << 63) + (y[32 + j] >> 1)) for j in range(12)]
    m = [bisect_right(C1, v >> 1) for v in x]
    escapes = sorted((i for i in range(len(m)) if m[i] == 86), key=lambda i: (i % 32, i))
    for i, f in zip(escapes, pool):
        m[i] = f
    return [-a if v & 1 else a for a, v in zip(m, x)]


def cp(bits, y, j):
    return [((a % q << bits) + b) // q for a, b in zip(y, j)]


def dp(bits, u):
    return [(2 * a + 1) * q >> bits + 1 for a in u]


T = digits(O(b'T', b'', 7744), 121, q, 17)
TU, TV = lists(T, 1)[0], T[1792:2048]
LEVELS = 4, 8, 16, 32, 64, 128


def code(mu):
    bit = unpack(mu, 1)
    assert not any(bit[247:])
    w, p = [bit[0]] * 4, 1
    for n in LEVELS:
        g = bit[p:p + n - 1]
        g.append(sum(g) % 2)
        w, p = [a ^ b for a, b in zip(w, g)] + g, p + n - 1
    return w


def decode(top):
    L = {256: top}
    for n in reversed(LEVELS):
        L[n] = [min(abs(a), abs(b)) * (-1 if (a < 0) != (b < 0) else 1) for a, b in zip(L[2 * n][:n], L[2 * n][n:])]
    bit = [int(sum(L[4]) < 0)]
    w = bit * 4
    for n in LEVELS:
        y = [L[2 * n][n + i] + (-1) ** w[i] * L[2 * n][i] for i in range(n)]
        g = [int(v < 0) for v in y]
        if sum(g) % 2:
            g[min(range(n), key=lambda i: (abs(y[i]), i))] ^= 1
        bit, w = bit + g[:-1], [a ^ b for a, b in zip(w, g)] + g
    return pack(bit + [0] * 9, 1)


def key(sd):
    return lists([v - 2 for v in digits(O4(b'S', sd, 1408), 22, 5, 168)], 2)


def table(d, sg):
    v = digits(O4(b'X', d + sg, 54016), 844, q, 17)
    return [[interpolate(v[7 * i + j:12544:49]) for j in range(7)] for i in range(7)], lists(v[12544:], 1)[0]


def addr(sd, d, sg, X):
    (A, tb), (s, e0), w = X, key(sd), O4(b'E', sd + d + sg, 131872)
    L, jb = lists(smp(w[:129408]), 18), lists(unpack(w[129408:], 11), 1)[0]
    b = []
    for i in range(7):
        f = add(*(mul(L[2 * i][j], e0[j]) for j in range(7)), *(times(-1, mul(L[2 * i + 1][j], s[j])) for j in range(7)),
                L[14][i], times(6, L[15][i]), times(15, L[16][i]), times(90, L[17][i]))
        b.append(cp(11, add(*(mul(A[i][j], s[j]) for j in range(7)), f, tb[i]), jb[i]))
    return pack(flat(b), 11)


def mask(x, mu, ad):
    return bytes(a ^ b for a, b in zip(x, O(b'M', mu + ad, 16)))


def enc(d, sg, ek, mu, ad, X):
    (A, tb), b = X, lists(unpack(ek, 11), 1)[0]
    G = O4(b'Gc', mu + ad + d + sg + O(b'Hb', ek, 32), 3840)
    small = [v - 2 for v in digits(G[:1472], 23, 5, 168)]
    (r, e1), e2 = lists(small, 2), small[3584:3840]
    ju, jv = lists(unpack(G[1472:3712], 10), 1)[0], unpack(G[3712:], 4)
    u = [cp(10, add(*(mul(r[i], A[i][j]) for i in range(7)), e1[j], TU[j]), ju[j]) for j in range(7)]
    v = cp(4, add(*(mul(r[i], add(dp(11, b[i]), times(-1, tb[i]))) for i in range(7)), e2, TV), jv)
    return pack(flat(u), 10) + pack([(a + 8 * c) % 16 for a, c in zip(v, code(mu))], 4) + mask(d, mu, ad)


def dec(sd, c, ad, sg):
    """The verdict and the values decoded, before they are zeroed."""
    u, v, s = lists(unpack(c[:2240], 10), 1)[0], unpack(c[2240:2368], 4), key(sd)[0]
    z = add(dp(4, v), times(-1, TV), *(times(-1, mul(add(dp(10, u[j]), times(-1, TU[j])), s[j])) for j in range(7)))
    mu = decode([q - 4 * min(a, q - a) for a in z])
    d = mask(c[-16:], mu, ad)
    X = table(d, sg)
    return '%d %s %s' % (enc(d, sg, addr(sd, d, sg, X), mu, ad, X) == c, d.hex(), mu.hex())


def forced(h):
    w = bytearray(cshake(b'test', b'smp', 129408))
    for i in range(0, 32256, (2305, 53, 1)[h % 3]):
        w[4 * i:4 * i + 4] = bytes([w[4 * i] | 254, 255, 255, 255])
    for j in range(12 if h == 3 else 0):
        y = C2[19 * j + 9] - j % 2
        for l in range(3):
            w[129024 + 128 * l + 8 * j:129032 + 128 * l + 8 * j] = pack([2 * (y >> 63 * (2 - l) & (2 ** 63 - 1))], 64)
    return cshake(b'test', pack([v % 2 ** 32 for v in smp(bytes(w))], 32), 32).hex()


given, good, bad = {}, 0, []
for line in open('d87_vectors.txt'):
    name, value = line.rstrip().split(' ', 1)
    if name in ('sd', 'd', 'sg', 'mu', 'ad', 'dt', 'dt.d'):
        given[name] = bytes.fromhex(value)
        continue
    sd, d, sg, mu, ad = (given.get(k) for k in ('sd', 'd', 'sg', 'mu', 'ad'))
    checks = [(name, value)]
    if name in ('tab', 'id'):
        got = [{'tab': TAB, 'id': ID}[name].hex()]
    elif name == 'Tu0':
        got = ['%d %d %d' % (TU[0][0], TU[0][1], TU[1][0])]
    elif name == 'Tv255':
        got = [str(TV[255])]
    elif name == 'ek':
        X = table(d, sg)
        ek = addr(sd, d, sg, X)
        got = [ek.hex()]
    elif name == 'c':
        checks.append(('Dec(c)', '1 %s %s' % (d.hex(), mu.hex())))
        got = [enc(d, sg, ek, mu, ad, X).hex(), dec(sd, bytes.fromhex(value), ad, sg)]
    elif name.startswith('dec.'):
        got = [dec(sd, (bytes(2384), b'\xff' * 2384, ek[:2384])[int(name[4:])], ad, sg)]
    elif name == 'dt.sd':
        got = [cshake(b'F/kem', given['dt'] + ID, 32).hex()]
    elif name == 'dt.sg':
        got = [cshake(b'F/sg', given['dt'] + ID + bytes([8] * 16), 32).hex()]
    elif name.startswith('smp.'):
        got = [forced(int(name[4:]))]
    elif name.startswith('decode.q'):
        s = int(name[8:])
        got = [decode([s * (q - (i * i * 7 % 5 == 0) - 2 * q * (i == 200)) for i in range(256)]).hex()]
    else:
        m = int(name[7:])
        got = [decode([(i ** 3 // 11 + i // 3) % m - m // 2 for i in range(256)]).hex()]
    for (label, want), g in zip(checks, got):
        good += g == want
        bad += [label] * (g != want)
print('matched', good, 'mismatched', bad)
raise SystemExit(1 if bad or not good else 0)
