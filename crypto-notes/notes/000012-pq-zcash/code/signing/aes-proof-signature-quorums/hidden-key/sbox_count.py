# Counts the S-boxes of several AES blocks under one key, where S-boxes with the same input are counted once.
# Two inputs count as the same if they agree under each of 12 random keys.
# Then samples the two failures of Lemma 5 of aes-proof-signature-hiding in a toy field.
import random

random.seed(0)
rb = random.randbytes


def xt(a):
    return ((a << 1) ^ 0x11B) & 255 if a & 128 else a << 1


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = xt(a)
        b >>= 1
    return r


inv = [0] * 256
for a in range(1, 256):
    for b in range(1, 256):
        if mul(a, b) == 1:
            inv[a] = b
S = []
for a in range(256):
    x = inv[a]
    y = x
    for i in range(4):
        x = ((x << 1) | (x >> 7)) & 255
        y ^= x
    S.append(y ^ 0x63)


def ks(k, tr):
    nk = len(k) // 4
    nr = nk + 6
    w = [list(k[4 * i : 4 * i + 4]) for i in range(nk)]
    rc = 1
    for i in range(nk, 4 * (nr + 1)):
        t = w[-1][:]
        if i % nk == 0:
            t = t[1:] + t[:1]
            tr += t
            t = [S[x] for x in t]
            t[0] ^= rc
            rc = xt(rc)
        elif nk > 6 and i % nk == 4:
            tr += t
            t = [S[x] for x in t]
        w.append([a ^ b for a, b in zip(w[i - nk], t)])
    return w, nr


def enc(w, nr, p, tr):
    s = [p[i] ^ w[i // 4][i % 4] for i in range(16)]
    for r in range(1, nr + 1):
        tr += s
        s = [S[x] for x in s]
        s = [s[(i % 4) + 4 * ((i // 4 + i % 4) % 4)] for i in range(16)]
        if r < nr:
            o = []
            for c in range(4):
                a = s[4 * c : 4 * c + 4]
                o += [
                    xt(a[i]) ^ xt(a[(i + 1) % 4]) ^ a[(i + 1) % 4] ^ a[(i + 2) % 4] ^ a[(i + 3) % 4] for i in range(4)
                ]
            s = o
        s = [s[i] ^ w[4 * r + i // 4][i % 4] for i in range(16)]
    return bytes(s)


w, nr = ks(bytes(range(32)), [])
assert enc(w, nr, bytes.fromhex('00112233445566778899aabbccddeeff'), []).hex() == '8ea2b7ca516745bfeafc49904b496089'


def blk(d, j, grid):
    p = list(d)
    if grid:
        p[0] ^= j & 1
        p[4] ^= (j >> 1) & 1
        p[8] ^= (j >> 2) & 1
    else:
        p[0] ^= j
    return p


def count(kl, b, grid):
    d = rb(16)
    T = []
    for _ in range(12):
        tr = []
        w, nr = ks(rb(kl), tr)
        for j in range(b):
            enc(w, nr, blk(d, j, grid), tr)
        T.append(tr)
    return len(set(zip(*T)))


print('key bits, (blocks, boxes with a counter in one byte, boxes with its bits in three columns)')
for kl in (16, 24, 32):
    print(kl * 8, [(b, count(kl, b, 0), count(kl, b, 1)) for b in range(1, 8)])
# Lemma 5 over a field of 8 elements, with random tables of 64 entries for the blinder G and the pad.
# 'link toy': some blinder lets the link and the signature disagree on the key. 'pin toy': two seeds open one pin.
import itertools

n = 3
P = 0b1011


def m(a, b):
    r = 0
    for i in range(n):
        if b >> i & 1:
            r ^= a << i
    for i in range(2 * n - 2, n - 1, -1):
        if r >> i & 1:
            r ^= P << (i - n)
    return r


M = [[m(a, b) for b in range(8)] for a in range(8)]


def hank(v, x, rows):
    o = []
    for i in range(rows):
        t = 0
        for j, y in enumerate(x):
            t ^= M[v[i + j]][y]
        o.append(t)
    return tuple(o)


random.seed(1)
R = lambda k: tuple(random.randrange(8) for _ in range(k))
G = [R(5) for _ in range(64)]
Gs = set(G)
bad = 0
tr = 4000
g = G[5]
for _ in range(tr):
    mu = R(4)
    if any(
        tuple(a ^ b for a, b in zip(g, dl + hank(mu, dl, 3))) in Gs
        for dl in itertools.product(range(8), repeat=2)
        if dl != (0, 0)
    ):
        bad += 1
print('link toy', bad / tr, 'bound', 64 / 8**3)
pad = [R(10) for _ in range(64)]
bad = 0
tr = 3000
for _ in range(tr):
    nu = R(9)
    syn = [tuple(a ^ b for a, b in zip(hank(nu, p[:5], 5), p[5:])) for p in pad]
    if len(set(syn)) < 64:
        bad += 1
print('pin toy', bad / tr, 'bound', 64 * 63 / 2 / 8**5)
