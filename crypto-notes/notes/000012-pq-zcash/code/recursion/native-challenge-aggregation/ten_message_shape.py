# parameter search and exact unit count for the ten-message wallet proof. unit = BLAKE3 compression (10,752 ANDs)
# b3: BLAKE3, ternary trees; ts512, sh512, b2b: TurboSHAKE256, SHAKE256 and BLAKE2b-512 with 512-bit nodes (19,200,
# 38,400 and 36,864 ANDs a call)
# E: bound of the agreement certificate on bad challenges (output only); the first size excludes the hint
from math import *


def E(D, A, n, mu, l):
    r = D / n
    T = mu + 0.5
    B = ceil(T / sqrt(r)) - 1
    H = l * ceil(T * T / (3 * r))
    psi = 1 + 4 * D * B
    return log2((2 * B - 1) * H + (n - D) / (A - D) * (l * B + H * psi) + l * (n - D - 1) * B)


def lev(m, d, tgt, mu, tmax):
    D = 2**m - 1
    for t in range(8, tmax + 1):
        n = t << d
        if D / n >= 0.5:
            continue
        A = ceil(n * sqrt(D / n) * (1 + 1 / (2 * mu)))
        if -t * log2((A - 1) / n) >= tgt:
            return t, n, A, floor(n * (A - D) / (A * A - n * D))


def cost(h, nb, e, t0, d0, k1, t1, d1, n2, j=None):
    # j: the first tree has the leaves of Lemma 8 with a linear X_g (512-bit nodes only); otherwise 32-byte salts
    m = 50 + e
    ms = [64, 128, 5 << (n2 + 1), 2 << (nb - n2), 194, m + 64, 2 << k1, 1 << (nb + 2 - k1)]
    W = sum(ms) * e
    if h == 'b3':
        p = lambda d: d // 3 * 2 + d % 3
        sb = lambda d: d // 3 * 3.75 + d % 3
        u = (
            t0 * (ceil(m / 8) + p(d0))
            + t1 * (ceil(((e << k1) - 4) / 8) + p(d1))
            + t0 // 2
            + t1 // 2
            + sum(ceil(x * e / 8) for x in ms)
            + 1
        )
        b = t0 * (m + 4 + 4 * sb(d0)) + t1 * ((e << k1) + 4 * sb(d1)) + W
        return u, 8 * b
    w, nw, rate = {'ts512': (19200 / 10752, 8, 17), 'sh512': (38400 / 10752, 8, 17), 'b2b': (36864 / 10752, 8, 16)}[h]
    # a sponge spends one word on tweak and padding; BLAKE2b takes the tweak in its parameter block
    c = lambda x: ceil((x + (h != 'b2b')) / rate)
    salt = 2 * nw + j / 32 if j else 4
    leaf = c(m) + c(salt) + c(2 * nw) if j else c(m + salt)
    u = t0 * (leaf + d0) + t1 * (c(e << k1) + d1) + c(t0 * nw) + c(t1 * nw) + sum(c(x * e + nw) for x in ms) + 2
    return u * w, 8 * (t0 * (m + salt + nw * d0) + t1 * ((e << k1) + nw * d1) + W)


for h, lam, e, g, tm in (
    ('b3', 130, 3, 20, 64),
    ('ts512', 134, 3, 20, 64),
    ('sh512', 134, 3, 20, 64),
    ('b2b', 134, 3, 20, 64),
):
    for nb in (10, 11, 12):
        for d0 in range(nb, nb + 4):
            best = None
            for k1 in (2, 3, 4, 5):
                for d1 in range(7, 14):
                    for mu1 in (3, 5, 8, 12, 20, 40, 100):
                        m1 = nb + 2 - k1
                        if m1 < 8 or d1 + k1 > nb + 5:
                            continue
                        b = lev(m1, d1, lam - g + 0.01, mu1, 200)
                        if not b:
                            continue
                        a = lev(nb + 2, d0, lam - g + log2(b[3]) + 0.01, 300, tm)
                        if not a:
                            continue
                        u, by = cost(h, nb, e, a[0], d0, k1, b[0], d1, 4 + (nb == 12))
                        if not best or u < best[0]:
                            best = (
                                round(u),
                                round(by / 1000),
                                'hint KB',
                                round(8 * e * 2**m1 / 1000),
                                'total',
                                round((by + 8 * e * 2**m1) / 1000),
                                't0',
                                a[0],
                                'k1',
                                k1,
                                'd1',
                                d1,
                                't1',
                                b[0],
                                'mu1',
                                mu1,
                                'L0,L1',
                                a[3],
                                b[3],
                                'logE',
                                round(E(2 ** (nb + 2) - 1, a[2], a[1], 300, 63), 1),
                                round(E(2**m1 - 1, b[2], b[1], mu1, 2**k1 - 1), 1),
                                'l',
                                round(log2(a[1]), 1),
                                round(log2(b[1]), 1),
                            )
            if best:
                print(h, lam, 'nb', nb, 'd0', d0, *best)

shape = ('ts512', 11, 3, 52, 12, 4, 30, 12, 4)
for j in (128, 176):
    u, by = cost(*shape, j)
    added = round((by - cost(*shape)[1]) / 1000, 1)
    print('ts512 nb 11 d0 12, leaves of Lemma 8 with j', j, round(u), 'added KB', added)
