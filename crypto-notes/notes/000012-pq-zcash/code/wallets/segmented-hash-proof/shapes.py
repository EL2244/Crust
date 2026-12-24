#!/usr/bin/env python3
# Round errors, calls, bytes, traffic of the two-owner shapes; rank for the replay count.
# Proximity terms come from integer certificates (m, b, H), in exact rationals.
from fractions import Fraction as Fr
from math import isqrt, log2

q = 2**192


def lg(x):
    x = Fr(x)
    s = x.numerator.bit_length() - x.denominator.bit_length()
    return -(s + log2(float(x / Fr(2) ** s)))


def ok(n, D, A, m, b, H):
    c = m * A
    s0 = (b + 1) * c - D * b * (b + 1) // 2
    s1 = c * b * (b + 1) // 2 - D * b * (b + 1) * (2 * b + 1) // 6
    e0 = n * m * (m + 1) // 2
    e1 = n * (m - 1) * m * (m + 1) // 6
    return D * b <= c and H >= max(b, m) and (H + 1) * s0 - s1 > (H + 1) * e0 - e1


def bound(n, D, A, b, H):
    return (H * ((A - D) * 2 * b + (n - D) * (1 + 4 * D * b)) + b * ((A - D) * (n - D) + (n - D))) // (A - D)


def cert(n, D, A):
    f = lambda m: (lambda c, B: (B + 1) * c - D * B * (B + 1) // 2 - n * m * (m + 1) // 2)(m * A, (m * A - 1) // D)
    hi = 1
    while f(hi) <= 0:
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    best = None
    for fr in range(100, 260, 4):
        m = max(hi, hi * fr // 100)
        c = m * A
        b = (c - 1) // D
        s0 = (b + 1) * c - D * b * (b + 1) // 2
        s1 = c * b * (b + 1) // 2 - D * b * (b + 1) * (2 * b + 1) // 6
        e0 = n * m * (m + 1) // 2
        e1 = n * (m - 1) * m * (m + 1) // 6
        if s0 <= e0:
            continue
        H = max(b, m, (s1 - e1) // (s0 - e0))
        assert ok(n, D, A, m, b, H)
        E = bound(n, D, A, b, H)
        if not best or E < best[0]:
            best = (E, m, b, H)
    return best


def thr(n, D, M):
    x = n * D * (2 * M + 1) ** 2
    r = isqrt(x)
    r += r * r < x
    return -(-r // (2 * M))


def table(s, Ms):
    a = list(map(int, s.split(',')))
    nb, nf = a[0], a[6]
    lv = [a[i : i + 4] for i in range(7, len(a), 4)]
    m = []
    c = nb + 8
    for k, d, t, g in lv:
        c -= k
        m.append(c)
    P = []
    for l, (k, d, t, g) in enumerate(lv):
        n = t << d
        D = (nf << (m[l] - m[-1])) - 1
        A = thr(n, D, Ms[l])
        assert A <= n
        P.append((n, D, A, n * (A - D) // (A * A - n * D), cert(n, D, A)))
    L0 = P[0][3]
    r = [
        ('rho', Fr(L0 * 3 * 2 ** (nb + 2), q)),
        ('z', Fr(126 * L0, q)),
        ('sc', Fr(2 * L0, q)),
        ('alpha', Fr(9 * L0, q)),
        ('lam2', Fr(L0, q)),
        ('sigma0', Fr(L0 * 2**31, q)),
    ]
    for l, (k, d, t, g) in enumerate(lv):
        n, D, A, L, ce = P[l]
        r.append((f'fold{l}', Fr(ce[0], q - 1) + Fr(2 * L, q)))
        if l:
            r.append((f'zeta{l}', Fr(L * (L - 1) // 2 * P[l - 1][1], q)))
        r.append((f'query{l}', (Fr(A - 1, n) ** t + Fr((t + 1) * (P[l + 1][3] if l + 1 < len(lv) else 1), q)) / 2**g))
    return r, P, lv


G = (3, 4, 6, 8, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 4096)
import random

# total block bits nu+1, six row variables
S = '''11,50,1,1,8,0,484,6,12,49,17,4,13,26,18
11,50,1,1,8,0,506,6,12,49,19,4,13,26,19
12,50,1,1,8,0,616,6,13,44,18,4,13,27,18
12,50,1,1,8,0,324,6,13,44,20,5,13,24,22
12,50,1,1,8,0,424,6,15,35,21,5,13,25,21
12,50,1,1,8,0,472,6,15,36,19,5,13,26,18'''.split()
for s in S:
    Ms = [64, 64]
    for _ in range(2):
        for l in range(2):
            Ms[l] = max(
                G, key=lambda M: min(lg(e) for a, e in table(s, Ms[:l] + [M] + Ms[l + 1 :])[0] if a[-1] == str(l))
            )
    r, P, lv = table(s, Ms)
    a = list(map(int, s.split(',')))
    nu = a[0] - 1
    nf = a[6]
    (k0, d0, t0, g0), (k1, d1, t1, g1) = lv
    m1 = nu + 3 - k1
    n0 = t0 << d0
    N0 = nf << k1
    path = lambda d: (d // 3 * 128 + d % 3 * 32, d // 3)
    sh = 24 * (63 + 2 * (nu + 8) + 5 + 12 + 28 + 1 + 64 + 12 + 2)
    mx = t0 * (512 + path(d0)[0]) + t1 * ((24 << k1) + path(d1)[0]) + 24 * nf + 8 + 376 + sh + 64 + 48 * (k1 + m1)
    mean = mx - 8 * (t0 * path(d0)[1] + t1 * path(d1)[1])
    print(s, 'min %.2f' % lg(max(e for _, e in r)), ' '.join('%s %.1f' % (x, lg(e)) for x, e in r))
    print('   P', P)
    print(
        '   n0',
        n0,
        'N0',
        N0,
        'cap',
        N0 // 8 - 33,
        'mean bytes',
        mean,
        'extra',
        8 * (3 * t0 + 4),
        'B->A',
        32 * n0 + 24 * N0 + 224 * t0 + sh,
        'trips',
        nu + 37,
        'log2 sqrt(2 kappa) %.1f' % ((log2(n0) - 255) / 2),
    )


# rank over K of R answers: unknowns 25 row words + 3 words of G
def kmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 64:
            a = (a ^ 0x1B) & (2**64 - 1)
    return r


def kinv(a):
    r = 1
    for _ in range(63):
        a = kmul(a, a)
        r = kmul(r, a)
    return r


def fmul(a, b):
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] ^= kmul(a[i], b[j])
    return [c[0] ^ c[3], c[1] ^ c[3] ^ c[4], c[2] ^ c[4]]


rf = lambda: [random.getrandbits(64) for _ in range(3)]


def rank(M):
    r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        iv = kinv(M[r][c])
        M[r] = [kmul(x, iv) for x in M[r]]
        for i in range(r + 1, len(M)):
            if M[i][c]:
                u = M[i][c]
                M[i] = [x ^ kmul(u, y) for x, y in zip(M[i], M[r])]
        r += 1
    return r


random.seed(1)
for R in (9, 10):
    for rep in range(3):
        M = []
        for _ in range(R):
            t = [rf()]
            for b in range(5):
                x = rf()
                hi = [fmul(e, x) for e in t]
                t = [[u ^ v for u, v in zip(e, h)] for e, h in zip(t, hi)] + hi
            l = rf()
            cols = t[:25] + [l, fmul(l, [0, 1, 0]), fmul(l, [0, 0, 1])]
            for i in range(3):
                M.append([c[i] for c in cols])
        print('runs', R, 'rank', rank(M), 'of 28')
