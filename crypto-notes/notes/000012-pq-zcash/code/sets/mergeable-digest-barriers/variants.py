# Variants of the games: hiding for many commitments, terms of three kinds, a false total in one direction,
# and the sizes and hash calls of the two-message opening. The searches use the grid of bounds.py.
from functools import lru_cache
from math import comb, e, floor, lgamma, log, log2
import numpy as np
from mpmath import mp, mpf
from scipy.stats import binom

mp.dps = 60


def lC(n, r):
    return (lgamma(n + 1) - lgamma(r + 1) - lgamma(n - r + 1)) / log(2)


def th(B, r, d):
    a = 1 / r + d
    if a >= 1:
        return 0
    a0 = B ** (a - 1)
    k = (1 - a0**r) / (1 - a0)
    x = k * (a * (B - 1) - B**a + 1) / (B ** (r * a) - 1 - r * a * (B - 1))
    return x / (1 + x) if x > 0 else 0


RS = [1 + i / 100 for i in range(5, 150)] + [2.5 + i / 10 for i in range(0, 60)]


@lru_cache(None)
def bt(B, d):
    t, r = max((th(B, r, d), r) for r in RS)
    return floor(t * 1e4) / 1e4, round(r, 2)


def e1(n, t, B, l):
    m = np.arange(n + 1)
    return float(np.sum(binom.pmf(m, n, t) * 2.0 ** np.minimum(0, l - m * log2(B))))


# collision on disjoint sets: g=1-eps1, last term h=g/(1+d), three small terms each x=g*d/50
def cost_disjoint(n, N, l, B, d, t, N0=0, extra=0):
    g = 1 - e1(n, t, B, l)
    if g < 1e-9:
        return None
    h = g / (1 + d)
    x = g * d / 50
    lM2 = log2(d / e) + log2(N / h) / d
    if lM2 > 600:
        return None
    M2 = 2**lM2 + 1
    M1 = (N0 + N) / (e * x) + 1
    tt = x / (2 * N)
    T = (M1 + M2 + 1) * N + (N0 + N) / (tt * x) + extra
    p = g - h - 3 * x - N0 / (e * M2)
    if p <= 0:
        return None
    return log2(T / p), log2(T), p, g


Bs = sorted(set(int(1.12**i) for i in range(7, 260)))


def maxl(n, N, L, q=0):
    # L bounds log2(T/p)
    best = (0,)
    d0 = next(i for i in range(30, 9900) if log2(N) * (1 + 1e4 / i) + log2(i / 1e4 / e) <= L)
    for di in range(d0, min(9900, int(d0 * 1.12) + 3), max(1, d0 // 250)):
        d = di / 1e4
        c = sorted(
            (
                (bt(B, d)[0] * log2(B), B)
                for B in (Bs if n > 1000 else Bs[::3])
                if q == 0 or log2(n * B * q * N) + 24 < L
            ),
            reverse=True,
        )
        for _, B in (c[:2] if n > 1000 else c[:22:3]):
            t, r = bt(B, d)
            if t <= 0:
                continue
            ok = lambda l: (lambda z: z is not None and z[0] < L)(
                cost_disjoint(n, N, l, B, d, t, n * B * q, n * B * q + 2 * N if q else 0)
            )
            if not ok(best[0] + 1):
                continue
            lo, hi = best[0] + 1, int(n * log2(B)) + 2
            while hi - lo > 1:
                m = (lo + hi) // 2
                if ok(m):
                    lo = m
                else:
                    hi = m
            z = cost_disjoint(n, N, lo, B, d, t, n * B * q, n * B * q + 2 * N if q else 0)
            best = (lo, lo // 8, B, r, d, t, round(z[1], 2), round(z[2], 4), round(z[3], 3))
    return best


def longest_sum(nn, c, L, q=256):
    if nn > 1000:
        return maxl(nn, c * nn, L, q)
    N = c * nn
    best = (0,)
    d0 = next(i for i in range(30, 9900, 5) if log2(N) * (1 + 1e4 / i) + log2(i / 1e4 / e) <= L)
    for di in range(d0, min(9900, int(d0 * 2.2)), 5):
        d = di / 1e4
        for B in [2**j for j in range(2, 60)] + [3 * 2**j for j in range(1, 12)]:
            t, r = bt(B, d)
            if t <= 0:
                continue
            cs = lambda l: cost_disjoint(nn, N, l, B, d, t, nn * B * q, nn * B * q + 2 * N)
            ok = lambda l: (lambda z: z is not None and z[0] < L)(cs(l))
            l = best[0]
            while ok(l + 1):
                l += 1
            if l > best[0]:
                z = cs(l)
                best = (l, l // 8, B, r, d, t, round(z[1], 2), round(z[2], 4), round(z[3], 3))
    return best


def exact(n, N, l, B, r, d, t, q=256):
    # 60-digit value of log2 T, the advantage sum p/4 and log2 of T over half that sum
    B_, r, d, t = map(mpf, (B, str(r), str(d), str(t)))
    a = 1 / r + d
    a0 = B_ ** (a - 1)
    k = (1 - a0**r) / (1 - a0)
    x = k * (a * (B_ - 1) - B_**a + 1) / (B_ ** (r * a) - 1 - r * a * (B_ - 1))
    assert t <= x / (1 + x)
    s, p = mpf(0), (1 - t) ** n
    for m in range(n + 1):
        s += p * min(1, mpf(2) ** l / B_**m)
        p = p * (n - m) / (m + 1) * t / (1 - t)
    N0, g = n * B * q, 1 - s
    h, x = g / (1 + d), g * d / 50
    M2 = mp.ceil(d / mp.e * (N / h) ** (1 / d))
    M1 = mp.ceil((N0 + N) / (mp.e * x))
    tt = x / (2 * N)
    T = (M1 + M2 + 1) * N + (N0 + N) / (tt * x) + N0 + 2 * N
    p = g - ((N0 + N) / (mp.e * M1) + N0 / (mp.e * M2) + 2 * N * tt + x + N * (d / (mp.e * M2)) ** d)
    return [round(float(v), 4) for v in (mp.log(T, 2), p / 4, mp.log(8 * T / p, 2))]


# many challenges, two queries per term: the advantage sum is p/4, so log2(T/p) must stay below 128 - 3
for nn in (42, 43, 44, 45, 46, 4095):
    z = longest_sum(nn, 2, 125)
    x = exact(nn, 2 * nn, z[0], *z[2:6])
    assert x[2] < 128
    print(
        "many challenges, terms",
        nn,
        z[:6],
        "logT, sum, check",
        x,
        "log challenges",
        round(log2(nn * z[2]), 2),
        flush=True,
    )

# birthday search for 5 terms: the factor for guessing the entry at 170 bits, and the length without the guess
print("birthday, log guess at 170 bits", round(log2(5 * mp.ceil(2 ** (mpf(173) / 5)) / 2), 2))
best = None
for l in range(12, 256):
    R = mp.ceil(2 ** (mpf(l) / 2 + 1)) + 1
    B = mp.ceil(2 ** (mpf(l + 3) / 5))
    T = R * 10 + 5 * B * 256
    if mp.log(T / (mpf("0.6") / 8), 2) < 128:
        best = (l, l // 8, round(float(mp.log(T / (mpf("0.6") / 8), 2)), 2), round(float(mp.log(5 * B, 2)), 2))
print("birthday, many challenges: bits, bytes, check, log challenges", best)

# query-free sum of two spends, two outputs and a cap: Q commitments of each kind, advantage sum 1/12
Q = 2 * ((2**128 - 1) // (24 * 3 * 256 * 2))
l = (comb(Q // 2, 2) ** 2 * (Q // 2) - 1).bit_length() - 1
print("three kinds: log Q, bits, bytes", round(log2(Q), 2), l, l // 8)


# one-shot additive openings
def lK(q, s):
    a = [lC(q, i) for i in range(min(s, q) + 1)]
    m = max(a)
    return m + log2(sum(2 ** (x - m) for x in a))


def cost_oneshot(n, q, s, w):
    # w = 1: a false total in either direction; w = 2: in one direction only
    qv = (n + 1) * q
    z = n * q + qv
    g = 1 - (q // (s + 1)) / n
    k = lK(q, s)
    if g <= 0 or k > 200 or s > q:
        return None
    xi = g / 6
    Kp = 2**k * log(1 / xi) / xi + 1
    M = 3 * (q + Kp * (q + qv)) / (e * g) + 1
    ze = g / 1000
    t = g / (2000 * (n + 1) * z)
    T = (n + 1 + 2 * M) * q + 2 * q / (t * ze) + Kp * (q + qv)
    su = (g - 2 * w * n * z * t - g / 3 - 2 * xi - w * ze) / (2 * w) - z * t
    return log2(T / (su / 2)), log2(T), su


def largest_q(nn, w):
    best = 0
    for s in range(0, 140):
        ok = lambda q: (lambda z: z is not None and z[0] < 128)(cost_oneshot(nn, q, s, w))
        lo, hi = max(s, 1), 10**6
        if not ok(lo):
            continue
        while hi - lo > 1:
            m = (lo + hi) // 2
            if ok(m):
                lo = m
            else:
                hi = m
        best = max(best, lo)
    return best


for nn in (1, 3, 4, 15, 63, 511, 4094):
    a, b = largest_q(nn, 1), largest_q(nn, 2)
    print("one-shot openings, either and one direction", nn + 1, a, b, "loss %.2f%%" % (100 * (a - b) / a), flush=True)


# two-message opening
def blake3_calls(nbytes):
    return -(-nbytes // 64) + -(-nbytes // 1024) - 1


m, t = 133, 66
leaf, root = blake3_calls(8 + 16 + 32), blake3_calls(8 + 32 * m)
print(
    "BLAKE3 calls: commit, verify a party, H3", m * leaf + root, t * leaf + root, blake3_calls(4095 * 32 + (t + 1) * 16)
)
for m, t, h, f in ((133, 66, 32, 16), (133, 66, 32, 8), (261, 130, 48, 16)):
    print("m, t, hash bytes, field bytes", (m, t, h, f), "log C(m,t)", round(log2(comb(m, t)), 2), "q", m + 1, end=" ")
    print("second message", t * (f + 32) + (m - t) * h, "U", (t + 1) * f)
for T in (1, 2**128):
    Tp = T + 4096 * 201 + 1
    v = mpf(T + 1) / comb(133, 66) + mpf(T + 1) / 2**256 + mpf(Tp) ** 2 / 2**257
    print("balance bound with the reduction, over T/2^128:", round(float(v / (mpf(T) / 2**128)), 4))
print("signed range of 4,096 amounts over 2^64:", round(2 * 4096 * 2.1e15 / 2**64, 3))
