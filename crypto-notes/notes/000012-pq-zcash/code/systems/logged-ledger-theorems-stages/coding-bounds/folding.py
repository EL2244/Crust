"""Size model of a multi-level folded Reed-Solomon opening under one of the coding bounds of proofs.py.

Bytes are computed. The first entry of each option is a cost: a weighted count of the prover's hash calls,
table bytes and grinding, with fixed weights. It is used only to rank the options and is not printed."""

from math import log2 as lg, ceil, isqrt
from functools import lru_cache

HG = 33e-6  # weight of a hash call in the cost
GQ = 24  # most grinding bits at the queries
NR = 330  # rounds of the front


def sib(t, N):
    """Expected (siblings, distinct columns) of t openings in a tree of N leaves."""
    lv = []
    w = N
    while w > 1:
        lv.append(w)
        w /= 2
    lv.append(1)
    tc = [x * (1 - (1 - 1 / x) ** t) if x > 1 else 1 for x in lv]
    return sum(2 * tc[i + 1] - tc[i] for i in range(len(tc) - 1)), tc[0]


def par(l):
    """Pareto front in (cost, bytes)."""
    l.sort(key=lambda x: (x[0], x[1]))
    o = []
    for x in l:
        if not o or x[1] < o[-1][1] - 60:
            o.append(x)
    return o


def near(k):
    """Lengths just under a power of two."""
    return [31 << j for j in range(5, 23) if 2 * k <= 31 << j <= 32 * k]


def lst(N, k, A):
    """List size at agreement A."""
    return 1 if 2 * A >= N + k else N * (A - k + 1) // (A * A - N * (k - 1))


def cnt(k, N, m):
    """(agreement, bad fold coins) at multiplicity m under the cubic bound (after ePrint 2026/2056)."""
    d0 = k - 1
    A = -(-isqrt((2 * m + 1) ** 2 * d0 * N - 1) // (2 * m)) + 1
    return A, 8 / 3 * N * N * (m + 0.5) ** 3 / d0


def opts(reg, k, N, lam, wd):
    """(agreement, grinding bits at folds, extra words, list size, parameter)."""
    Q = 8 * wd
    o = []
    if reg == 'unique':
        return [((N + k + 1) // 2, max(0, ceil(lg(N + 2) + lam - Q)), 0, 1, 0)]
    if reg == 'general':
        r = (k - 1) / N
        for e in range(1, 12):
            eta = r / 2**e
            s = r + eta
            if s >= 0.9:
                continue
            A = ceil(s ** (1 / 3) * N)
            s = (A / N) ** 3
            eta = s - r
            L = lst(N, k, A)
            E = N * (1 - s**0.5) / eta + 2 / (eta * (s ** (1 / 3) - s**0.5)) + 2 * L
            o.append((A, max(0, ceil(lg(E) + lam - Q)), 1, L, e))
        return o
    for m in (3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 128, 256):
        A, E = cnt(k, N, m)
        if A > 0.9 * N:
            continue
        L = lst(N, k, A)
        o.append((A, max(0, ceil(lg(E + 2 * L) + lam - Q)), 1, L, m))
    return o


def front(g):
    """(cost, nonce bytes) of the front at g grinding bits."""
    return NR * HG * 2 ** max(g, 5), NR * (g > 7) + NR * (g > 15)


def lev(reg, k, N, R, cb, lam, nb, wd, l0):
    """One level: 2^R rows of dimension k and length N, cb bytes a column. Options (cost, bytes, parameters)."""
    o = []
    for A, gf, w, L, tg in opts(reg, k, N, lam, wd):
        if gf > 31:
            continue
        gz = max(0, ceil(lg(max(L * (L - 1) // 2, 1) * (R + (k - 1).bit_length())) + lam - 8 * wd)) if L > 1 else -99
        for gq in range(14, GQ + 1):
            t = ceil((lam - gq + 0.01) / -lg((A - 1) / N))
            s, u = sib(t, N)
            fm, fb = front(ceil(lam - 127)) if l0 else (0, 0)
            o.append(
                (
                    fm
                    + N * ((ceil(cb / 88) + 1) * HG + cb / 4 * lg(k) * 0.097e-6)
                    + HG * (2**gq + R * 2**gf + 2.0**gz),
                    fb + u * cb + nb * (s + 1) + wd * (w + 2 * R) + R * (gf // 8 + 1) + 4 + (L > 1) * 2,
                    ((R, k, N, A, t, gf, gq, L, tg),),
                )
            )
    return par(o)


@lru_cache(None)
def up(reg, m, dep, lam, nb, wd):
    """All upper levels over a message of m words."""
    o = [(0, wd * m, ())] if m <= 4096 else []
    if m < 128 or dep == 0:
        return o
    for R in (2, 3, 4, 5):
        k = -(-m >> R)
        u = up(reg, k, dep - 1, lam, nb, wd)
        for N in [k * r for r in (4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 256, 512, 1024, 2048, 4096)] + near(k):
            if N > 2**25:
                continue
            o += [
                (x[0] + y[0], x[1] + y[1], x[2] + y[2]) for x in lev(reg, k, N, R, wd << R, lam, nb, wd, 0) for y in u
            ]
        o = par(o)
    return o
