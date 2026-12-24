#!/usr/bin/env python3
"""example_best.py: best k, t, s at the rate and data size of the running example; uniform short multipliers over B (s repetitions; s=2 is K=2^64) against the quotient form. 128 bits; 20 or 21 ground at the queries, and 3 before the projection in the quotient form."""

from bounds import *
from math import lgamma
from multiprocessing import Pool

lC = lambda a, b: (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)


def short(n, k, L, s, A, k2, lam):
    b = lambda N, v: lC(n, N + v) - lC(A - v, N)
    for e in range(k // (12 * s), A - k + 1):
        for r in range(e // 2, min(2 * e - 2, A - k - e, A - k2) + 1):
            if b(k + e - 1, r + 1) - s * L * (r + 1) <= -lam - 0.2:
                if (
                    lse(
                        [b(k + e - 1, r + 1) - s * L * (r + 1)]
                        + [b(k + o, 2 * o + 1) - s * L * (e + o) for o in range(r - e + 1)]
                    )
                    <= -lam
                ):
                    return e, r
                if b(k + e - 1, r + 1) - s * L * (r + 1) <= -lam - 30:
                    break


def f(x):
    k, g = x
    n = k * 230685 // 414
    w = -(-87354 // k)
    out = []
    for t in (12, 13, 14, 15):
        A = int(n * 2 ** (-(128 - g) / t)) + 1
        q = t * (4 * w + 32 * (ceil(log2(n / t)) + 1))
        for s in (1, 2, 3):
            m = min((4 * (k // m) + 3 * m, m) for m in range(1, k) if k % m == 0)
            x = short(n, k, 32, s, A, k + 3 * m[1], 128)
            if x:
                out.append(('multipliers', q + 4 * (s * (k + x[0] - 1) + k + m[0]), k, w, t, s, A, x, m[1]))
            if s == 3 or t == 15:
                continue
            sh = Sh(n, k, 32, s, A)
            o = prep(sh, 125, 3, 4, 1)
            if not o:
                continue
            m = min((4 * (k // m) + 4 * (m - 1), m) for m in range(1, k) if k % m == 0)
            b = q + 4 * (m[0] + s * (k - 1))
            l = least(sh, lambda l: Law('strata', 32, 4, l, 128 - log2(l + 1), w), o, 128, True, k // 12, k // 3)
            out.append(('short', b + 16 * l, k, w, t, s, A, (l, o[0][0]), m[1]))
            e = least(sh, lambda c: Law('long', 32, c, uniform=True, refuse=False), o, 128, False, k // 3, k)
            out.append(('long', b + 4 * e, k, w, t, s, A, (e, o[0][0]), m[1]))
    return out


ks = sorted({a * b for a in range(18, 33) for b in range(a, a + 10) if 480 <= a * b <= 900})
for g in (20, 21):
    with Pool() as P:
        R = [x for v in P.map(f, [(k, g) for k in ks], 1) for x in v]
    print(g, 'bits ground at the queries')
    for nm in ('multipliers', 'short', 'long'):
        for t in (12, 13, 14, 15):
            for s in (1, 2, 3):
                v = [x for x in R if x[0] == nm and x[4] == t and x[5] == s]
                if v:
                    print(min(v, key=lambda x: x[1]), flush=True)
