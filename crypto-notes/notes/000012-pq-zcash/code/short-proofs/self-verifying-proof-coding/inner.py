#!/usr/bin/env python3
# inner.py unique|mixed : history and service proofs resized; calls and bytes relative to the Johnson shapes; oracle =
# words coded by the prover
import sys
from math import ceil
from itertools import product
from search import tmin, pareto

src = sys.argv[1]
path = lambda d: 2 * (d // 3) + max(0, d % 3 - 1)
lv = (
    lambda w, t, d: t * (1 + ceil((w - 12) / 8) + path(d))
    + ceil(t * (2 if d % 3 else 1) / 2)
    + ceil(ceil(t / (64 // d)) / 8)
)
sib = lambda d: 4 * (4 * (d // 3) + max(0, d % 3 - 1))


def tot(k0, m0, fb, x):
    k = [k0]
    w = [64]
    m = m0
    for f in fb:
        m -= f
        k.append(1 << m)
        w.append(3 * ceil(k[-2] / k[-1]))
    return (
        sum(lv(a, t, d) for a, (t, d, g) in zip(w, x)) + ceil((3 * k[-1] + 1) / 8) + 2 * len(fb),
        sum(a * (t << d) for a, (t, d, g) in zip(w, x)),
        8 * (sum(t * (a + sib(d) + (8 if d % 3 else 4)) for a, (t, d, g) in zip(w, x)) + 3 * k[-1]),
        k,
        w,
    )


for nm, k0, m0, LR, base, calls, B, wr, TT in (
    ('history', 106496, 17, 12, [(56, 16, 19), (36, 16, 16), (25, 16, 17)], 2797, 168008, 8, (132, 140, 160)),
    ('service', 30720, 15, 10, [(45, 15, 20), (32, 14, 16), (24, 13, 18)], 2264, 132792, 0, (132, 140)),
):
    c0, u0, b0, _, _ = tot(k0, m0, (4, 4), base)
    for T in TT:
        o = []
        for fb in ((4,), (4, 4), (4, 3), (4, 5)):
            _, _, _, k, w = tot(k0, m0, fb, base)
            L = [
                pareto(
                    [
                        (a * (t << d) + 40 * 2**g, lv(a, t, d), (t, d, g))
                        for d in range(LR - 4, 17)
                        for g in range(15, 21)
                        for t in [tmin(kk, d, g, T, src, 1, 1 << 31 - wr, 8 * (wr > 0))]
                        if t and t <= 256
                    ]
                )
                for kk, a in zip(k, w)
            ]
            for x in product(*L):
                x = [y[2] for y in x]
                c, u, b, _, _ = tot(k0, m0, fb, x)
                o.append((round(u / u0, 2), c + calls - c0, b + B - b0, fb, x))
        for h in (0.35, 0.6, 1.0):
            y = min(
                (z for z in o if z[0] <= h and sum(2 ** q[2] for q in z[4]) <= 1.3 * 2**20),
                key=lambda z: z[1],
                default=None,
            )
            if y:
                _, _, _, k, w = tot(k0, m0, y[3], y[4])
                s = ';'.join('%d,%d,%d,%d' % ((f,) + q) for f, q in zip((0,) + y[3], y[4]))
                print(
                    nm,
                    src,
                    T,
                    'budget x%.2f' % h,
                    'oracle x%.2f calls %d (base %d) B %d' % (y[0], y[1], calls, y[2]),
                    s,
                    'dims',
                    k,
                )
