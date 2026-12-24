# Extraction bound with head proofs, with integer list lengths and draws chosen by a Lagrange multiplier.
# Usage: MODE CAP T PAIRS, MODE one of base, 62, item60, slot60 (the digits are digest bytes), noword (no word item);
# e.g. noword 999 1 '[(-2,0)]'
# CAP is log2 of the cap on collision costs (240: capped reading; 999: full widths), the error is 2^-T, and PAIRS lists
# the free numbers (a, e) to try.
# Collision costs, round errors and grinding bits are as in ../head_bits.py, the errors rounded down as in S10.
import math, itertools

q = 2.0**128


def So(p):
    return max(s for s in range(max(0, p * 32 // 33 - 2), p + 1) if s + -(-s // 32) <= p)


def read(al, ks, cz, cn):
    best = 1e300
    M = [1.1, 1.25, 1.5, 1.75, 2, 2.3, 2.7, 3.2, 4, 5, 7, 10, 16, 30]
    for m3 in M[2:13]:
        for m2 in M[3:]:
            for m1 in M[5:]:
                l = [math.ceil(k * m) for k, m in zip(ks, (m1, m2, m3))]
                p = [a / (a - k + 1) for a, k in zip(l, ks)]
                lo, hi = -200.0, 200.0  # multiplier: d/dnu (cz p nu^2/2q + cn l nu) = lam .84 p/(nu-3)^2

                def nus(lam):
                    o = []
                    for a, b in zip(l, p):
                        x = min(math.sqrt(lam * 0.84 * b / (cn * a)), (lam * 0.84 * q / cz) ** (1 / 3))
                        for _ in range(6):
                            x = math.sqrt(lam * 0.84 * b / (cn * a + cz * b * (x + 3) / q)) * 0.5 + x * 0.5
                        o.append(max(6, math.ceil(x) + 3))
                    return o

                for _ in range(18):
                    mid = (lo + hi) / 2
                    if sum(0.84 * b / (n - 3) for b, n in zip(p, nus(2.0**mid))) <= al:
                        hi = mid
                    else:
                        lo = mid
                nu = nus(2.0**hi)
                best = min(
                    best, cz * sum(b * n * n for b, n in zip(p, nu)) / 2 / q + cn * sum(a * n for a, n in zip(l, nu))
                )
    return best


def eps(lT, cap, a0, e, mode, j=36):
    T = 2.0**lT
    f = lambda x: 2.0 ** min(x, cap) / 2**0.5
    W, Ws, Wd, Wn = f(255.5), f(248), f(240), 2.0**127
    v = 6593 + 2 * e
    wh = 1 + v / (e + 1)
    l = 65536
    G = list(zip((119.5, 125, 119.7, 120.7, 115.6, 116, 111.5), (18,) * 6 + (20,)))
    ex = {'base': 0, '62': 0, 'item60': 1 / Wd, 'slot60': 1 / Wd, 'noword': 1 / Wn}[mode]
    ch = [2.0**-133] + [
        2.0**-x + T / Wd + (i == 0) * 1024 * T / W + (i == 2) * T / Ws for i, x in enumerate((133.2, 125.4, 125.8))
    ]
    # as LB in ../head_bits.py
    for c, db, xx in [(8, 0, 0)] + ([(1, 0 if mode == 'slot60' else 3, ex)] if mode != 'base' else []):
        ch += [
            2.0 ** (db - b)
            * c
            * (2.0**-x + T / Wd + (i == 0) * wh * l * T / W + (i == 6) * (v + 1) * T * (1 / Ws + xx))
            for i, (x, b) in enumerate(G)
        ]
    ks = (64, 13 * j, 64 * 13 * j)
    grp = 1 / Ws + 1 / Wd + 8 / Wd + 42 * wh / W + v / Ws
    X = max(grp + 4 / Wd + 39 / W, grp + (v * ex if mode in ('slot60', 'noword') else 0))
    C = {8: read(8 * a0, ks, 1, T * X)}
    for p in (9, 16335, 16360, 16384):
        Ps = a0 * So(p)
        C[p] = read((1 + a0 * p) / (1 + Ps) - 1, ks, 1 + Ps, T * (4 + Ps) * 43 / W)
    for cb, er, bs in (
        (4, (143.8, 126.4, 119.7, 118.4, 119.0, 124.4, 114.3, 115.5), (10, 20, 14, 14, 14, 9, 18, 17)),
        (1, (152.5, 126.4, 119.7, 118.4, 115.7, 112.3), (10, 19, 14, 14, 17, 20)),
    ):
        for i, (x, b) in enumerate(zip(er, bs)):
            if i != 1:
                ch.append(2.0**-b * (cb + a0 * 2**14) * (2.0**-x + T / W + (i == 0) * l * T / W))
            else:
                ch.append(
                    2.0**-b
                    * max(
                        sum((1 + a0 * p) * (2.0**-x + T / W) + C[p] for p in h)
                        for h in itertools.combinations_with_replacement(C, cb)
                        if sum(h) <= 2**14
                    )
                )
    return (
        4.25 * T * T / 2.0**256
        + 2.0**47 * T * (max(1 + a0 * 2**14, wh) / W + 1 / Wd)
        + 2 * T / Ws
        + T * max(ch)
        + T / Wn
        + T / Wd
        + T * T * 2.0**-254
        + 2.0 ** (30 - 119)
    )


import sys

mode, cap, t = sys.argv[1], float(sys.argv[2]), 2.0 ** -float(sys.argv[3])
best = (0,)
for a, e in eval(sys.argv[4]):
    lo, hi = (40.0, 70.0) if mode == 'noword' else (98.0, 120.0)
    for _ in range(11):
        m = (lo + hi) / 2
        if eps(m, cap, 2.0**-a, e, mode) <= t:
            lo = m
        else:
            hi = m
    best = max(best, (round(lo, 2), a, e))
print(sys.argv[1:4], best)
