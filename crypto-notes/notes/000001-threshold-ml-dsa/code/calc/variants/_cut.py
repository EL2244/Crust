"""The ratio at a release for proofs/pingo-quantum-database.md, on the integers, with the bounds of _shared_lack.py."""
from math import ceil, floor, log, log2

import numpy as np

from _pingo import margin
from _shared_lack import *

QA, SLACK, ODDS = 2.0**72, 1 + 1e-5, (1 + EPS) / (1 - EPS)


def tilted(b, shift):
    """Masses of a score under the weight exp(STEP n): a normal of mean +B^2/2, rounded up with the tilted chance, which is monotone."""
    v = b * b
    cells = np.arange(floor(-37 * b / STEP), ceil(37 * b / STEP))
    t = (NODES + 1) / 2 * STEP
    d = np.exp(-(cells[:, None] * STEP + t - v / 2 - shift)**2 / (2 * v)) / (2 * np.pi * v)**0.5 * WEIGHTS * STEP / 2
    up = (d * -np.expm1(-t)).sum(axis=1) * np.exp(STEP) / np.expm1(STEP)
    return trim((cells[0], np.append(d.sum(axis=1) - up, 0) + np.append(0, up)))


def powers(x, k):
    out = [(0, np.ones(1))]
    for _ in range(k):
        out.append(add(out[-1], x))
    return out


turn = lambda x: (-(x[0] + len(x[1]) - 1), x[1][::-1])
above = lambda x, u: np.append(np.cumsum(x[1][::-1])[::-1], 0.0)[np.clip(u - x[0] + 1, 0, len(x[1]))]
below = lambda x, u: np.append(0.0, np.cumsum(x[1]))[np.clip(u - x[0] + 1, 0, len(x[1]))]


class Row:
    def __init__(self, b, a, f):
        self.a, self.f, m = a, f, min(f, a - 1)
        self.up, self.down = powers(tilted(b, DITHER), a), powers(turn(tilted(b, -DITHER)), a)
        hu, hd = powers(honest(b, DITHER), a), powers(turn(honest(b, -DITHER)), a)
        cu, cd = powers(cheater(b, margin(b), 1), m), powers(cheater(b, margin(b), -1), m)
        self.ru = {(c, i): add(cu[c], hu[i]) for c in range(m + 1) for i in range(m - c + 1)}
        self.rd = {(c, i): add(cd[c], hd[i]) for c in range(m + 1) for i in range(m - c + 1)}

    def cases(self, top, n, move=0, falls=False, first=False):
        """For each count of cheaters at the toss: two bounds on the logarithm of the ratio r and the geometric mass times the chance of the window, over all
        totals and all counts of falls (only the count 0 if 'first')."""
        v0, v1 = ceil(top / STEP), ceil((top + WINDOW) / STEP)
        u = np.arange(-3000, 256 * n + 3000)
        low, geo, out = u <= (v0 + v1) // 2, -np.expm1(-STEP) * np.exp(-STEP * u) * (1 + EPS), []
        for c in range(min(self.f, self.a - 1) + 1):
            late, parts = min(self.f - c, self.a - c - 1) if falls else 0, []
            for i in range(1 if first else late + 1):
                h = self.a - c - i
                big, small, end = self.up[h], turn(self.down[h]), u - 256 * n  # scores moved up and down by the largest dither
                out_most, out_least = above(big, u) + below(small, end), above(small, u) + below(big, end)
                in_least = np.where(low, below(big, u) - below(small, end), above(small, end) - above(big, u))
                in_most = np.where(low, below(small, u) - below(big, end), above(big, end) - above(small, u))
                most = np.where(in_least > 1e-250, np.log1p(ODDS * out_most / np.maximum(in_least, 1e-250)), 575.0)
                least = np.log1p(out_least / ODDS / np.maximum(in_most, 1e-250))
                reach = np.where(low, above(self.ru[c, i], v0 - late * move - u - 1), above(self.rd[c, i], u - v1 - late * move))
                on = reach > 0
                parts.append((least[on], most[on], (geo * reach)[on]))
            out.append(tuple(np.concatenate(x) for x in zip(*parts)))
        return out


def moment(cases, beta, cap):
    """Q_a times the moment m_beta. A total is far if the upper bound on its ratio passes the cap; one whose bounds straddle the cap counts here too."""
    return QA * SLACK * max((w * np.exp(-np.minimum(r, cap)) * np.expm1(np.minimum(beta * np.minimum(r, cap), 500)) * (l <= cap)).sum() for l, r, w in cases)


stop = lambda cases, cap: QA * SLACK * max((w * np.exp(-l) * (r > cap)).sum() for l, r, w in cases)
heavy = lambda cases, cap: QA * SLACK * max((w * -np.expm1(-r) * (r > cap)).sum() for l, r, w in cases)
CAPS, ORDERS = np.geomspace(1e-5, 60, 700), np.geomspace(1.5, 2**14, 160)


def least_cap(cases, rule, aim):
    lo, hi = 0, len(CAPS) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if rule(cases, CAPS[mid]) <= aim else (mid + 1, hi)
    assert rule(cases, CAPS[lo]) <= aim
    return CAPS[lo]


def factor(cases, cap, bits=94):
    """log2 X and the order, for a chance 2^-bits that the product passes X."""
    return min(((bits + moment(cases, beta, cap) / log(2)) / beta, beta) for beta in ORDERS)
