"""Chances of one attempt of local tests on cores (proofs/local-cores.md), and means of a schedule."""
from functools import lru_cache
from math import comb, exp, sqrt

import numpy as np
from scipy.special import ndtr

from _cores import Q, noise

G1, G2 = 2 ** 19, 261888
# The filter on challenges and the test of a piece on five polynomials, as local_cores_tables.py measures them: the share of
# challenges that pass, and the bound over the mean energy that one piece passes with 0.998, or all rests of a ramp with 0.99.
FILTER = {1700: 0.985, 2048: 0.9988}
CAP = {("signs 90/128", 1700): 1.668, ("signs 66/128", 1700): 1.70, ("normal", 1700): 1.74, ("normal", 2048): 1.81, ("rests", 1700): 2.02}
RHO1 = {3: 3.68, 3.5: 3.03, 4: 2.59, 5: 2.07, 6: 1.74, 8: 1.33}      # least width of s1 beside s2 of bound eta, at the price of ML-DSA-65


def _shifts(count, rng):
    out = []
    for _ in range(count):
        t0, total = rng.integers(-4095, 4097, (6, 256)), np.zeros((6, 256))
        for place, sign in zip(rng.choice(256, 49, replace=False), rng.choice([-1, 1], 49)):
            moved = np.roll(t0, place, axis=1)
            moved[:, :place] *= -1
            total += sign * moved
        out.append(total.ravel())
    return np.array(out)


CT0 = _shifts(200, np.random.default_rng(7))


@lru_cache(None)
def hints(spread, edge):
    """The chance of at most 55 hints, and their mean, for low bits uniform up to edge from a cut and added noise of this deviation."""
    s = max(spread, 1.0)
    over = lambda a: s * np.exp(-a * a / 2 / s / s) / sqrt(2 * np.pi) + a * ndtr(a / s)
    p, d = (over(CT0 - edge) + over(-CT0 - edge)) / (2 * (G2 - edge)), np.zeros((len(CT0), 57))
    d[:, 0] = 1
    for j in range(1536):
        x = p[:, j:j + 1]
        d, old = d * (1 - x), d
        d[:, 1:] += old[:, :-1] * x
    return float(d[:, :56].sum(1).mean()), float(p.sum(1).mean())


def chances(T, h, energy, slope, cap, limit, eta, sigma, r, r2, lost, rho1=None, second=None, more=0, table=None):
    """T makers, h surely honest, rests of this energy over the hidden variance. lost: points that the cut takes. more: further noise.
    table: the B of a solved table, at which the test is priced."""
    gamma = 1 - 64 * 1183 ** 2 * T / (h * sigma ** 2)
    B = sqrt(49 * 1280 * energy * cap * T / gamma) * (rho1 or RHO1[eta]) / sigma
    assert table is None or B <= table
    B = table or B
    spread = sqrt(T * (second or 1183 ** 2 / h) + noise(T, r, r2) ** 2 + more ** 2)
    return dict(B=B, gamma=gamma, bits=FILTER[limit] * exp(-T * (slope(B) * B + B * B / 2)), low=(1 - (32 * 49 * eta + lost) / Q) ** 1536,
                fit=(1 - 2 * ndtr(-(G1 - 196) / sigma)) ** 1280 * hints(round(spread, -2), round(49 * eta + lost / 32, -1))[0], void=T * 1536 / Q)


@lru_cache(None)
def session(bits, low, fit, K, J, stages, once=False):
    """A session opens the tops of K attempts and takes their bits (two rounds). Those that pass open their low parts J at a time, a
    stage a round. A pass takes the check and the release. Gives means for one signature, with one round for each check.
    once: the first group with a pass makes one check and one release, and the other attempts of the session close."""
    ps = low ** (1 / stages)

    @lru_cache(None)
    def left(n):      # rounds, cores, openings, releases, checks and the chance of a signature, while n attempts wait
        if n == 0:
            return np.zeros(6)
        g = min(n, J)
        out = np.array([sum(1 - (1 - ps ** s) ** g for s in range(stages)), g * sum(ps ** s for s in range(stages)) / stages, g, 0, 0, 0])
        for i in range(g + 1):
            ok = 1 - (1 - fit) ** (min(i, 1) if once else i)
            out = out + comb(g, i) * low ** i * (1 - low) ** (g - i) * (np.array([(i > 0) + ok / fit, 0, 0, ok / fit, i > 0, ok]) + (0 if once and i else 1 - ok) * left(n - g))
        return out
    t = sum(comb(K, n) * bits ** n * (1 - bits) ** (K - n) * left(n) for n in range(K + 1))
    return dict(attempts=K / t[5], rounds=(2 + t[0]) / t[5], cores=t[1] / t[5], openings=t[2] / t[5], releases=t[3] / t[5], checks=t[4] / t[5], last=t[2] / t[5] * ps ** (stages - 1))
