"""Glaze's cost model (_glaze_costs.py) and its key check at two or three widths.
The rates of the hint check are measured ones, and the pool's bytes per attempt, with the links, lie within 6 B of four stored rows of the engine (glaze_costs.py, part 1)."""
from collections import namedtuple
from fractions import Fraction
from functools import cache
from math import ceil, exp, hypot, log, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri

import _capped_joint_glaze as GL
import _centred
import _glaze_key_check as kc
import _glaze_rows as gr

W, PROOF = 3.5, 55.5
Line = namedtuple("Line", "row dev0 short", defaults=(False,))  # dev0: the centred row's total deviation, or 0; short: masks modulo 1,048,583 and not q
fit = lambda x, y, degree: np.poly1d(np.polyfit(x, y, degree))
PLAIN = {"65": fit([21, 23, 25, 27], ndtri([.966, .885, .719, .491]), 2), "87": fit([21, 23, 25], ndtri([.928, .786, .549]), 2)}
CENTRED = [fit([21, 23, 25, 27, 29], ndtri(x), 2) for x in ([.997, .986, .940, .822, .619], [.997, .982, .929, .800, .589])]
SENT, RECEIVED = fit([13, 16, 19, 21], [1.461, 1.608, 1.753, 1.859], 1), fit([13, 16, 19, 21], [1.209, 1.322, 1.435, 1.510], 1)
inside = lambda s, bound: 1 - 2 * ndtr(-bound / s)


def format_pass(fmt, first, second, dev0):
    bound = 524092 if fmt.name == "65" else 524168
    if not dev0:
        return float(ndtr(PLAIN[fmt.name](second / 1e3)) * inside(first, bound) ** (256 * fmt.l))
    if fmt.name == "65":
        return float(_centred.hints(second, dev0) * _centred.box(first))
    t = (dev0 - 4e4) / 2e4
    hints = ndtr((1 - t) * CENTRED[0](second / 1e3) + t * CENTRED[1](second / 1e3))
    return float(hints * inside(first, bound) ** 1536 * inside(hypot(first, _centred.OFFSET), bound) ** 256)


def price(line):
    """kB sent, kB received and attempts per signer and later signature, the format's pass and the size of a block."""
    r = line.row
    a, passes = exp(r.level / 1000) / (1 - exp(-W)), format_pass(r.fmt, r.dev1, r.dev2, line.dev0)
    block, cells = max(1, round(a)), 32 * r.fmt.k * r.bits / 1e3 + 0.01
    prepared = block / (passes * (1 - (1 - 1 / a) ** block))
    sent = prepared * (cells + SENT(r.chain) + 0.214) + (PROOF + 32 * r.fmt.l * (20 if line.short else 23) / 1e3) / passes
    received = prepared * (0.06 + RECEIVED(r.chain) + 0.32 + (r.signers - 8) * 0.14 / 12) + ((r.t - 1) * PROOF + r.signers * (cells + 0.7)) / passes  # 0.7: seeds and paths, fitted to printed rows
    return sent, received, a / passes, passes, block


def variances(line):
    """The variances of Sigma_0 on the first part, the other rows and the centred row, and how many polynomials have each."""
    r, (v1, v2) = line.row, line.row.draw_variances
    if not line.dev0:
        return [v1, v2], [r.fmt.l, r.fmt.k]
    return [v1, v2, Fraction(12 * line.dev0 ** 2 - r.signers * ((gr.Q - 1) >> r.bits) ** 2, 12 * r.signers) - 256], [r.fmt.l, r.fmt.k - 1, 1]


class Check(kc.Model):
    """The key check on a rest with normal coefficients, whose variances over rho^2 on the two parts are var."""

    def __init__(self, line, var):
        v, shape = variances(line)
        rho = [x / 1000 for x in line.row.widths]
        self.row, self.score, self.shape = line.row, kc.both, np.array(shape, float)[:, None, None]
        self.weight = np.array([256 * var[min(j, 1)] * rho[min(j, 1)] ** 2 / float(x) for j, x in enumerate(v)])[:, None, None]

    def draw(self, rng, count):
        return rng.standard_gamma(self.shape, (len(self.shape), count, 128))

    def fails(self, grid, floor, runs=4):
        """The chance that one rest needs a square of B over each point of the grid, by splitting, and its standard error."""
        ladder = self.ladder(1, 1500, 10, grid.max(), floor)
        chance = np.array([self.run(10 + s, 1500, 10, ladder, grid)[0] for s in range(runs)])
        return chance.mean(0), chance.std(0, ddof=1) / sqrt(runs)


# ---- A quick fit of rows: the cap on the check's statistic at a chance of 2% for a key, and the level at Q_a (Z - 1) = 0.24.
@cache
def caps(shape, load, ratio, steps=10):
    """The quantiles 10^-1 to 10^-steps of mean + ratio sd over 128 roots, over the mean, by splitting."""
    rng, out, step, sh = np.random.default_rng(1), [], 0.6, np.array(shape, float)[:, None, None]
    w = (np.array(load) / shape)[:, None, None]
    score = lambda g: (lambda x: x.mean(1) + ratio * x.std(1))((w * g).sum(0))
    g = rng.standard_gamma(sh, (len(shape), 3000, 128))
    v = score(g)
    for _ in range(steps):
        out.append(np.quantile(v, 0.9))
        pick = rng.choice(np.flatnonzero(v > out[-1]), 3000)
        g, v = g[:, pick], v[pick]
        for _ in range(10):
            along = np.sqrt(2 * (1 - step * step) * g) + step * rng.standard_normal(g.shape)
            new = along * along / 2 + step * step * rng.standard_gamma(sh - 0.5, g.shape)
            t = score(new)
            keep = t > out[-1]
            g[:, keep], v[keep] = new[:, keep], t[keep]
            step = min(0.9, step * np.exp(keep.mean() - 0.4))
    return out


def cap_at(tail, shape, load, ratio):
    steps = 10 if tail >= 1e-10 else 14
    assert tail >= 10.0 ** -steps
    return np.interp(-np.log10(tail), range(1, steps + 1), caps(shape, load, ratio, steps))


@cache
def slopes(signers, cheaters):
    bs = np.array([0.03, 0.04, 0.05, 0.065, 0.08, 0.11, 0.14, 0.17, 0.21, 0.26, 0.32])
    lack = lambda level, b: GL.clip_mass(signers, b, level, (32, 2), 0.004, cheaters) + 72 * log(2) - log(0.24)
    return bs, np.array([brentq(lack, 0.3 * sqrt(signers) * b, 30 * sqrt(signers) * b, args=(b,), xtol=1e-4) / b for b in bs])


SHAPES = {("65", False): ((5, 6), (0.45, 0.55)), ("65", True): ((5, 5, 1), (0.50, 0.48, 0.02)),
          ("87", False): ((7, 8), (0.07, 0.93)), ("87", True): ((7, 7, 1), (0.095, 0.87, 0.035))}  # typical shares of the load


def cheapest(fmt, widths, t, n, signers, var, rests, centred, short=False):
    """The row with the least sum of both directions on a grid of widths."""
    cap = cap_at(0.02 / rests, *SHAPES[fmt.name, centred], fmt.spread / fmt.tau)
    best = None
    for first in range(100000, 147501, 2500):
        for second in range(21000, 33001, 500) if centred else range(18000, 27501, 250):
            for dev0 in range(40000, 60001, 5000) if centred else (0,):
                line = Line(gr.Row(fmt, widths, t, n, signers, first, second, 0, 0, 0, 11), dev0, short)
                v, shape = variances(line)
                if v[1] < 2 * 1200 ** 2 or format_pass(fmt, first, second, dev0) < 0.3:
                    continue
                square = fmt.tau * var * cap * sum(256 * s * (widths[min(j, 1)] / 1000) ** 2 / float(x) for j, (x, s) in enumerate(zip(v, shape)))
                b = sqrt(max(square * 1.005 / (1 - float(line.row.omega2)), square + 0.016 ** 2))
                if b > 0.32:
                    continue
                level = b * float(np.interp(b, *slopes(signers, t - 1)))
                chain = ceil((level + W + 9.5 * b * sqrt(signers)) / log(2))
                line = line._replace(row=line.row._replace(b=round(1e4 * b), level=round(1e3 * level), chain=chain))
                if best is None or sum(price(line)[:2]) < sum(price(best)[:2]):
                    best = line
    return best


# The rows of Table 4, on ML-DSA-87 with the widths (1.0, 0.663): T, N, signers, two deviations, B, the level, the chain, and the centred row's deviation.
ROWS = [Line(gr.Row(gr.F87, gr.NARROW, *x[:8], 11), x[8]) for x in (
    (13, 19, 13, 107500, 21500, 1097, 3753, 16, 0), (17, 25, 17, 115000, 23250, 1275, 4960, 20, 0),
    (13, 19, 19, 107500, 20500, 718, 2972, 14, 0), (17, 25, 25, 112500, 21500, 803, 3806, 17, 0),
    (13, 19, 13, 107500, 24500, 923, 3168, 15, 50000), (17, 25, 17, 115000, 26000, 1094, 4274, 18, 50000),
    (13, 19, 19, 102500, 22500, 625, 2595, 13, 55000), (17, 25, 25, 105000, 24000, 685, 3261, 15, 50000))]
