"""The rows of proofs/glaze-shaped.md, and the total of widened scores with its budget, level and tails.

Moments of scores, the ripple and the slack are the programs of _glaze_joined.py, read at Glaze's margin, comb and rounding of
14 bits. Glaze's rows come from code/glaze/core/src (params.rs, and list.rs for the centred rows). A widened row chooses m_1 and D_0,
and B and the level follow by the rules under Table 1. Chernoff's parameter runs up to
600, and below 0.9 / t in lower tails."""
import functools
import math
import os
import re
from collections import namedtuple
from math import ceil, exp, log, sqrt

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
from scipy.special import logsumexp

import _glaze_joined as J
import _glaze_rows as gr
from _glaze_joined import LN2, P, QA, STEP, UNIT, W, constant, honest_mgf

MARGIN, BITS, BUDGET, D_GLAZE = 0.0038, 14, 0.25, 0.016
GLAZE = J.LOW, J.HIGH, J.CHANCE
COMB = np.array(J.COMBS[128]) * UNIT
up = lambda x, digits: ceil(round(x * 10 ** digits, 6)) / 10 ** digits


def cheater(s, b, t, side=1, shells=GLAZE, nodes=40):
    """ln E exp(s a) for a cheater's largest (side 1) or least (side -1) score on these shells, by Lemma W3."""
    J.LOW, J.HIGH, J.CHANCE = shells
    try:
        return J.cheater_mgf(s, b, t, side, MARGIN, BITS, nodes)
    finally:
        J.LOW, J.HIGH, J.CHANCE = GLAZE


class Total:
    """The sum of h honest scores and T - h cheaters' ends. delta is an inversion integral on the line through the saddle point
    for the pair (h, near), moved by line. With moment, a function of s, that is the log moment of the whole sum. attempts is Q_a."""

    def __init__(self, signers, b, t, h=1, near=None, line=0.0, moment=None, attempts=QA, **form):
        self.signers, self.b, self.t, self.form, self.moment, self.attempts = signers, b, t, form, moment, attempts
        unit = 1 / (b * sqrt(signers))
        g = np.geomspace(1.5, 24 * unit, 40)
        fine = np.geomspace(g[0], g[-1], 2000)
        f = CubicSpline(g, self._above(g, h))(fine) - np.log(fine * (fine - 1))
        bend = np.log(2 * math.pi * np.maximum(np.gradient(np.gradient(f, fine), fine), 1e-3 / unit ** 2)) / 2
        rough = lambda x: (f - bend)[np.argmin(f - fine * x)] - x * fine[np.argmin(f - fine * x)] + log(attempts / BUDGET)
        self.near = near or brentq(rough, 1 / unit, 40 / unit)
        self.order = float(fine[np.argmin(f - fine * self.near)])
        w = np.linspace(0, 14 * unit, 141)
        self.z, self.dw = self.order + line + 1j * w, w[1]
        r = np.exp((1 - self.z) * LN2)
        self.kernel = np.log(np.exp(np.outer(self.z, COMB)).mean(1) * r / (1 - r) / self.z / 2)
        self.upper = None if moment or h == signers else cheater(self.z, b, t, **form)

    def _above(self, s, h):
        if self.moment:
            return self.moment(s)
        return h * honest_mgf(s, self.b, self.t) + ((self.signers - h) * cheater(s, self.b, self.t, **self.form).real if h < self.signers else 0)

    def delta(self, level, h=1):
        """Q_a E[delta]."""
        e = self.moment(self.z) if self.moment else h * honest_mgf(self.z, self.b, self.t) + ((self.signers - h) * self.upper if h < self.signers else 0)
        e = e - self.z * level + self.kernel
        f = np.exp(e - e[0].real).real
        return self.attempts * exp(e[0].real) * (f.sum() - f[0] / 2 - f[-1] / 2) * self.dw / math.pi

    def level(self, h=1, budget=BUDGET):
        return brentq(lambda x: log(self.delta(x, h) / budget), 0.97 * self.near, 1.03 * self.near, xtol=1e-8)

    @functools.cached_property
    def ends(self):
        """The parameters of Chernoff's bound, with a cheater's log moments, for upper and for lower tails."""
        out = []
        for side, top in ((1, 600.0), (-1, min(600.0, 0.9 / self.t) if self.t else 600.0)):
            g, fine = np.geomspace(1.0, top, 90), np.geomspace(1.0, top, 6000)
            out.append((fine, CubicSpline(g, cheater(side * g, self.b, self.t, side, **self.form).real)(fine)))
        return out

    def tail(self, x, h):
        """ln of Chernoff's bound on a total of upper ends from x > 0 on, or of lower ends up to x < 0."""
        g, c = self.ends[x < 0]
        return float((h * honest_mgf(g if x > 0 else -g, self.b, self.t) + (self.signers - h) * c - g * abs(x)).min())

    def parts(self, level, n, h, window=W):
        """Q_a times the means of delta, delta' and delta''."""
        g, c = self.ends[1]
        second = (h * honest_mgf(-g, self.b, self.t) + (self.signers - h) * c + g * (level + window - n * LN2)).min() - n * LN2
        third = J.SUP[128] * h * exp((self.signers - h) * self.ends[0][1][0] - level) * J.outside(self.b, self.t)
        return self.delta(level, h), self.attempts * exp(min(second, 0)), self.attempts * third

    def z_less_1(self, level, n, hs, window=W):
        """Q_a (Z - 1)."""
        return (1 + 1e-5) * max(sum(self.parts(level, n, h, window)) for h in hs)

    def split(self, level, n, hs, window=W, cuts=(11.4, -12.1)):
        """log2 of the chance of the split abort on totals in Game 7, at the worst h."""
        one = lambda h: [self.tail(level + P * UNIT - n * LN2, h), self.tail(level + window - P * UNIT, h), *(self.tail(x, h) - n * LN2 for x in cuts)]
        return max(logsumexp(one(h)) for h in hs) / LN2

    def cut(self, high, low, hs):
        """log2 of the chance of a total past two cuts that hold on all attempts."""
        return max(np.logaddexp(self.tail(high, h), self.tail(low, h)) for h in hs) / LN2

    def deep(self, level, hs, depth=40):
        """log2 of the mass of the terms K < -depth."""
        g, c = (x[200:] for x in self.ends[0])
        rest = depth * LN2 * (1 - g) - np.log1p(-np.exp((1 - g) * LN2)) - g * level
        return max((h * honest_mgf(g, self.b, self.t) + (self.signers - h) * c + rest).min() for h in hs) / LN2


def level(signers, b, t, h=1, budget=BUDGET, **form):
    """The level at which Q_a delta meets the budget, with h honest signers."""
    return Total(signers, b, t, h, **form).level(h, budget)


def ripple(om, t, b, d0):
    """log2 of eps[2], and of the least (2^22 eps[s])^s on the grid of s up to 200 that glaze_shaped_ripple.py takes."""
    value = lambda s: s * (22 + J.log_eps(s, om, t, b, d0, 128) / LN2)
    grid = np.geomspace(2, 200, 41)
    i = min(range(41), key=lambda j: value(grid[j]))
    return J.log_eps(2, om, t, b, d0, 128) / LN2, min(value(s) for s in np.linspace(grid[max(i - 1, 0)], grid[min(i + 1, 40)], 41))


class Row(namedtuple("Row", "kind base m1 d0")):
    """base is Glaze's row, and kind is "own" (Table 1) or "centred" (Table 2)."""
    name = property(lambda r: "%s; %d of %d" % (r.base.fmt.name, r.base.t, r.base.n))
    signers = property(lambda r: r.base.t)
    chain = property(lambda r: r.base.chain)
    honest = property(lambda r: list(r.base.honest))
    omega2 = property(lambda r: float(r.base.omega2))
    t = property(lambda r: STEP * r.m1)
    b0 = property(lambda r: r.base.b / 1e4)
    more = property(lambda r: max(0.0, r.d0 ** 2 - (1 + r.t) * D_GLAZE ** 2))  # what a larger D_0 adds to the square of B
    b = property(lambda r: up(sqrt((1 + r.t) * r.b0 ** 2 + r.more), 5))
    level0 = property(lambda r: r.base.level / 1000)

    @property
    def fall(r):
        """The fall of the level for Q_a delta = 0.25."""
        return level(r.signers, r.b0, 0.0) - level(r.signers, r.b, r.t)

    level = property(lambda r: up(r.level0 - r.fall, 3))


block = lambda level, window=W: exp(level) / (1 - exp(-window))


KEYS = {"G65": (gr.F65, gr.WIDE), "RIME": (gr.F87, gr.NARROW)}


def listed():
    """The rows of list.rs on the keys (7.2, 1.475) and (1.0, 0.663), by number."""
    text = open(os.path.join(J.HERE, "..", "..", "glaze", "core", "src", "list.rs")).read()
    out = {}
    for no, kind, rest in re.findall(r"listed\((\d+), (\w+), ([^)]*)\)", text):
        t, n, s, bits, d1, d2, _, b, lv, chain = [int(x.replace("_", "")) for x in re.findall(r"\d[\d_]*", rest)][:10]
        if kind in KEYS:
            out[int(no)] = gr.Row(*KEYS[kind], t, n, s, d1, d2, b, lv, chain, bits)
    return out


OWN = [Row("own", r, m1, 0.0169 if r.t == 5 else D_GLAZE) for r, m1 in zip(gr.table_3(), (397, 406, 400, 403, 394, 382, 389, 383, 299, 277, 258, 243))]
CENTRED = [Row("centred", listed()[no], m1, d0) for no, m1, d0 in
           ((7, 337, D_GLAZE), (12, 330, D_GLAZE), (20, 222, D_GLAZE), (25, 181, 0.0161), (26, 174, D_GLAZE), (28, 118, 0.0161))]
ROWS = OWN + CENTRED
