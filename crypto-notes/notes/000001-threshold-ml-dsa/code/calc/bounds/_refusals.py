"""The verifier's refusals at free widths: Lemmas 1 to 3 of proofs/lower-bounds/reject-counts.md (shared by scripts of this folder).

All functions return lower bounds on ln(1/chance), or the quantities that these bounds read.
"""
import functools
from fractions import Fraction
from math import comb, erf, exp, factorial, log, pi, sqrt

import numpy as np
from scipy.special import erf as verf, erfc as verfc
from scipy.stats import binom

N1, N2, TAU, Q = 1280, 1536, 49, 8380417
BOX, CELL, HINTS = 524092, 523776, 55          # gamma1 - beta, 2 gamma2, omega
LINE = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]   # hard pairs (rho2, rho1)
FLAT, STEEP = log(0.83 / 0.455) / log(2), log(11.2 / 6.3) / log(1.41)                        # the end slopes of the line
assert FLAT < 0.868 and 1.674 < STEEP
WEIGHTS = 1 / (1 + np.linspace(0.868, 1.674, 241))                                           # W1, with W2 / W1 in the range of Lemma 1
WIDEST, WIDE = 220000, 10.6


def on_line(r2):
    """The least rho1 that makes (rho2, rho1) a hard pair, for rho2 up to 16."""
    p, q = next((p, q) for p, q in zip(LINE, LINE[1:]) if r2 <= q[0])
    return p[1] * (r2 / p[0]) ** (log(q[1] / p[1]) / log(q[0] / p[0]))


def shift(first, second):
    """b0 at each weight W1: the least value over the corners of the line, at these geometric means."""
    w1, w2 = WEIGHTS, 1 - WEIGHTS
    logs = [w1 * np.log(N1 * TAU * r1 ** 2 / (first ** 2 * w1)) + w2 * np.log(N2 * TAU * r2 ** 2 / (second ** 2 * w2)) for r2, r1 in LINE]
    return np.exp(np.min(logs, axis=0) / 2)


def discount(order=1, t=1):
    """Gamma at each weight, for the bound on free inputs (order = t = 1) or on checked inputs."""
    w1, w2 = WEIGHTS, 1 - WEIGHTS
    return (1 - 2 * order * TAU * w1 / 5 / (256 * t)) ** w1 * (1 - 2 * order * TAU * w2 / 6 / (256 * t)) ** w2


def box(first, bound=BOX):
    """Lemma 2: 1280 R at the geometric mean of the first deviations."""
    return -N1 * log(erf(bound / first / sqrt(2)))


@functools.cache
def bins(step=8, last=90000):
    """Left ends x of bins for |V|, V a sum of 49 uniform values on [-4096, 4096], and the exact masses of the bins."""
    den = 8192 // step
    cdf = lambda num: sum((-1) ** k * comb(TAU, k) * (num - 2 * k * den) ** TAU for k in range(TAU + 1) if num > 2 * k * den)
    whole = factorial(TAU) * (2 * den) ** TAU
    values = [cdf(TAU * den + 2 * i) for i in range(last // step + 1)] + [whole]            # at |V| = i * step, times 49! (2 den)^49
    assert cdf(2 * TAU * den) == whole == 2 * values[0]
    return np.arange(len(values) - 1) * float(step), np.array([float(Fraction(2 * (b - a), whole)) for a, b in zip(values, values[1:])])


def crossing(sigma, v):
    """g: the mean of min(1, |sigma N - v| / 2 gamma2)."""
    above = lambda x: sigma * np.exp(-x * x / (2 * sigma ** 2)) / sqrt(2 * pi) - x * verfc(x / (sigma * sqrt(2))) / 2     # E (sigma N - x)+
    return (sigma * sqrt(2 / pi) * np.exp(-v * v / (2 * sigma ** 2)) + v * verf(v / (sigma * sqrt(2))) - above(CELL - v) - above(CELL + v)) / CELL


@functools.cache
def tangent(mean, centre, with_t0=True):
    """One line of Lemma 3, as (constant, slope): ln(1/chance of at most 55 hints) >= constant + slope ln(second).
    'mean' is lambda0, and the multiplier mu is read off psi near the width 'centre'."""
    tail = binom.cdf(HINTS, N2, mean / N2)
    eta = (1 - HINTS / N2) * binom.pmf(HINTS, N2, mean / N2) / (1 - mean / N2) / tail          # -Psi' / Psi
    assert log(tail) + eta * (mean - HINTS - 1) >= 0                                          # the line lies over 1 up to lambda = 56
    kappa = TAU * eta if with_t0 else eta
    x, mass = bins() if with_t0 else (np.zeros(1), np.ones(1))
    extra = (exp(kappa * sqrt(TAU / 12) / CELL), TAU / Q) if with_t0 else (1, 0)
    psi = lambda s: log(extra[0] * float(mass @ np.exp(-kappa * (crossing(s, x) if s else x / CELL))) + extra[1])     # s = 0: the limit
    mu = (psi(centre / 1.01) - psi(centre * 1.01)) / (2 * log(1.01))
    assert mu >= 0
    grid, s = [1000.0], 1000.0
    while s < WIDEST:
        s *= 1.0002 if abs(log(s / centre)) < 0.05 else 1.002 if abs(log(s / centre)) < 0.3 else 1.02
        grid.append(min(s, WIDEST))
    top = max(psi(a) + mu * log(b) for a, b in zip([0] + grid, grid))                         # H(mu): psi does not rise
    reads = N2 / TAU if with_t0 else N2
    return -log(tail) - eta * mean - reads * top, reads * mu


def widest():
    """ln(1/chance) if one polynomial of the second block is wider than WIDEST."""
    return -log(binom.cdf(HINTS, 256, float(crossing(float(WIDEST), np.zeros(1))[0])))


assert widest() > WIDE


def hints(second, lines):
    """Lemma 3 at the geometric mean of the second deviations: the best of some lines."""
    return min(WIDE, max([0.0] + [c + s * log(second) for c, s in lines]))
