"""The lack of proofs/pingo.md on the integers: exact masses of scores, with no convex bound and no transform."""
from math import ceil, floor, log

import numpy as np
from scipy.special import betainc
from scipy.stats import chi

STEP, WINDOW, CUT, EPS = log(2) / 256, 6.0, 2.0**-86, 2.0**-42.7
DITHER = STEP * (2.0**-10 + 2.0**-31)
TAILS = (1, 3 / 4, 1 / 2, 3 / 8, 1 / 4, 5 / 32, 3 / 32, 3 / 64, 3 / 128, 5 / 512, 2**-8, 2**-10, 2**-13, 2**-17, 2**-23, 2**-32)
ENDS = chi.isf(CUT + (1 - CUT) * np.array(TAILS[1:] + (0,)), 257)
CHANCE = -np.diff(np.array(TAILS + (0,)))
NODES, WEIGHTS = np.polynomial.legendre.leggauss(8)


def trim(x):
    start, m = x
    keep = np.flatnonzero(m > 1e-290)
    return start + keep[0], m[keep[0]:keep[-1] + 1]


def add(x, y): return trim((x[0] + y[0], np.convolve(x[1], y[1])))


def honest(b, shift=0.0):
    """(least value, masses) of an honest score: a normal value plus 'shift', rounded up with the chance that keeps the mean of its
    exponential. A shift by the largest dither, up or down, bounds the dithered score, since the rounding is monotone."""
    v = b * b
    cells = np.arange(floor(-37 * v**0.5 / STEP), ceil(37 * v**0.5 / STEP))
    t = (NODES + 1) / 2 * STEP
    d = np.exp(-(cells[:, None] * STEP + t + v / 2 - shift)**2 / (2 * v)) / (2 * np.pi * v)**0.5 * WEIGHTS * STEP / 2
    up = (d * np.expm1(t)).sum(axis=1) / np.expm1(STEP)
    return trim((cells[0], np.append(d.sum(axis=1) - up, 0) + np.append(0, up)))


def cheater(b, margin, sign, stretch=1 + 2.0**-10):
    """Masses of sign times the extreme score that a proof allows: the floor of (-sign B^2/2 + margin + stretch B Y) / STEP."""
    base = -sign * b * b / 2 + margin
    m = np.arange(floor(base / STEP), floor((base + stretch * b * ENDS[-1]) / STEP) + 2)
    y = np.maximum(m * STEP - base, 0) / (stretch * b)
    tail = sum(p * betainc(128, 0.5, np.clip(1 - (y / q)**2, 0, 1)) / 2 for p, q in zip(CHANCE, ENDS))
    tail[0] = 1
    return trim((m[0], -np.diff(tail)))


def totals(active, most, b, margin):
    """For 0 to 'most' cheaters: the masses of the largest total, and of the least total with its sign turned."""
    one, down, out = honest(b, DITHER), honest(b, -DITHER), []
    neg = (-(down[0] + len(down[1]) - 1), down[1][::-1])
    for single, bad in ((one, cheater(b, margin, 1)), (neg, cheater(b, margin, -1))):
        h = [(0, np.ones(1))]
        for _ in range(active):
            h.append(add(h[-1], single))
        c, row = (0, np.ones(1)), []
        for k in range(most + 1):
            row.append(add(h[active - k], c))
            c = add(c, bad)
        out.append(row)
    return list(zip(*out))


def high(total, top):
    """The mass of the terms K < 0 at or above the start of the window."""
    x = total[0] + np.arange(len(total[1])) - ceil(top / STEP)
    return float((total[1] * np.expm1(np.maximum(x, 0) * STEP)).sum())


def low(turned, top, n):
    """The mass of the terms K >= n below the end of the window."""
    x = turned[0] + np.arange(len(turned[1])) + ceil((top + WINDOW) / STEP) - 256 * n
    return float(2.0**-n * (turned[1] * -np.expm1(-np.maximum(x, 0) * STEP)).sum())


def beyond(total, nats):
    x = total[0] + np.arange(len(total[1]))
    return float(total[1][x * STEP > nats].sum())
