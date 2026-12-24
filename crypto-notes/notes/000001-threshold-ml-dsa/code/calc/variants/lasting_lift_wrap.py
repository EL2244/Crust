#!/usr/bin/env python3
"""The chance that the lift of an honest set-up wraps modulo P (specs/glaze-lasting.md, section 12; step 2 of proofs/glaze-lasting-pool-setup.md).
Run: python3 lasting_lift_wrap.py   (from code/calc/variants; needs numpy and mpmath; a few seconds)

Each value of the key and of its square, at most eta^2 n' in size, lies under the sum of T masks from Chain(13), and a union runs over all values. The form is that of the
crate: degree 256, rank 32. Three counts: the masks as normal values, which is the second term of fails in _lasting_setup.py; the draw of the largest weight from the table of
Gauss (specs/moulin-signing.md, section 2.1), summed exactly over T dealers, with the twelve lower draws as normal values; and a Chernoff bound on this table for all draws.
The draws are taken as independent. Controls: on a chain of 14 the first count meets fails of _lasting_setup.py, and drawn sums pass a level of 3.5 deviations at the rate
of the second count and not at that of a chain with the largest weight 3% higher. The three counts must also keep their order and distance on each line.
"""
import sys
from dataclasses import replace
from importlib import import_module
from math import erfc, log2, sqrt

import numpy as np
from mpmath import cosh, exp, floor, log, mp, mpf

from _lasting_setup import LATE, P, Form, conditions, width

mp.dps = 60
CHAIN = import_module("_moulin").CHAIN
TOP = 155
rho = [exp(-mpf(k * k) / (2 * mpf("13.2") ** 2)) for k in range(TOP + 1)]
mass = [floor(2 ** 128 * x / (1 + 2 * sum(rho[1:]))) / 2 ** 128 for x in rho]
mass[0] = 1 - 2 * sum(mass[1:])      # the chance of each of k and -k, and of 0
TABLE = np.array([float(mass[abs(k)]) for k in range(-TOP, TOP + 1)])
room = lambda f: P / 2 - f.eta ** 2 * f.degree


def normal(f):
    return f.dealt * erfc(room(f) / (width(f.wide) * sqrt(2 * f.signers)))


def on_table(t, weights, level):
    """The chance that a sum of t chains passes level in size."""
    top = np.ones(1)
    for _ in range(t):
        top = np.convolve(top, TABLE)
    low = 13.2 * sqrt(2 * t * sum(a * a for a in weights[:-1]))
    return sum(p * erfc((level - weights[-1] * (k - TOP * t)) / low) for k, p in enumerate(top))


def chernoff(t, weights, level):
    moment = lambda x: log(mass[0] + 2 * sum(mass[k] * cosh(x * k) for k in range(1, TOP + 1)))
    x = mpf(level) / (t * mpf("13.2") ** 2 * sum(a * a for a in weights))
    return float(2 * exp(t * sum(moment(x * a) for a in weights) - x * level))


if __name__ == "__main__":
    late = Form(degree=256, rank=32, bits=132, **LATE)
    weights = CHAIN[:late.wide[0]]
    longer = replace(late, wide=(14, None))
    one = abs(normal(longer) / conditions(longer)["fails"] - 1) < 1e-9 < 1 < normal(longer)
    rng, runs, level = np.random.default_rng(1), 400000, 3.5 * width(late.wide) * sqrt(17)
    sums = sum(float(a) * rng.choice(np.arange(-TOP, TOP + 1), size=(runs, 17), p=TABLE / TABLE.sum()).sum(1) for a in weights)
    seen = int((np.abs(sums) > level).sum())
    want, off = (runs * on_table(17, w, level) for w in (weights, weights[:-1] + [1.03 * weights[-1]]))
    two = abs(seen - want) < 3 * sqrt(want) < abs(seen - off)
    print("controls: a chain of 14 wraps at %.0f values in the mean, as in fails: %s; %d of %d sums pass 3.5 deviations, for %.0f +- %.0f, and %.0f with the wider chain: %s"
          % (normal(longer), "holds" if one else "MISSED", seen, runs, want, sqrt(want), off, "holds" if two else "MISSED"))
    print("%d values; a mask has the width 2^%.2f, and P/2 is 2^%.2f" % (late.dealt, log2(width(late.wide)), log2(P / 2)))
    print("T | P/2 in deviations of the sum | log2 of the chance of a wrap: normal masks; on the table; Chernoff bound")
    three = True
    for t in (7, 13, 17, 25, 32):
        f = replace(late, signers=t, parties=max(t, 25))
        a, b, c = log2(normal(f)), log2(f.dealt * on_table(t, weights, room(f))), log2(f.dealt * chernoff(t, weights, room(f)))
        three = three and abs(a - b) < 0.1 and 0 < c - b < 7
        print("%d | %.2f | %.1f; %.1f; %.1f" % (t, room(f) / (width(f.wide) * sqrt(t)), a, b, c))
    print("on each line the two counts agree within 0.1, and the bound lies above them by under 7: %s" % ("holds" if three else "MISSED"))
    sys.exit(0 if one and two and three else 1)
