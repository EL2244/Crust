"""Pingo sized for a count of attempts at each party: counts, level, chain, masks and loss."""
from contextlib import contextmanager
from fractions import Fraction
from math import comb, log, log2

import numpy as np

import _pingo as model
from _adaptive import slack
from _shared_lack import CUT, high, low, totals

EACH, WIDE, NARROW, EPS = 44, 43, 34, 2.0**-42.7
_mass = [Fraction(comb(32, g), 2**32) for g in range(33)]
J = sum(float(b - a) * log(b / a) for a, b in zip(_mass, _mass[1:]))


def count(parties, signers, f, each=EACH, copies=False):
    """log2 of the attempts that the proof pays for, at one party alone or under copies."""
    return each + log2(parties if copies else (parties - f) / (signers - f))


def cases(active, f, b, falls=True):
    """The two totals for each number of cheaters at the toss, moved by what later falls can add."""
    s = slack(b) if falls else 0
    move = lambda x, c: (x[0] + min(f - c, active - c - 1) * s, x[1])
    return [(move(u, c), move(d, c)) for c, (u, d) in enumerate(totals(active, min(f, active - 1), b, model.margin(b)))]


def lack(sums, top, n, logq):
    return (1 + 1e-5) * 2.0**logq * max(high(u, top) + low(d, top, n) for u, d in sums)


def least(sums, logq, large=0.265, small=0.01):
    """(level, chain, Q (Z - 1)) by the rule of the base, read at 2^logq attempts."""
    top = next(x / 100 for x in range(20, 800) if max(high(u, x / 100) for u, _ in sums) * 2.0**logq <= large)
    n = next(n for n in range(8, 40) if max(low(d, top, n) for _, d in sums) * 2.0**logq <= small)
    return top, n, lack(sums, top, n, logq)


@contextmanager
def sized(logq=72, step=WIDE, f=None, *modules):
    """Inside, the model fits level and chain at 2^logq attempts, beside falls if f is given, and masks take the step 2^(m + step).
    modules lists further modules that hold their own names exact and width."""
    new = dict(exact=lambda active, cheats, b: least(cases(active, cheats if f is None else f, b, f is not None), logq), width=lambda *_: step)
    old = [(m, k, getattr(m, k)) for m in (model, *modules) for k in new if hasattr(m, k)]
    for m, k, _ in old:
        setattr(m, k, new[k])
    try:
        yield
    finally:
        for m, k, v in old:
            setattr(m, k, v)


def loss(c0, z, active, f, logq, eta=1.0, uses=None, blocks=None, edge=2.0**-9, level=192):
    """Bits lost at an advantage of 2^-level, with all statistical terms at zero and the best two orders."""
    q = 2.0**logq
    blocks = blocks or q
    sampler = q * active * 2.0**-81.6 + 2.0**-60 + blocks * (active * active - active + f + 1) * 1280 * 2.0**-105.1
    x, y = np.geomspace(2, 2**28, 3000), np.geomspace(2, 2**12, 3000)
    inner = z + active * q * CUT + (2 * active + 2) * q * 2.0**-109 + 0.51 * (uses or blocks) * x * EPS**2 + (1 - 1 / x) * (log(eta) - level * log(2))
    core = sampler + (1 - 2.0**-14) * inner.min()
    return (y * c0 + edge + (1 - 1 / y) * core).min() / log(2) + level
