"""Shared model: pass rates of summed, rounded commitments, lives of ledgers, and curves of hard widths."""
import importlib.util
import sys
from functools import cache
from math import exp, lgamma, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.stats import norm as normal

from _room import Q

CALC = Path(__file__).resolve().parent.parent


def load(family, name):
    spec = importlib.util.spec_from_file_location(name, CALC / family / (name + ".py"))
    module = sys.modules[name] = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


rows, coresvp = load("short-keys", "_rows"), load("margins", "_coresvp")
ring, theta = load("short-keys", "_ring"), load("short-keys", "_theta")
TAU, UNIT, SIZE = 49, 256, 2 ** 14
OMEGA = 2 * np.pi * np.fft.rfftfreq(SIZE, UNIT)
PLACES = (np.arange(SIZE) - SIZE // 2) * UNIT


def low_parts(f, bits):
    """The low parts, on the format's cells, of the values that a sum of commitments of so many bits can take."""
    w = (2 * Q * np.arange(2 ** bits, dtype=np.int64) + 2 ** bits) // 2 ** (bits + 1)
    return np.zeros(1) if f.whole else ring.low_bits(w, f.alpha // 2)


@cache
def low_wave(f, bits):
    r = low_parts(f, bits)
    return np.cos(np.outer(OMEGA, r)).mean(axis=1) if len(r) <= 256 else np.sinc(OMEGA * f.alpha / (2 * np.pi))


def above(f, dev, signers, bits):
    """x -> the chance that one coefficient of the distance to the hashed centre passes x. The distance is a normal value
    of deviation dev, the rounding errors of the signers' commitments and the low part of their sum."""
    wave = np.exp(-(OMEGA * dev) ** 2 / 2) * np.sinc(OMEGA * (Q / 2 ** bits) / (2 * np.pi)) ** signers * low_wave(f, bits)
    mass = np.clip(np.fft.fftshift(np.fft.irfft(wave, SIZE)), 0, None)
    tail = np.cumsum(mass[::-1])[::-1] - mass / 2
    return lambda x: np.interp(x, PLACES, tail)


def reach(f, dev, signers, bits):
    return (1 - 2 * float(above(f, dev, signers, bits)(f.bu))) ** f.n2


def life(budget, reserve=0):
    """Sessions until the largest of 128 sums of |c(zeta)|^2 meets the budget: a fit to short-keys/lives.py."""
    n = rows.last(lambda n: TAU * (n + 2.5 * sqrt(n) + 4.3) <= budget - reserve, 0, 10 ** 9)
    return n + (reserve > 0)


# The curve of widths that are as hard as a stock key by the primal estimate, and the lattice estimator's gates at its points
# (proofs/lower-bounds/leak.md). A point under 203.8 is lifted by 2^(1/20) per bit (ten bits per doubling of the leak).
CURVE = [(1, 11.35, 201.5), (1.41, 6.37, 202.1), (2, 3.74, 203.8), (2.58, 2.61, 203.8), (4, 1.65, 203.8), (8, 0.84, 199.0)]
_X = np.log([p[0] for p in CURVE])


def on_curve(r2, lifted=True):
    """The pair of widths (first, second) at the point r2 of the curve."""
    r1, gates = exp(np.interp(log(r2), _X, np.log([p[1] for p in CURVE]))), np.interp(log(r2), _X, [p[2] for p in CURVE])
    lift = 2 ** ((203.8 - gates) / 20) if lifted else 1
    return r1 * lift, r2 * lift


def block(a1, a2):
    return coresvp.primal(1280, log2(Q), [(a1, 1280), (a2, 1536)])[0]


@cache
def as_hard(a1, a2):
    """a -> the least first width that, beside the second width a, needs the block size of (a1, a2) by the primal estimate."""
    want, xs, ys = block(a1, a2), [], []
    for x in np.geomspace(a2, 24, 7):
        lo, hi = 3.0, 1.01 * a1
        for _ in range(9):
            mid = sqrt(lo * hi)
            lo, hi = (lo, mid) if block(mid, x) >= want else (mid, hi)
        xs.append(log(x))
        ys.append(log(hi))
    return lambda a: exp(np.interp(log(a), xs, ys))


@cache
def for_factor(factor):
    """a -> the least first width at which a stock secret splits off at this factor, beside the second width a."""
    def first(a):
        left = log(factor) - rows.log_k(99, a)
        return None if left <= 0 else rows.last(lambda x: rows.log_k(x / 1000, 99) > left, 3000, 40000) / 1000 + 0.001
    return cache(first)


# ---- Nilas: the rules of short-keys/_rows.py, with the format's pass rate in place of the fixed gap ----
KEY_BYTES, LOW13, SPOIL = 7837, TAU * 2 ** 26 / 12, 0.044
WHOLE_GAP, CHEATED_GAP = sqrt(11800 ** 2 + LOW13), 21650  # what 55 hints bear with 16 offsets, honest and under current best play
Z_SUP, E_SUP = rows.z_sup(1e8, rows.P65) / 1e4, sqrt(2 * (log(512 * 6) + rows.EACH))
S1 = rows.width([1, 7])


@cache
def energy(polys, count):
    """The bound on the norm of polys polynomials of unit variance, with a union over count of them."""
    return rows.least(lambda z: log(count) + rows.log_energy(z * z, 1e6, 0, polys, TAU), 10 ** 7) / 1e3


@cache
def ranks(part):
    """Bounds, in deviations, on the r-th largest size in a polynomial for r = 1 to 64. Rank 1 is the test of built. A rank
    r > 1 fails with chance at most C(256, r) tail^r = 2^-78, by the normal tail for z and by exp(-x^2/2) for z'."""
    level = [(-78 * log(2) - (lgamma(257) - lgamma(r + 1) - lgamma(257 - r))) / r for r in range(2, 65)]
    if part == 1:
        return np.array([Z_SUP] + [float(normal.isf(exp(x) / 2)) for x in level])
    return np.array([E_SUP] + [sqrt(2 * (log(2) - x)) for x in level])


@cache
def plays(cheaters, part, free, ordered):
    """For each height, the distribution of the sum of the cheaters' values at one place, on a grid of an eighth of a deviation.
    Each cheater fills a polynomial from the top, up to the height and the bounds on ranks, until its energy is spent."""
    top = ranks(part)
    cap = np.concatenate([top, np.full(192, top[-1])]) if ordered else np.full(256, top[0])
    out, size = [], 2 ** int(log2(200 * cheaters) + 1)
    for h in np.geomspace(1.0, top[0], 14):
        x = np.minimum(cap, h)
        x = x[np.cumsum(x * x) <= free]
        one = np.bincount(np.ceil(8 * x - 1e-9).astype(int), minlength=size) / 512
        one[0] = 1 - len(x) / 256
        one[size - 1:size // 2:-1] = one[1:size // 2]
        law = np.fft.fftshift(np.fft.irfft(np.fft.rfft(one) ** cheaters, size))
        keep = law > 1e-14
        out.append((h, len(x), ((np.arange(size) - size // 2) / 8)[keep], law[keep]))
    return out


def worst(tail, edge, cheaters, part, unit, free, ordered):
    return max((2 * float((law * tail(edge - unit * x)).sum()), h, n) for h, n, x, law in plays(cheaters, part, round(free), ordered))


def spoil_first(f, t, y1, s1, test):
    """A union bound on the share of sessions in which T - 1 signers push z out from inside the test."""
    unit, spread = sqrt(y1 ** 2 + TAU * s1 ** 2), sqrt(y1 ** 2 + t * TAU * s1 ** 2)
    p, h, n = worst(lambda x: normal.sf(x / spread), f.bz, t - 1, 1, unit, energy(1, 5) ** 2, test == "ranks")
    return 1280 * p, h, n


def spoil_second(f, t, y2, s2, bits, test):
    """The same for the second response. Rounding forces a uniform part on each coefficient, which uses up energy."""
    rounding = (Q / 2 ** bits) ** 2 / 12
    var = y2 ** 2 + rounding + TAU * s2 ** 2
    rest, best = above(f, f.gap(y2, t * TAU * s2 ** 2), t, bits), (0,)
    for polys in (1, 2, 6):
        free = (energy(6, 1) ** 2 - 1536 * rounding / var) / polys
        free = free if test == "built" else min(free, energy(1, 6) ** 2 - 256 * rounding / var)
        p, h, n = worst(rest, f.bu, t - 1, 2, sqrt(var), free, test == "ranks")
        best = max(best, (256 * polys * p + 512 * (6 - polys) * float(rest(f.bu)), h, n, polys))
    return best


def widest(ok, lo=300.0, hi=2e5):
    if not ok(lo):
        return 0.0
    for _ in range(14):
        lo, hi = (sqrt(lo * hi), hi) if ok(sqrt(lo * hi)) else (lo, sqrt(lo * hi))
    return lo


def second_passes(f, t, y2, s2, bits, makers=None, whole=WHOLE_GAP, steered=0.99):
    """Under a limit on hints we keep the design's own rule on the whole gap, which its steering passes at a measured rate."""
    key = (makers or t) * TAU * s2 ** 2
    if f.omega:
        return steered if f.gap(sqrt(t) * y2, key + t * (Q / 2 ** bits) ** 2 / 12) <= whole else 0.0
    return reach(f, f.gap(sqrt(t) * y2, key), t, bits)


@cache
def first_room(f, t, bz, test):
    fits = lambda y: Z_SUP * sqrt(y * y + TAU * S1 ** 2) < 2 ** (bz - 1) and f.short(sqrt(t * (y * y + TAU * S1 ** 2))) >= 0.995
    return widest(lambda y: fits(y) and (test is None or spoil_first(f, t, y, S1, test)[0] <= SPOIL / 2))


@cache
def second_room(f, t, bits, s2, test):
    def ok(y):
        if second_passes(f, t, y, s2, bits) < (0.99 if f.omega else 0.995):
            return False
        cheated = f.low_var + y * y + (t - 1) * energy(6, 1) ** 2 / 1536 * (y * y + (Q / 2 ** bits) ** 2 / 12 + TAU * s2 ** 2)
        return test is None or (not (f.omega and cheated > CHEATED_GAP ** 2) and spoil_second(f, t, y, s2, bits, test)[0] <= SPOIL / 2)
    return widest(ok)


@cache
def posteriors(factor, hard):
    """Pairs of posterior widths at which a stock secret splits off at this factor and, if hard is given, the instance of the
    second theorem (a little under the posterior) needs the block size of hard."""
    out = []
    for a2 in np.geomspace(5.8, 22, 60):
        a1 = for_factor(factor)(float(a2))
        if a1 and hard:
            a1 = max(a1, sqrt(as_hard(*hard)(sqrt(a2 * a2 - 4.4)) ** 2 + 4.4)) if a2 * a2 - 4.4 >= hard[1] ** 2 else None
        if a1:
            out.append((a1, float(a2)))
    return out


def budget(y, s, pairs):
    """The largest budget over the pairs of posterior widths, and the pair."""
    return max((min((y[j] ** 2 - 4) * (1 / a[j] ** 2 - 1 / s[j] ** 2) for j in (0, 1)), a) for a in pairs)


def nilas(f, t, bits, bz, hard=(25.9, 7.2), test="built", only=None):
    """The row of largest budget at these lengths. test is the coordinator's test of a response, or None if nobody is named."""
    pairs, y1 = only or posteriors(1.0035, hard) + [(26.0, 7.5)], first_room(f, t, bz, test)
    b, a, s2, y2 = max((*budget((y1, y2), (S1, s2), pairs), s2, y2) for k in ((2, 3, 4, 5) if f.omega else (7,))
                       for s2 in [rows.width([1, k])] for y2 in [second_room(f, t, bits, s2, test)])
    if b < 2402 * 2:
        return None
    y1, y2 = rows.needed(S1, a[0], b), rows.needed(s2, a[1], b)
    sent, passes = 112 + 32 * (5 * bz + 6 * bits), f.short(sqrt(t * (y1 ** 2 + TAU * S1 ** 2))) * second_passes(f, t, 0.9999 * y2, s2, bits)
    return dict(B=b, post=a, s=(S1, s2), y=(y1, y2), bits=bits, bz=bz, sent=sent, life=life(b), passes=passes, mean=sent / passes + KEY_BYTES / life(b))
