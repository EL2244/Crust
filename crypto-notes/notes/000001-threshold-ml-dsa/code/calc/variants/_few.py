"""One cost model for signers with few parties and an honest majority: sessions, rounds, and rows fitted as Rime's are.

A session opens K attempts. Each passes its test with chance p, and a passing attempt that is called signs with chance c.
The coordinator calls at most 'want' passing attempts. Spare commitments wait, so a failed session adds no round for them.
"""
import importlib
import sys
from math import comb, exp, log, sqrt
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).absolute().parents[1] / "rime"))
rime = importlib.import_module  # Rime's shared modules lie in a folder of their own
_fit, _keycheck, _renyi = rime("_fit"), rime("_keycheck"), rime("_renyi")
SETS, z_rate = rime("_mldsa").SETS, rime("_steer").z_rate

PS, CELLS, RESPONSE, ROUNDING = SETS[65], 1.92, 3.68, _fit.ROUNDING


def session(K, p, c, per, call, fixed, test=2, release=1, want=4):
    """(mean rounds after the message, mean kB) for one signature. per, call and fixed are kB for each attempt, called
    attempt and session. A session takes 'test' rounds up to the verdicts and 'release' more if an attempt is called."""
    joint = [comb(K, j) * p**j * (1 - p)**(K - j) for j in range(K + 1)]
    fail = sum(x * (1 - c)**min(j, want) for j, x in enumerate(joint))
    called = sum(x * min(j, want) for j, x in enumerate(joint))
    return (test + release * (1 - joint[0])) / (1 - fail), (fixed + per * K + call * called) / (1 - fail)


def points(p, c, per, call, fixed, test=2, release=1, most=None):
    """All schedules (rounds, kB, K, want) up to a session of four times the mean number of attempts."""
    most = most or int(4 / (p * c)) + 4
    step = max(1, most // 60)
    return [(*session(K, p, c, per, call, fixed, test, release, w), K, w) for K in range(1, most + 1, step) for w in range(1, min(K, 4) + 1)]


def long_points(p, c, per, call, fixed):
    """The schedules of points() at any pass rate. Only the chances of fewer than 'want' passes are summed, so no binomial overflows."""
    most, out = int(4 / (p * c)) + 4, []
    for K in range(1, most + 1, max(1, most // 60)):
        for want in range(1, min(K, 4) + 1):
            few = [comb(K, j) * p**j * (1 - p)**(K - j) for j in range(want)]
            more = 1 - sum(few)
            signs = 1 - more * (1 - c)**want - sum(x * (1 - c)**j for j, x in enumerate(few))
            called = want * more + sum(j * x for j, x in enumerate(few))
            out.append(((3 - few[0]) / signs, (fixed + per * K + call * called) / signs, K, want))
    return out


def at_rounds(pts, rounds):
    """The fewest kB at this mean number of rounds, over schedules and mixes of two schedules. None if none is that fast."""
    best = min((b for r, b, *_ in pts if r <= rounds), default=None)
    for r0, b0, *_ in pts:
        for r1, b1, *_ in pts:
            if r0 <= rounds < r1 and b1 < b0:
                best = min(best, b0 + (b1 - b0) * (rounds - r0) / (r1 - r0))
    return best


def key_check(w, dist, keys, seed=7, rate=0.987, tilts=(28, 32, 36, 40)):
    """nom and, for each tilt, the bound that whole keys pass at this rate. w has one line for each share, in integers."""
    v1, v2 = _keycheck.variances(PS, dist)
    base = PS.tau * int((w**2).sum(axis=1).max()) * (PS.n1 * v1 + 32 * PS.n2 * v2)
    for scale in (1.15, 1.2, 1.3, 1.4, 1.5):
        rng, out = np.random.default_rng(seed), {nu: [] for nu in tilts}
        for _ in range(keys):
            xi = _keycheck.spectra(PS, _keycheck.draw(PS, dist, w.shape[1], rng), w) / (base * scale)
            for nu in tilts:
                out[nu].append(_keycheck.statistic(PS, xi, nu).max())
        found = [(nu, float(np.quantile(x, rate, method="higher"))) for nu, x in out.items()]
        found = [x for x in found if np.isfinite(x[1])]
        if len(found) >= 2:
            return base * scale, found
    raise ValueError("no key check fits")


def mean_cost(b0, o, nu, level, v, summed=1, extra=0.0, a=4096, cells=512):
    """Rime's bound on the mean cost of a release over challenges (Lemma 9), for a test on the sum of 'summed' scores that
    each pass the key check, with added noise of variance 'extra'. One score of the sum lives on a coset."""
    e0, cap = _keycheck.E0_CAP[65]
    m0, r = o / nu, sqrt(2 * 2048 / e0)
    x = (m0 + r * (cap - m0) + (1 - r) * 0.01 / nu) * np.arange(cells + 1) / cells
    with np.errstate(all="ignore"):
        ln_g = _renyi.tails(np.sqrt(summed * b0 * b0 * x[1:] + extra), level, a, 1183**2 / v / summed)[1] - level
    return 8 * exp(o + 0.01 + np.nanmax(ln_g - nu * x[:-1]))


def widths(nonces, roundings, cell=ROUNDING, lo=19000, hi=26001, step=250):
    """(hidden width, variance V of one nonce, rate c of combining) for this many nonces and roundings in the sum."""
    curve = _fit.hint_curve(65)[0]
    for hidden in range(lo, hi, step):
        v = (hidden**2 - roundings * cell) / nonces
        yield hidden, v, curve(hidden) * z_rate(PS, sqrt(32 * v * nonces)) - _fit.MARGIN


def least_level(over):
    """The least level at which over(level) is false."""
    lo, hi = 0.05, 6.0
    for _ in range(30):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if over(mid) else (lo, mid)
    return hi


def fit_local(w, d, tests, dist, K, keys, log_qs=64):
    """Rows (hidden, V, ln M, c) for 'tests' local tests on the shares w / d, at Rime's budget 1,640 for the release terms."""
    nom, found = key_check(w, dist, keys)
    for hidden, v, c in widths(tests, tests):
        b0 = sqrt(2 * nom / (64 * d * d * v))
        cost = lambda m, nu, o: 2.0**log_qs * K * max(h * exp(m * (1 - h)) for h in range(1, tests + 1)) * mean_cost(b0, o, nu, m, v)
        yield hidden, v, min(least_level(lambda m: cost(m, nu, o) > 1640) for nu, o in found), c
