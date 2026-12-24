#!/usr/bin/env python3
"""Constants and budget of the tied renewal (proofs/rime-earned-renewal.md).
Run: python3 renewal_tied_costs.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

The bounds are those of group_keys_veto.py, read at the widths (0.7, 0.45). Controls return the printed 3,960 and 14,706. No lattice instance is priced here.
"""
import sys
from math import erfc, log, log2, pi

from scipy.optimize import brentq, minimize_scalar
from scipy.stats import binom

from _group_keys import *
from _group_keys_rows import format_pass
from _renewal_rows import load, pi as share, wide_key
from group_keys_key import divergence

Q, K, MSIS, ok = 8380417, 256, 1048336, True
WIDE, NARROW = ((1792, 1.0), (2048, 0.663)), ((1792, 0.7), (2048, 0.45))
FIRST = {13: (1050, 5800, 24000, 19000), 17: (900, 5700, 24000, 19000)}  # slot 0: screen, bar, largest entry, norm
LATER = (2500, 23500)  # a pass: screen, bar


def check(what, holds):
    global ok
    ok = ok and bool(holds)
    print("ok  " if holds else "FAIL", what, flush=True)


def norm_bound(shape, bits=128):
    top = max(r * r for _, r in shape)

    def at(eps):
        need = bits * log(2) + K * log(1 + 2 / eps)
        f = lambda a: (need - sum(n * log(1 - a * r * r) for n, r in shape) / 2) / a
        return minimize_scalar(f, bounds=(1e-6 / top, 0.999 / top), method="bounded").fun / (1 - 2 * eps)

    return min(at(e) for e in np.arange(0.02, 0.3, 0.01))


bar = lambda variance, bits=20: variance * brentq(lambda x: K * (x - 1 - log(x)) / 2 - bits * log(2), 1.001, 5)


def passes(square, noise, top, b):
    """log2 of the chance that a key with an entry over top, and one of norm b or more, passes beside honest screens of this total variance."""
    many = next(c for c in range(1, K) if c * (top / 2) ** 2 > K * square)

    def f(w):
        s = w + noise
        p = sqrt(w / (s + b * b / 2)) + sqrt(2 * pi * w) / Q + sqrt(w / s) * erfc(pi * sqrt(2 * s) * (1 / (2 * top) - 1 / Q))
        return K * (square / (2 * w) + log(p)) / log(2)
    return log2(binom.cdf(many - 1, K, 0.5)), minimize_scalar(f, bounds=(0.05 * square, 50 * square), method="bounded").fun


eig = norm_bound(NARROW)
check("control: the bound on the eigenvalue at the wider widths is %.0f (printed 3,960); at (0.7, 0.45) it is %.0f" % (norm_bound(WIDE), eig), abs(norm_bound(WIDE) - 3959) < 1 and eig < 1920)
seen = max(np.linalg.norm((np.random.default_rng(s).integers(0, 2, (K, 3840)) - np.random.default_rng(50 + s).integers(0, 2, (K, 3840))) * np.repeat([0.7, 0.45], [1792, 2048]), 2) ** 2 for s in range(10))
check("the largest of ten samples is %.0f" % seen, 500 < seen < eig)
at = brentq(lambda b: passes(5700 ** 2, 17 * 900 ** 2, 21800, b)[1] + 40, 1, 1e6)
check("control: at the bar 5,700 a passing key keeps the norm %.0f (printed 14,706)" % at, abs(at - 14706) < 2)

print("1. Slot 0. T of N, h, w | norm of an honest key | root of the mean square that it asks | log2 of a pass with a long entry; with a long key; summed over the sets of T | the look")
rows = load()
for t, n, h, w in sorted({(r.t, r.n, r.h, r.w) for r in rows.values() if r.n in (19, 25)}):
    k, (screen, root, top, b) = wide_key(t, n, h, w), FIRST[t]
    var = [n * (float(k.alpha[1]) * r * r / k.m ** 2 + W + 1 / 4) for _, r in NARROW]
    honest = sum(c * v for (c, _), v in zip(NARROW, var))
    tail = min(-a * 1.5 * honest - sum(c * log(1 - 2 * a * v) for (c, _), v in zip(NARROW, var)) / 2 for a in np.linspace(0.01, 0.45, 45) / max(var))
    x, y = passes(root ** 2, t * screen ** 2, top, b)
    both = log2(comb(n, t) * (2 ** x + 2 ** y) + comb(n, t + 1) * 2.0 ** -K)
    check("%d of %d, %d, %g | %.0f | %.0f | %.1f; %.1f; %.1f | %.6f" % (t, n, h, w / 100, sqrt(honest), sqrt(bar(n * screen ** 2 + 0.75 * honest)), x, y, both, 1920 / (k.m * screen ** 2 - 4)),
          tail < -100 * log(2) and bar(n * screen ** 2 + 0.75 * honest) <= root ** 2 and both < -43 and 1920 / (k.m * screen ** 2 - 4) < 2.7e-4)
check("control: at the printed entry 21,800 and norm 15,000 the sum over the sets of 17 is 2^%.1f" % (log2(comb(25, 17) * sum(2 ** x for x in passes(5700 ** 2, 17 * 900 ** 2, 21800, 15000)))),
      log2(comb(25, 17) * sum(2 ** x for x in passes(5700 ** 2, 17 * 900 ** 2, 21800, 15000))) > -25)

print("2. A pass. T of N | root of the mean square that a key of norm 19,000 asks | 32 times the bars of a pass and of slot 0 | log2 of the error | the look; with no place read")
screen, root = LATER
for t, n in ((13, 19), (17, 25)):
    m, need = n - t + 1, bar(n * screen ** 2 + 19000 ** 2 / 2)
    check("%d of %d | %.0f | %d | %.1f | %.7f; %.7f" % (t, n, sqrt(need), 32 * (root + FIRST[t][1]), log2(comb(n + 1, t + 1)) - K, 1920 / (m * screen ** 2 - 4), 1920 / (n * screen ** 2 - 4)),
          need <= root ** 2 and 32 * (root + FIRST[t][1]) < MSIS and 1920 / (m * screen ** 2 - 4) < 4.4e-5)
check("control: the bar of slot 0 refuses a key of norm 19,000, and 38,000 asks more than the bar of a pass", 19000 ** 2 / 2 > 1.5 * 5800 ** 2 and 25 * screen ** 2 + 38000 ** 2 / 2 > 1.5 * root ** 2)
price = max(n * (K * 2.0 ** divergence(x * x) + 2.0 ** -118.1) for n, x in ((25, 900), (19, 1050), (25, 2500)))
check("the screens of one pass add 2^%.1f to the price of exact draws" % log2(price), price < 2.0 ** -78)

print("3. Passes that fit beside w generations at T - 1 reads, after the look of slot 0, on the sum of pi / w: T of N, h | pi(T - 1); passes; and the generations at eight reads on fives with four passes each, for w = 1, 1.25, 1.5, 2, 3, 4")
for t, n, h in ((13, 19, 3), (17, 25, 4), (17, 25, 5)):
    m, part = n - t + 1, lambda w, r: float(max(share(wide_key(t, n, h, 100 * w), r, a) for a in (0.7, 0.45)))
    top = ceil(1e5 * part(1, t - 1)) / 1e5
    fit = int((1 - top - 1920 / (m * FIRST[t][0] ** 2 - 4)) / (1920 / (m * screen ** 2 - 4)))
    check("%d of %d, %d | %.5f; %d" % (t, n, h, top, fit), fit >= 8)
eight = float(max(share(wide_key(17, 25, 5, 100), 8, a) for a in (0.7, 0.45)))
kept = [int((1 - 2.7e-4) / (eight / w + 4 * 3.5e-5)) for w in (1, 1.25, 1.5, 2, 3, 4)]
check(", ".join(map(str, kept)), kept == [7, 9, 10, 14, 21, 28])

fall = lambda r, b: 100 * (format_pass(r.fmt, r.dev1, r.dev2, r.dev0) - format_pass(r.fmt, r.dev1, sqrt(r.dev2 ** 2 + 60 * b * b / 1792), r.dev0))
falls = {no: fall(r, 19000) for no, r in rows.items() if r.n in (19, 25)}
check("4. Points by which the model's pass of the format falls for a key of norm 19,000: %.1f to %.1f; on rows 407, 410 and 412: %s" % (min(falls.values()), max(falls.values()), ", ".join("%.1f" % falls[x] for x in (407, 410, 412))), max(falls.values()) < 2.45)
print("all checks and controls hold" if ok else "FAILED")
sys.exit(0 if ok else 1)
