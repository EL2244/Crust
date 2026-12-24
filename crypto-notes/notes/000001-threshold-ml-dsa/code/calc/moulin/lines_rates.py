#!/usr/bin/env python3
"""The chance that one honest attempt of majority Moulin signs on a block of lines (code/moulin/lines, ideas/test-hidden/moulin-packed.md).

Run: python3 lines_rates.py        (three minutes on four cores)
The estimate is that of rates.py in the form of majority Moulin: 2f + 1 parties round, each with its share of the dither, and the
sum w is rounded once. It multiplies the exact rate of the test, the normal tail of z and the chance that at most 55 hints are
needed, in the mean over real keys, matrices, hashes and picks. Nonces and dithers are ideal: w is uniform and y' + c s_2 is normal.
Variances, windows and dithers are those of code/moulin/lines/src/profile.rs and suite.rs. All rows read the same picks, so their errors move together,
and an error of the estimate is that of sampling in this model alone.
The estimate must meet the counts of code/moulin/lines/runs/clear.txt, which signs on whole blocks with the crate's sampler and
has stock verifiers take each signature, in all and apart for the test and for the hints. With the other profile's window, or with no offset, it must miss them.
"""
import re
from math import isqrt, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _moulin
from _mldsa import *
from _pick import *
from _moulin import *
from rates import hint_counts, new_key

KEYS, PER_KEY = 128, 200
SIZES = (1, 3, 8, 33, 63)      # f; the crate's runs stop at 33
SCALES = SETS["small"]["g"]
PROFILES = {35: (435109509120, (1288059903825, 10805795590743), ((20, 506 << 45), (19, 505 << 43))),
            18: (477308375200, (1348691429588, 10692616742653), ((20, 715 << 44), (19, 925 << 41)))}
RUNS = Path(__file__).resolve().parents[2] / "moulin/lines/runs/clear.txt"


def rate_of_test(variance, window):
    """test_rate of _moulin.py at another variance and window."""
    _moulin.UNIT, _moulin.SETS["lines"] = 6 * variance, dict(window=window)
    return _moulin.test_rate("lines")


def share(whole, f):
    """The variance over P^2 of one party's dither (specs/moulin-majority.md, section 7.2)."""
    squares = lambda draws: sum(a * a for a in CHAIN[:draws])
    due = -(-(squares(whole[0]) + whole[1] ** 2) // (f + 1))
    draws = max(n for n in range(21) if squares(n) <= due)
    rest = due - squares(draws)
    shift = (rest.bit_length() + 1) // 2 - 10
    last = -(-(isqrt(rest - 1) + 1) >> shift) << shift
    return float(chain_variance(draws, last) / P**2)


def deviations(directions, f):
    """Of y and of y', with 2f + 1 dithers and 2f + 2 roundings."""
    variance, _, dithers = PROFILES[directions]
    return [sqrt(variance / (2 * g) ** 2 + (2 * f + 1) * share(d, f) + (2 * f + 2) / 12) for g, d in zip(SCALES, dithers)]


CELLS = [(directions, f) for directions in PROFILES for f in SIZES]
WIDTHS = [deviations(*cell) for cell in CELLS]


def one_key(job):
    """For each cell, the mean chance that an attempt has a pick and its hints fit."""
    seed, steered = job
    rng = np.random.default_rng(seed)
    key, _ = new_key(rng, SETS["small"])
    a = expand_a(rng.bytes(32))
    offsets, t0 = Offsets(a), power2round((Matrix(a).times(key[:1280]) + key[1280:]) % Q)[1]
    turns = np.concatenate([rotations(t0[i:i + 256]) for i in range(0, 1536, 256)])
    fits = np.zeros(len(CELLS))
    for w in rng.integers(0, Q, (PER_KEY, 1536)):
        mu = rng.bytes(64)
        chosen = pick(mu, rd(w), offsets) if steered else (None, *challenge(mu, rd(w)))
        if chosen is not None:
            k, w1, _, c, _ = chosen
            gap = centre(w + turns @ c + (offsets.product(k) if steered else 0) - w1 * 2 * GAMMA2, Q)
            fits += [hint_counts(gap, width)[:OMEGA_HINTS + 1].sum() for _, width in WIDTHS]
    return fits / PER_KEY


def chances(fits, swapped=False):
    """The chance and its deviation over keys, by cell."""
    out = {}
    for (directions, f), width, column in zip(CELLS, WIDTHS, fits.T):
        window = PROFILES[53 - directions if swapped else directions][1]
        fixed = (1 - VOID) * rate_of_test(PROFILES[directions][0], window) * response_fits(width[0])
        out[directions, f] = fixed * column.mean(), fixed * column.std(ddof=1) / sqrt(len(column))
    return out


def counted():
    """Attempts, those that passed the test, and signatures of the crate's runs, by directions, f and kind of nonce."""
    rows = re.findall(r"(\d+) directions, f = (\d+), (\w+) nonces: (\d+) attempts, no challenge (\d+), rejected (\d+), unfit (\d+)", RUNS.read_text())
    return {(int(d), int(f), kind): (int(n), int(n) - int(a) - int(b), int(n) - int(a) - int(b) - int(c)) for d, f, kind, n, a, b, c in rows}


def pooled(model, counts, directions):
    """Trials, the share that passed with its binomial error, and the distance from the estimate in such errors."""
    cells = [(f, *pair) for (d, f), pair in counts.items() if d == directions]
    n, k = sum(c[1] for c in cells), sum(c[2] for c in cells)
    due = sum(model[directions, f][0] * m for f, m, _ in cells) / n
    error = sqrt(due * (1 - due) / n)
    return n, k / n, error, (k / n - due) / error


def check(words, ok):
    print("ok  " if ok else "FAIL", words)


if __name__ == "__main__":
    with Pool() as pool:
        fits, plain = (np.array(pool.map(one_key, [(seed, steered) for seed in range(keys)])) for keys, steered in ((KEYS, True), (4, False)))
    model, clear = chances(fits), counted()
    kinds = {kind: {(d, f): (n, k) for (d, f, which), (n, _, k) in clear.items() if which == kind} for kind in ("exact", "ideal")}
    exact = {(d, f): v for (d, f, which), v in clear.items() if which == "exact"}
    steps = {"pass the test": ({c: [(1 - VOID) * rate_of_test(*PROFILES[c[0]][:2])] for c in CELLS}, {c: (n, m) for c, (n, m, _) in exact.items()}),
             "of these fit": ({c: [x] for c, x in zip(CELLS, fits.mean(0))}, {c: (m, k) for c, (_, m, k) in exact.items()})}
    print(f"estimate on {KEYS} keys of {PER_KEY} attempts; counts in the clear on whole blocks and on ideal nonces")
    for directions, (variance, window, _) in PROFILES.items():
        print(f"{directions} directions: the test passes {rate_of_test(variance, window):.4f}, void {VOID:.4f}")
        for f in SIZES:
            (p, error), width, column = model[directions, f], deviations(directions, f), fits[:, CELLS.index((directions, f))]
            runs = [(kind, *counts[directions, f]) for kind, counts in kinds.items() if (directions, f) in counts]
            shown = "".join("; %s %.4f +- %.4f of %d" % (kind, k / n, sqrt(p * (1 - p) / n), n) for kind, n, k in runs)
            print(f"  {2 * f + 1:3} rounding parties: widths {width[0]:.0f}, {width[1]:.0f}; hints fit {column.mean():.4f}; p = {p:.4f} +- {error:.4f}{shown}")
        for kind, counts in kinds.items():
            print("  pooled, %s nonces: %d attempts, %.4f +- %.4f, %+.1f errors from the estimate" % (kind, *pooled(model, counts, directions)))
        for name, (part, counts) in steps.items():
            print("  exact nonces, %s: %d attempts, %.4f +- %.4f, %+.1f errors from the estimate" % (name, *pooled(part, counts, directions)))
        low, high = (g(model[directions, f][0] for f in SIZES) for g in (min, max))
        print(f"  over these sizes the chance runs from {high:.4f} down to {low:.4f}")
    near = lambda m, counts, d: abs(pooled(m, counts, d)[3]) < 3
    single = [pooled(model, {cell: v}, cell[0])[3] for counts in kinds.values() for cell, v in counts.items()]
    check("the small set's rate and dither return from the same functions",
          abs(rate_of_test(VAR, SMALL) - 0.591) < 5e-4 and all(1 < (f + 1) * share(d, f) / e**2 < 1.004 for f in SIZES for d, e in zip(SETS["small"]["dither"], dither_width("small"))))
    check(f"each of the {len(single)} counts in the clear lies within four errors, and the farthest at {max(map(abs, single)):.1f}", max(map(abs, single)) < 4)
    check("the pooled counts lie within three errors", all(near(model, counts, d) for counts in kinds.values() for d in PROFILES))
    check("so do the counts for the test and for the hints apart", all(near(*step, d) for step in steps.values() for d in PROFILES))
    check("control: with the other profile's window the estimate misses the counts on whole blocks", not any(near(chances(fits, True), kinds["exact"], d) for d in PROFILES))
    check("control: with no offset it misses them", not any(near(chances(plain), kinds["exact"], d) for d in PROFILES))
