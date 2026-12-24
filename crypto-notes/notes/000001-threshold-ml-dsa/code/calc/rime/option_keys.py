"""Counts how often the key check fails on the rows for renewal and for one matrix (proofs/rime-variants.md, section 10).

Command: python3 option_keys.py            (reads _option_keys.txt and repeats a slice of it, about two minutes)
         python3 option_keys.py --all      (writes _option_keys.txt, about five core-hours)
A fresh sharing draws all pieces and all noises of estimates at the variances of the row, as the dealer of variant_rates.py does, and
(V9) runs on each residual in floating point. Each failure runs again in the integers of the specification. A sharing fails if some
party fails, and it fails at the holders of one piece if one of the last N - T + 1 parties does, which is the event of p_f,
apart from failed draws. Parties are alike and nearly all failures are at one party, so (N - T + 1)/N times the rate at
some party estimates the same rate. Upper bounds are rounded up. The control is the row of suite 7, whose check is tighter.
"""
import sys
from itertools import combinations
from math import ceil, log2
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.stats import beta

from _keycheck import exact_statistic
from _options import PS, ROWS
from _variant_rows import FIELDS
from variant_rates import Dealer

DATA, PART = Path(__file__).resolve().parent / "_option_keys.txt", 2000
PARTS = [2, 0, 48, 48, 24, 100, 100, 100]  # parts of 2,000 sharings for each row of _options.py


def exact(r, x):
    found = exact_statistic(PS, x, r["nom"], r["tilt"]) if -2 ** r["nb"] <= x.min() and x.max() < 2 ** r["nb"] else None
    return found is not None and found + r["off"] <= 0


def count(job):
    at, part = job
    v = [int(x) for x in ROWS[at][3].split()]
    r = dict(zip(FIELDS, v), more=v[12:])
    dealer, rng, out = Dealer(PS, r), np.random.default_rng([at, part]), np.zeros(3, int)
    holder = np.array([i >= r["T"] - 1 for s in combinations(range(r["N"]), r["T"]) for i in s])
    for _ in range(PART):
        rest = dealer.deal(rng)[2]
        ok = dealer.passes(rest)
        if not ok.all():
            out += (1, not ok[holder].all(), not all(exact(r, x) for x in rest[~ok]))
    return "%d %d %d %d %d" % (at, part, *out)


jobs = [(at, part) for at, parts in enumerate(PARTS) for part in range(parts)]
if __name__ == "__main__":
    if sys.argv[1:2] == ["--all"]:
        with Pool(int(sys.argv[2]) if sys.argv[2:] else None) as pool, open(DATA, "w") as out:
            print("# python3 option_keys.py --all", file=out)
            for line in pool.imap(count, jobs):
                print(line, file=out, flush=True)
    lines = DATA.read_text().splitlines()[1:]
    found, upper, rate = np.array([x.split() for x in lines], int), lambda k, n, share=1: ceil(10 * log2(share * beta.ppf(0.95, k + 1, n - k))) / 10, {}
    print("row, T of N, generations, runs | sharings | failed at some party, in integers too, rate, log2 of its upper 95% bound | at the holders of one piece, the same | the bound by symmetry")
    for at in np.flatnonzero(PARTS):
        n, (some, held, again) = PART * (found[:, 0] == at).sum(), found[found[:, 0] == at, 2:].sum(axis=0)
        name, generations, runs, line = ROWS[at]
        rate[at] = some / n
        print(f"{'' if at else 'control, '}{name}, {line[0]} of {line[2]}, {generations}, {runs} | {n} | {some}, {again}, {some / n:.5f} +- {some**0.5 / n:.5f}, {upper(some, n):.1f} | "
              f"{held}, {held / n:.5f} +- {held**0.5 / n:.5f}, {upper(held, n):.1f} | {upper(some, n, 1 - (int(line[0]) - 1) / int(line[2])):.1f}")
    with Pool(4) as pool:
        same = [x in lines for x in pool.map(count, [(0, 0), (2, 7), (3, 6), (7, 89)], 1)]
    print(f"again, four parts with failures: {sum(same)} as stored")
    ok = [tuple(x[:2]) for x in found] == jobs and all(same) and rate[0] > 10 * max(x for at, x in rate.items() if at)
    print("pass" if ok else "FAIL")
    sys.exit(not ok)
