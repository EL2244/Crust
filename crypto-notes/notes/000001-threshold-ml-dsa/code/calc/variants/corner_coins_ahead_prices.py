#!/usr/bin/env python3
"""Terms of the joint test on samples with all coins of a pool checked ahead of the message (proofs/glaze-samples-checked.md, Lemmas CA1 and CA2).
Run: python3 corner_coins_ahead_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)

The chance that a false value passes is sampled on a small field, in a model that draws the error and the point and does not run the check. Control: with no move of the points it passes less often.
"""
import random

import mpmath as mp

import _glaze_sized as sized
import lasting_pool_rows as rows
from _corner_coins_ahead import *

by, PRIME = {r.no: r for r in sized.ROWS + PRICED}, late.P


def small_field(p=31, k=3, runs=40000):
    """On a prime field: the share of draws in which a false value passes, if the points of h are moved by a polynomial that mends the sum and has the most roots; and with no such move."""
    rng, passed = random.Random(4), [0, 0]
    roots = list(range(2 * k, 4 * k - 1))
    at = lambda x: math.prod(x - y for y in roots) % p
    for _ in range(runs):
        psi, r = rng.randrange(p), rng.randrange(2 * k, p)
        move = psi * pow(sum(at(s) for s in range(1, k + 1)), -1, p) % p
        passed[0] += move * at(r) % p == 0
        passed[1] += psi == 0
    return passed[0] / runs, passed[1] / runs, 1 / p + (2 * k - 1) / (p - 2 * k)


def irreducible(n, c, p=PRIME):
    return (p - 1) % n == 0 and pow(c, (p - 1) // n, p) != 1


if __name__ == "__main__":
    err, seen = log2(31 / (PRIME ** 5 - PRIME)), small_field()
    most = max(x["products"] for n in by for w in (4, 8, 12, 16) for b in range(1, 1200) if (x := pool(by[n], by[n].k, b, w)))
    chain = lambda c: 1.01 * ((c[0] + 1) * 2 ** -104.04 + c[0] * 2 ** -104.62) + float(rows.sm(mp.mpf("2.5")))
    iota = max(2.0 ** float(v[1]) + (8.52 - 1) * x["slots"] * chain(x["pm"]) for x in levers.CLASSES for v in fitter.rows.figures("", x) if "iota" in v[0])
    slips = max(8.52 * x["slots"] * float(fitter.slip(x, s)) for x in levers.CLASSES for s in range(5, 33))
    good = irreducible(5, 2) and err < -214.5 and seen[1] < seen[0] <= seen[2] + 0.01 and seen[0] > seen[2] - 0.03 and iota < 2.0 ** -78 and most <= 8.5 * 256
    ok = good
    print("X^5 - 2 is irreducible: %s; log2 error for a hash call at width 16: %.2f; with two tosses, for a run at degree 3 and 4: %.1f, %.1f; on 31 elements a false value passes with %.3f under the best move (bound %.3f) and %.3f with none;"
          " products in a run at most %d; log2 iota %.2f; a false carry in a full session at most %.4f: %s" % (
              irreducible(5, 2), err, log2(32) - 3 * log2(PRIME), log2(32) - 4 * log2(PRIME), seen[0], seen[2], seen[1], most, log2(iota), slips, "hold" if good else "MISSED"))
    print("all controls hold" if ok else "A CONTROL FAILS")
    sys.exit(0 if ok else 1)
