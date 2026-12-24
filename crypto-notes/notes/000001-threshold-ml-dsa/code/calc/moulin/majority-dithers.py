#!/usr/bin/env python3
"""The dithers of the rounding parties in majority Moulin (specs/moulin-majority.md, section 7.2, Dither).

Run: python3 majority-dithers.py
For each f from 1 to 63 and both parts it forms the share Chain(n_0; a) of the dither of the set small by the rule of the specification, in integers.
It prints how far 2f + 1 shares, and f + 1 of them, stand from the variance of the whole dither. Variances are nominal: 13.2^2 times the squared weights.
"""
import sys
from fractions import Fraction
from math import isqrt

from _moulin import CHAIN, SETS

squares = lambda draws, last=0: sum(a * a for a in CHAIN[:draws]) + last * last


def part(whole, f, bits=10):
    """The share of one of f + 1 honest parties, with a last weight of so many significant bits."""
    sq = -(-squares(*whole) // (f + 1))
    draws = max(n for n in range(21) if squares(n) <= sq)
    rest = sq - squares(draws)
    shift = -(-rest.bit_length() // 2) - bits
    root = isqrt(rest)
    root += root * root < rest
    return draws, -(-root >> shift) << shift


def ratios(bits):
    """For each part and f: the variance of one share over that of the whole dither."""
    return {(j + 1, f): Fraction(squares(*part(whole, f, bits)), squares(*whole)) for j, whole in enumerate(SETS["small"]["dither"]) for f in range(1, 64)}


one = ratios(10)
for j in (1, 2):
    mine = {f: x for (i, f), x in one.items() if i == j}
    top = max(mine, key=lambda f: (2 * f + 1) * mine[f])
    print(f"part {j}: 2f + 1 shares have {float(3 * mine[1]):.4f} times the variance of the whole dither at f = 1, {float(17 * mine[8]):.4f} at f = 8, and at most {float((2 * top + 1) * mine[top]):.4f}, at f = {top};"
          f" f + 1 shares have {float(min((f + 1) * x for f, x in mine.items())):.5f} to {float(max((f + 1) * x for f, x in mine.items())):.5f} times")
below = lambda r: all((2 * f + 1) * x < 2 for (j, f), x in r.items())
checks = [("all 2f + 1 dithers stay below twice the variance of the set for each f up to 63", below(one)),
          ("f + 1 shares reach the variance of the whole dither", all((f + 1) * x >= 1 for (j, f), x in one.items())),
          ("each last weight is at most the next weight of the chain", all(a <= CHAIN[n] for whole in SETS["small"]["dither"] for f in range(1, 64) for n, a in [part(whole, f)])),
          ("control: with a last weight of five significant bits some f passes twice the variance", not below(ratios(5)))]
for name, holds in checks:
    print("pass" if holds else "FAIL", name)
sys.exit(not all(holds for name, holds in checks))
