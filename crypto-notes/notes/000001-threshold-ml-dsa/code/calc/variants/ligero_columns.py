#!/usr/bin/env python3
"""The error of the Ligero proofs in Nunatak on oblivious transfer, at each distance of the proximity test.

Run:  python3 ligero_columns.py              prints the figures and checks them
      python3 ligero_columns.py --controls   changes one input of each check; each check must then fail
"""
import sys
from math import comb, log2

CONTROLS = "--controls" in sys.argv
pick = lambda true, control: control if CONTROLS else true
seen = []


def check(name, holds):
    seen.append(bool(holds))
    print(("ok   " if holds else "FAIL ") + name)


Q, N, K, WIDE, T = 8380417, 8192, 1024, 2047, 200
D = N - K + 1
far = lambda e: T * log2(1 - e / N)
for name, e in (("under d/4", (D - 1) // 4), ("under d/3", (D - 1) // 3), ("3n/8", 3 * N // 8)):
    print(f"e {name} = {e}: rows that are far pass {T} columns with 2^{far(e):.1f}")
E = 3 * N // 8
print(f"distinct columns: 2^{log2(comb(N - E, T)) - log2(comb(N, T)):.1f}; three gaps n/q^7: 2^{log2(3 * N) - 7 * log2(Q):.1f}")
check("3n/8 lies in the unique-decoding range of the rows' code", 2 * pick(E, E + 600) <= N - K)
check("and of the code of degree below 2,047", 2 * pick(E, E + 1) <= N - WIDE)
check("two sets of agreement share 2,048 columns, and 2,047 fix a product", N - 2 * pick(E, E + 1) >= WIDE)
check("a false response fits at most 5n/8 columns", WIDE - 1 + pick(E, E + 3) <= N - E)
total = log2(2 ** far(pick(E, (D - 1) // 3)) + (3 * N + 4) / Q**7)
check("the sum is under 2^-135.5", total < -135.5)
check("18 digits of 8 bits give 2^-144", pick(18, 17) * 8 == 144)
print(f"\n{sum(seen)} of {len(seen)} checks hold")
sys.exit(0 if sum(seen) == (0 if CONTROLS else len(seen)) else 1)
