#!/usr/bin/env python3
"""top_levels.py TEXT CALLS HINTS : the lines 'level' for a block proof whose clients have CALLS units of calls and HINTS of hints.

Code lengths, folds and grinding are those in the parameter text TEXT. Dimensions follow from the size of the program, and
each level opens the fewest columns that its certificate allows.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../systems/proof-tower-machine-checks/image"))
from levels import pinned, queries_ok

MARGIN = 4


def main(text, calls, hints):
    rows = [l.split()[1:] for l in open(text) if l.startswith("level\ttop")]
    for g in range(7):
        mine = [[int(x) for x in r[1:]] for r in rows if r[0] == f"top{g}"]
        segments = ((4 * calls + hints + (3 >> g) + 1) << g) + 1
        later = sum(r[1] for r in mine[1:])
        k = -(-256 * segments >> later) << later
        for l, R, nv, n, _, _, gq, gf, samples, coded in mine:
            if l:
                k >>= R
            agree = pinned(R, nv - R, n, k, gf - MARGIN, 2 if l else 4)[0]
            t = next(t for t in range(1, 129) if queries_ok(MARGIN, n, t, gq, agree))
            print("level", f"top{g}", l, R, nv, n, k, t, gq, gf, samples, coded, sep="\t")


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
