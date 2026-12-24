"""Coverings for 28, 32 and 34 holders with a third corrupt: the families behind Table 3 of proofs/seed-engine-coverings.md.

Run:  python3 coverings_larger.py              (about a minute on four cores, 2 GB)
      python3 coverings_larger.py --search     writes _coverings_larger.txt first (about five minutes, 6 GB)

Each family is a union of orbits under a group that moves each holder to each other one, so all holders keep the same number of seeds.
The data file lists base sets. This script builds each family from them, tests it on all sets of f holders, and repeats the search for 28 holders.
The sizes are what the search of _coverings_search.py finds at the listed seed and number of steps. They are upper bounds, and smaller families may exist.
Members are not tested for being good, and no second family is built. coverings_costs.py and coverings_adaptive.py read the sizes from the data file.
"""
import sys
from math import comb
from multiprocessing import Pool
from pathlib import Path

import numpy as np

from _coverings_search import family, group, missed, search

DATA = Path(__file__).resolve().parent / "_coverings_larger.txt"
RUNS = [(28, 9, 10, "line27", 200000), (28, 9, 11, "line27", 200000), (28, 9, 12, "line27", 200000), (32, 10, 12, "field32", 100000), (32, 10, 13, "field32", 60000), (32, 10, 14, "line31", 100000),
        (34, 11, 13, "lines16", 100000), (34, 11, 14, "lines16", 100000), (34, 11, 15, "lines16", 100000)]      # holders, f, d, group, steps; the seed is 1
held = lambda U, N: [len(U) - int((U >> np.uint64(j) & np.uint64(1)).sum()) for j in range(N)]


def find(run):
    N, f, d, name, steps = run
    base = search(name, f, d, 1, steps)
    U = np.concatenate(family(name, base))
    return " ".join(map(str, (N, f, d, len(U), max(held(U, N)), name, steps, *("%x" % x for x in base))))


def test(line):
    N, f, d, sets, most, name, steps, *base = line.split()
    N, f, d, parts = int(N), int(f), int(d), family(name, [int(x, 16) for x in base])
    U, (less, left) = np.concatenate(parts), missed(parts, N, f, d)
    h = held(U, N)
    sound = left == 0 and len(np.unique(U)) == len(U) == int(sets) and (np.bitwise_count(U) == d).all() and int(U.max()) >> N == 0 and max(h) == int(most)
    return [("%d, %d, %d | %s, %d, %d | %d, %d, %.2f | %d to %d | %d" % (N, f, d, name, len(group(name)), len(base), len(U), -(-comb(N, f) // comb(d, f)), len(U) * comb(d, f) / comb(N, f), min(h), max(h), left), sound),
            ("   control: with one orbit left out, %d of the %d sets of %d lie in no member" % (less, comb(N, f), f), less > 0)]


if __name__ == "__main__":
    missed(family("line27", search("line27", 9, 10, 1, 1)), 28, 9, 10)      # compiles once, before the workers start
    with Pool(4) as pool:
        if "--search" in sys.argv:
            DATA.write_text("\n".join(["# python3 coverings_larger.py --search; holders, f, d, sets, most seeds at a holder, group, steps, base sets", *pool.map(find, RUNS[::-1], 1)[::-1]]) + "\n")
        lines = DATA.read_text().splitlines()[1:]
        print("holders, f, d | group, order, orbits | sets, bound by counting, ratio | seeds at a holder | sets of f in no member")
        out = [x for two in pool.map(test, lines[::-1], 1)[::-1] for x in two]
        out.append(("the data file has the listed runs", [tuple(x.split()[:3] + x.split()[5:7]) for x in lines] == [tuple(map(str, r)) for r in RUNS]))
        out.append(("the search returns the stored base sets for 28 holders", pool.map(find, RUNS[:3], 1) == lines[:3]))
    for name, holds in out:
        print(("ok   " if holds else "FAIL ") + name)
    sys.exit(not all(holds for _, holds in out))
