#!/usr/bin/env python3
"""Prices 55 shapes of one chain for [k]P, one to four merged digits, under the prices of prices.csv, and again with all prices disturbed.
Columns: backend, bits, call, addition, sum, table point, inversion, further level of sums, lanes, scan of 16 entries, widths in use in that call (as 4+4+4+4).
An inversion above 0 means that each level of sums is made affine. The number of doublings is the same for all shapes."""
import csv, math, os, random, sys
from itertools import combinations_with_replacement as choose
SHAPES = [(w,) for w in range(4, 9)] + list(choose(range(3, 8), 2)) + list(choose(range(3, 7), 3)) + list(choose(range(3, 6), 4))
def cost(shape, bits, add, summ, point, inv, level, lanes, scan):
    m = len(shape); n = math.ceil(bits / sum(shape)); up = lambda v: math.ceil(v / lanes) * lanes; levels = math.ceil(math.log2(m))
    return ((n - 1) * add + sum(up(2**(w - 1)) for w in shape) * point + (m - 1) * up(n) * summ
            + (levels * inv if inv else max(0, levels - 1) * level) + n * sum(2**(w - 1) / 16 for w in shape) * scan)
def rows(path=os.path.join(os.path.dirname(os.path.abspath(__file__)), "prices.csv")):
    for r in csv.reader(l for l in open(path) if not l.startswith("#")):
        yield r[0], int(r[1]), float(r[2]), [float(v) for v in r[3:8]], int(r[8]), float(r[9]), tuple(sorted(map(int, r[10].split("+"))))
if __name__ == "__main__":
    random.seed(1)
    for name, bits, call, p, lanes, scan, used in rows(*sys.argv[1:]):
        over = lambda s, q, c=scan: 100 * (cost(s, bits, *q, lanes, c) - cost(used, bits, *q, lanes, c)) / call
        best = sorted(SHAPES, key=lambda s: over(s, p)); gains = []
        for _ in range(2000):
            *q, c = [v * random.uniform(.85, 1.15) for v in p + [scan]]; gains.append(abs(min(over(s, q, c) for s in SHAPES)))
        gains.sort()
        print("%s: digits are %.0f%% of the call; best %s; %d shapes within 2%% of the best; one six-bit table %+.1f%%; prices off by up to 15%%: the best gains at most %.1f%% in 95%% of draws, %.1f%% in all" % (
            name, 100 * cost(used, bits, *p, lanes, scan) / call, ", ".join("%s %+.1f%%" % ("+".join(map(str, s)), over(s, p)) for s in best[:3]),
            sum(over(s, p) - over(best[0], p) <= 2 for s in SHAPES), over((6,), p), gains[1900], gains[-1]))
