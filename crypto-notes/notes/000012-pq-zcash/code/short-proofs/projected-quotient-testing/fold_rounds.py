#!/usr/bin/env python3
"""fold_rounds.py: the error of the block fold for the layers with a long sample.

These layers pack their bits as the deep pin does, so the fold errs with probability at most
(2 k1 - 2 + r0) / Q^c', where a row has k2 blocks of k1 coefficients (Theorem 3, with deg y < k1).
The staggered sets fix k2 = e'/c'. The sets of group 1 do not record it, so we take the fewest
blocks, k2 = 2, and also the number that makes the fold's two messages shortest.
"""
import json
from math import ceil, log2


def bits(k, k2, lg_q, gap, r0):
    """Generators of the field only: the subfields have at most 2 Q^(c'/2) elements in all."""
    size = lg_q * gap + log2(1 - 2 * 2.0 ** (-lg_q * gap / 2))
    return size - log2(2 * ceil(k / k2) - 2 + r0)


def report(name, values):
    low, high = min(values), max(values)
    print(f"{name}: {len(values)} sets, {low:.1f} to {high:.1f} bits before grinding;"
          f" {132 - high:.1f} to {132 - low:.1f} bits of grinding reach 132")


group = [x for x in json.load(open("layers.json")) if x["grp"] == 1]
best = lambda x: min(range(2, x["k"]), key=lambda k2: 2 * ceil(x["k"] / k2) + x["cp"] * k2)
report("group 1, two blocks", [bits(x["k"], 2, x["L"], x["cp"], x["r0"]) for x in group])
report("group 1, shortest messages", [bits(x["k"], best(x), x["L"], x["cp"], x["r0"]) for x in group])

staggered = [list(map(int, line.split()[:8])) for line in open("../projected-quotient-staggered/layers.txt")]
report("staggered", [bits(k, e2 // gap, lg_q, gap, gap - 1) for _, n, k, lg_q, a, e, e2, gap in staggered])
name, k, lg_q, gap, r0 = "Appendix A, group 1", 624, 20, 6, 2
x = {"k": k, "cp": gap}
print(f"{name}: {bits(k, 2, lg_q, gap, r0):.1f} bits with two blocks,"
      f" {bits(k, best(x), lg_q, gap, r0):.1f} with {best(x)}")
