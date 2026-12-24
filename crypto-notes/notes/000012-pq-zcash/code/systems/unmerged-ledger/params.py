#!/usr/bin/env python3
"""Chooses the opening's shape for each circuit in counts.out, shows that every round reaches 2^-127, and writes shapes.inc."""
import os
import sys
from math import ceil

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "..", "short-proofs", "lean-payment-proof"))
import shapes

lines = []
for row in open(os.path.join(here, "counts.out")):
    n, variant, *rest = row.split()
    n, count = int(n[2:]), {a: int(b) for a, b in (f.split("=") for f in rest)}
    hash_first = variant == "structured"
    size, k1, k2, q, l, rows = shapes.best_shape(count["entries"], count["messages"], hash_first)
    parts = shapes.opening_bytes(k1, k2, q, l, rows, hash_first) | {"front": 16 * count["messages"]}
    print(f"n={n} {variant}: {count['calls']} calls, {count['entries']} entries, {rows - 5} data rows, {count['factors']} factors in the masks' weights")
    print("  " + shapes.describe(k1, k2, q, l, rows))
    print("  tau " + ("2^-128" if hash_first else "2^-127") + ", inner rounds at most 2^-127")
    print("  bytes: " + ", ".join(f"{a} {b:.0f}" for a, b in parts.items()) + f"; total {size:.0f}")
    grind = max(0, ceil(127 + shapes.fold_error(k1, k2, q)))
    lines.append(f"  if (n == {n} && {'!' * hash_first}dense) return {{{k1}, {k2}, {q}, {l}, {str(hash_first).lower()}, {grind}}};\n")
open(os.path.join(here, "shapes.inc"), "w").writelines(lines)
