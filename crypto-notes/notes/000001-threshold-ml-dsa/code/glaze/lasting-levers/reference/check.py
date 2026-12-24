#!/usr/bin/env python3
"""Six levers on the session: a second program, written from specs/glaze-lasting-levers.md.

Run: python3 check.py FILE   for ring.txt or coins.txt of ../vectors. It forms each line and exits 0 if all agree.
"""
import importlib
import os
import sys

sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "lasting", "reference"))
path = sys.argv[1]
given = [tuple(x.strip() for x in line.split(" =", 1)) for line in open(path).read().splitlines() if line and not line.startswith("#")]
part = os.path.basename(path).split(".")[0]
made = list(importlib.import_module(dict(ring="ring", coins="crossed")[part]).lines(dict(given)))
off = [a[0] for a, b in zip(given, made) if a != b]
print(f"{part}: {min(len(given), len(made)) - len(off)} of {max(len(given), len(made))} lines agree", *off, sep="\n")
sys.exit(1 if off or len(given) != len(made) else 0)
