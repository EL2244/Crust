#!/usr/bin/env python3
"""Operation counts and port bounds of P-521 squarings in 128-bit registers, from the generator of the test kernels (numpy, scipy)."""
import os
import pathlib
import sys
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parents[3] / "bench/ablations/vector"
os.chdir(here); sys.path.insert(0, str(here))
import emit, gen, races
from engines import engine
from plan import Plan, Planner
from program import Program
from realise import Kernel

formula, feed, _ = races.FIELD["square"][0]
for name, text in (("11-plain", "eleven limbs, 66 limb products"), ("11-two-cuts-ksq", "eleven limbs, Karatsuba, 56"), ("10-digit", "ten limbs, 55")):
    spec = races.ENGINES["limbs-128-vertical-" + name][0]
    best = min(gen.one((spec, [formula], feed, "icx", 1, 1, 1, 0.3, 300, 0, 1)), key=lambda x: x[0])
    pl = Planner(Program([formula], feed), engine(spec), "icx")
    g = Kernel(pl, Plan.load(best[4])).count()
    n = emit.counts(g)
    ops = {k: v for k, v in n.items() if k in emit.CORES["icx"][0] and k not in ("load", "loadw", "store")}
    print(f"{text}: {sum(ops.values())} operations {ops}; bounds in cycles: "
          + ", ".join(f"{c} {emit.pipe_bound(n, c, 2):.1f}" for c in ("icx", "glc", "zen4", "zen5"))
          + f"; three ports, shifts on any of them {max(ops['mul'] / 2, sum(ops.values()) / 3):.1f}")
