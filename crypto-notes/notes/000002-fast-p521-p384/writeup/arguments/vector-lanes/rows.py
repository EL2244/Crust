#!/usr/bin/env python3
"""Operations of the P-384 doublings with one element in a 512-bit register, from the stored plans of the test kernels (numpy, scipy). Loads and stores are left out."""
import json
import os
import sys
sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__)) + "/../../../bench/ablations/vector"
os.chdir(here); sys.path.insert(0, here)
import emit
from engines import engine
from plan import Plan, Planner
from program import Program
from realise import Kernel

for plan in map(json.loads, open("plans.jsonl")):
    if plan["kernel"].startswith("p384-512-row") and plan["set"] == "doublings":
        pl = Planner(Program(plan["formula"], plan["feed"]), engine(plan["engine"]), plan["core"])
        pl.late, pl.effort = plan["late"], 2000
        k = Kernel(pl, Plan.load(plan["plan"]))
        g = k.solve()
        k.test()
        n = emit.counts(g)
        mads = [o for o in g.live() if o.name in ("madlo", "madhi")]
        assert len(mads) == n["mul"]
        total = sum(v for c, v in n.items() if c not in ("load", "loadw", "store"))
        print(f"{plan['formula'][0]:25} {total} operations, {len(mads)} multiply-adds, {sum(o.src[1].const is None and o.src[2].const is None for o in mads)} of them on limb products; {sum(s[0] == 'carry' for s in k.sc['steps'])} reductions")
