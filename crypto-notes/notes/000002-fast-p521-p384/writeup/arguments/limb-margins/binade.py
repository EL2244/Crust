#!/usr/bin/env python3
"""binade.py: how close the limb products come to the ends of their binades in the P-384 doublings on offset limbs among the test kernels (numpy, scipy).
The generator carries an interval through every operation; this records the one at each fused multiply-add that rounds."""
import json
import os
import sys
sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__)) + "/../../../bench/ablations/vector"
os.chdir(here); sys.path.insert(0, here)
import fp
from engines import engine
from plan import Plan, Planner
from program import Program
from realise import Kernel
from ssa import ANY

seen, rounded = [], fp.rounded


def noted(g, a, b, c, m, sp=1):
    for x, y, z, e in zip(a.r, b.r, c.r, m):
        if all(v is not ANY and not v.k for v in (x, y, z)):
            t = fp.fr(z).sum(fp.product(x, y), sp)
            seen.append((g, min(t.lo - fp.two(e), fp.two(e + 1) - fp.two(e - 52) - t.hi) / fp.two(e), e, z.hi < fp.two(60)))
    return rounded(g, a, b, c, m, sp)


fp.rounded = noted
for plan in map(json.loads, open("plans.jsonl")):
    if plan["engine"] == "Fma384Lanes(4)" and plan["set"] == "doublings":
        pl = Planner(Program(plan["formula"], plan["feed"]), engine(plan["engine"]), plan["core"])
        pl.late, pl.effort = plan["late"], 2000
        k = Kernel(pl, Plan.load(plan["plan"]))
        g = k.solve()
        k.test()
        least = lambda alone: min((x, e) for h, x, e, a in seen if h is g and a == alone)
        assert least(True)[0] >= 0 and least(False)[0] >= 0
        print(f"{plan['formula'][0]:25}", "; ".join(f"{name} {100 * x:.3f}% (2^{e})" for name, (x, e) in (("offset limbs", least(True)), ("differences with a constant", least(False)))))
        seen.clear()
