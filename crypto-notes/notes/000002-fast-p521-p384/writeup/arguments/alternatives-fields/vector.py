#!/usr/bin/env python3
"""vector.py: P-521 kernels with IFMA, written by bench/ablations/vector and counted by kind of operation.
Columns: multiply-adds; moves between lanes, those inside the multiplications included (on ten limbs: tests that set a mask); other operations (additions, shifts, logic); their total; the bound by the ports in the generator's model of Ice Lake; for planned kernels, the total in the worst of the three searches.
Loads and stores are left out. Counts are for one turn of the loop, in all lanes. Each kernel is tested against its formula.
Needs numpy, scipy and a C compiler; twenty processor-minutes."""
import json
import os
import sys
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
VECTOR = HERE + "/../../../bench/ablations/vector"
sys.dont_write_bytecode = True
os.environ["FORMULA_ROOTS"] = VECTOR + "/more"
sys.path.insert(0, VECTOR)
import emit
from engines import engine
from plan import Plan, Planner
from program import Program
from realise import Kernel
from ssa import Refused

TIMED = [p for p in map(json.loads, open(VECTOR + "/plans.jsonl")) if p["set"] == "doublings" and p["kernel"].startswith("p521-512-two.")]
LIMBS = [("ten, digit", "Ten521({}, True)"), ("ten, sign", "Sign521({}, True)"), ("ten, sign, masks", "Sign521({}, True, 'mask')"),
         ("eleven, one level", "Ifma521Lanes({}, 11, 1, vertical=True)"), ("eleven, two levels", "Ifma521Lanes({}, 11, 2, vertical=True)")]
SUMS = [("madd-jac-7m4s", {}), ("madd-xyzz-8m2s", {}), ("chain-add-7m2s", {})]
ACROSS = [("eleven", "Tape521(8)"), ("twelve, mixed widths", "Tape521(8, 4, 12)"), ("twelve of 44 bits", "Tape521(8, 4, 12, uniform=True)"),
          ("twelve of 44 bits, every third limb in one register", "Tape521(8, 4, 12, 3, uniform=True)")]


def count(spec, formula, feed, late, plan):
    pl = Planner(Program(formula, feed), engine(spec), "icx")
    pl.late, pl.effort = late, 2000
    k = Kernel(pl, Plan.load(plan))
    g = k.solve()
    k.test()
    n = emit.counts(g)
    moves = sum(n.get(c, 0) for c in ("perm", "align", "shuf", "shufd"))
    total = sum(v for c, v in n.items() if c not in ("load", "store", "loadw"))
    return total, n["mul"], moves, emit.pipe_bound(n, "icx", g.lanes)


def row(what, limbs, formula, c): return f'{what},"{limbs}",{formula},{c[1]},{c[2]},{c[0] - c[1] - c[2]},{c[0]},{c[3]:.1f}'


def timed(p): return row("two elements in 512 bits", "eleven", "+".join(p["formula"]), count(p["engine"], p["formula"], p["feed"], p["late"], p["plan"]))


def planned(job):
    spec, formula, feed, steps, seed = job
    prog = Program([formula], feed)
    rounds = -(-len(prog.products) // engine(spec).slots)
    pl, found = Planner(prog, engine(spec), "icx"), []
    for pl.strict in range(4):                      # plans that the exact ranges refuse are dropped; if all are, factors are held smaller
        for _, q in pl.race(rounds, 1, 1, steps, seed, 0.3, (0, 1))[:4]:
            try:
                found.append(count(spec, [formula], feed, 0.3, q.dump()))
            except Refused:
                pass
        if found:
            break
    return found


if __name__ == "__main__":
    jobs = [("two elements in 512 bits", name, spec, ("field-product-chain", {}), 1000) for name, spec in ACROSS]
    jobs += [("one element a lane at 512 bits", name, spec.format(8), f, 3000) for f in SUMS for name, spec in LIMBS]
    print("layout,limbs,formula,multiply-adds,moves,other,operations,ports,worst search")
    with Pool() as pool:
        for line in pool.imap(timed, TIMED):
            print(line + ",", flush=True)
        found = pool.imap(planned, [(spec, *f, steps, seed) for _, _, spec, f, steps in jobs for seed in range(3)])
        for what, limbs, _, (formula, _), _ in jobs:        # the best of three searches
            each = [min(f) for f in (next(found) for _ in range(3)) if f]; best = min(each, default=None)
            print(row(what, limbs, formula, best) + f",{max(each)[0]}" if best else f'{what},"{limbs}",{formula},no plan within the ranges', flush=True)
