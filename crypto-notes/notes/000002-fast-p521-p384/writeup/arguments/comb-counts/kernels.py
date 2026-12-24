#!/usr/bin/env python3
"""kernels.py: vector kernels written by bench/ablations/vector, with one element in each lane or (row) one element across the lanes.
For each: the operations other than loads and stores, and the bounds in cycles by the ports and by the critical path in the generator's model of Ice Lake
(the path from one turn of a loop to the next, 0 if the turns are independent).
Each kernel is tested against its formula. Needs numpy, scipy and a C compiler; a few minutes on four cores."""
import os
import sys
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
VECTOR = HERE + "/../../../bench/ablations/vector"
sys.dont_write_bytecode = True
os.environ["FORMULA_ROOTS"] = HERE + ":" + VECTOR + "/more"
sys.path.insert(0, VECTOR)
import emit
import gen
from engines import engine
from plan import Plan, Planner
from program import Program
from realise import Kernel

ENGINES = [("P-384", "IFMA-256", "Ifma384Lanes(4, True)"), ("P-384", "IFMA-512", "Ifma384Lanes(8, True)"),
           ("P-521", "IFMA-256", "Ifma521Lanes(4, 11, 2, vertical=True)"), ("P-521", "IFMA-512", "Ifma521Lanes(8, 11, 1, vertical=True)"),
           ("P-521", "AVX2", "Int29Lanes(4, True)")]
ROW = ("P-384", "IFMA-512 row", "Ifma384Rows(8, 1, start=1)")
OUT = {"out": "all"}
FIELD = [(f, OUT) for f in "field-product field-square field-sum two-products two-products-shared".split()]
STEPS = [("chain-add-open-5m2s1d", {"r": "r'"}), ("chain-add-7m2s", {}), ("chain-vieta-2m1s3d", {"p": "q"})]
JOBS = [(e, f) for e in ENGINES if e[1] == "IFMA-512" for f in STEPS] + [(e, f) for e in ENGINES for f in FIELD]
JOBS += [(ROW, (f, {"S": "D'"})) for f in ("dbl-line3-5m3s", "dbl-line3-without-z")] + [(ROW, ("field-product-chain", {}))]


def operations(job):
    (curve, backend, spec), (formula, feed) = job
    prog, e = Program([formula], feed), engine(spec)
    prog.check(e.p)
    found = []
    steps, seeds = (7000, 2) if "row" in backend else (3000, 1)
    for seed in range(seeds):
        for *_, late, q in gen.one((spec, [formula], feed, "icx", len(prog.products), 1, 1, 0.3, steps, seed, seeds)):
            pl = Planner(prog, e, "icx")
            pl.late, pl.effort = late, 2000
            k = Kernel(pl, Plan.load(q))
            g = k.solve()
            k.test()
            n = emit.counts(g)
            found.append((sum(v for c, v in n.items() if c not in ("load", "store", "loadw")), emit.pipe_bound(n, "icx", g.lanes), emit.path_bound(g, "icx")))
    return f"{curve},{backend},{formula},%d,%.1f,%.1f" % min(found)


if __name__ == "__main__":
    print("curve,backend,formula,operations,ports,path")
    with Pool(4) as pool:
        for row in pool.imap(operations, JOBS):
            print(row, flush=True)
