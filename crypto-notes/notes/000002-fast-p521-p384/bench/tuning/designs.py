#!/usr/bin/env python3
"""designs.py > ../results/tuning/designs.csv: operation counts of vector kernels written by ../ablations/vector, for the designs of chapter 10.

A row counts one turn of a kernel's loop, in all lanes. operations: vector operations but loads and stores; multiply: the multiplications and multiply-adds among them;
mulx: scalar word products beside them; moves: permutations and shuffles; ports: the bound in cycles in the generator's model of Ice Lake. Doublings take the stored
plans of the timed kernels, the others the best of three searches. Each kernel is tested against its formula. Counts are taken before registers are allocated, so without spills.
Rows named part-* are the prices that the planner works with, untested and for factors of a typical size, so they need not add up to a kernel: the columns of a
product, the preparation of either factor, which products with a common factor share, the columns of a square, the carry, and the carry of a sum of carried values.
Needs numpy, scipy and a C compiler; fifteen processor-minutes."""
import json
import os
import sys
from multiprocessing import Pool
VECTOR = os.path.dirname(os.path.abspath(__file__)) + "/../ablations/vector"
sys.dont_write_bytecode = True
os.environ["FORMULA_ROOTS"] = VECTOR + "/more"
sys.path.insert(0, VECTOR)
import emit
from engines import *
from plan import Plan, Planner
from program import Program
from realise import Kernel
from ssa import Refused


FIELD = "field-product field-square field-sum parts".split()
CHAIN = "field-product-chain field-square-chain".split()
STORED = {p["kernel"]: p for p in map(json.loads, open(VECTOR + "/plans.jsonl"))}
JOBS = [  # curve, design, engine, formulas
    ("P-521", "IFMA-512; eleven limbs; schoolbook; merge by shift and addition", "Ifma521Lanes(8, 11, 0, 'shift', vertical=True)", FIELD),
    ("P-521", "IFMA-512; eleven limbs; schoolbook; merge by the start of the sum", "Ifma521Lanes(8, 11, 0, vertical=True)", FIELD[:3]),
    ("P-521", "IFMA-512; eleven limbs; schoolbook; merge by multiply-add", "sized(Ifma521Lanes(8, 11, 0, 'mad', vertical=True), 1, 1)", FIELD[:2]),
    ("P-521", "IFMA-512; eleven limbs; one level; merge by shift and addition", "Ifma521Lanes(8, 11, 1, 'shift', vertical=True)", FIELD[:1]),
    ("P-521", "IFMA-512; eleven limbs; one level", "Ifma521Lanes(8, 11, 1, vertical=True)", FIELD),
    ("P-521", "IFMA-512; eleven limbs; two levels", "Ifma521Lanes(8, 11, 2, vertical=True)", FIELD),
    ("P-521", "IFMA-256; eleven limbs; Karatsuba squaring", "Ifma521Lanes(4, 11, 2, vertical=True, ksq=True)", ["field-square"]),
    ("P-521", "IFMA-512; ten limbs; digit", "Ten521(8, True)", ["field-product", "field-square", "parts"]),
    ("P-521", "IFMA-512; ten limbs; sign", "Sign521(8, True)", ["field-product", "field-square", "parts"]),
    ("P-521", "IFMA-512; ten limbs; sign; masks", "Sign521(8, True, 'mask')", ["field-product", "parts"]),
    ("P-521", "IFMA-128; ten limbs; a round of two", "Ten521(2)", ["p521-128-lanes10.six-squares.icx.0"]),
    ("P-521", "IFMA-128; eleven limbs; a round of two", "Ifma521Lanes(2, 11, 2)", ["p521-128-lanes11.six-squares.icx.0"]),
    ("P-521", "IFMA-256; a round of four", "Ifma521Lanes(4, 11, 2)", ["p521-256-lanes11.plane.icx.0"]),
    ("P-521", "IFMA-256; limb windows", "Tape521(4)", CHAIN + ["p521-256-row.seven-second.icx.0"]),
    ("P-521", "IFMA-512; limb windows; two elements", "Tape521(8)", CHAIN + ["p521-512-two.six-squares.icx.0"]),
    ("P-521", "AVX2; 18 x 29; schoolbook", "Int29Lanes(4, True, 'school')", FIELD[:1]),
    ("P-521", "AVX2; 18 x 29; three-way split", "Int29Lanes(4, True, 'blocks')", ["field-product", "parts"]),
    ("P-521", "AVX2; 18 x 29; tower", "Int29Lanes(4, True)", FIELD),
    ("P-521", "AVX2; 18 x 29; tower; looser limbs", "Int29Lanes(4, True, exact=False)", ["field-product", "parts"]),
    ("P-521", "AVX2; 18 x 29; two lanes an element", "Int29Pairs(4)", CHAIN),
    ("P-521", "AVX2; halves of 58 bits", "Halves58()", CHAIN),
    ("P-521", "AVX-512F; doubles; schoolbook", "Fma521Lanes(8, True, 0)", FIELD[:2]),
    ("P-521", "AVX-512F; doubles; two levels", "Fma521Lanes(8, True)", FIELD),
    ("P-521", "AVX2; doubles; two levels", "Fma521Lanes(4, True)", FIELD[:2]),
    ("P-521", "AVX-512F; doubles; two lanes an element", "Fma521Pairs()", CHAIN + ["parts", "q521-512f-four-raw.plane.icx.0"]),
    ("P-521", "AVX-512F; doubles; two lanes an element; constants taken off", "Fma521Pairs(raw=False)", ["parts", "q521-512f-four.plane.icx.0"]),
    ("P-384", "IFMA-512; schoolbook", "Ifma384Lanes(8, True, kara=False)", FIELD[:3]),
    ("P-384", "IFMA-512; one level", "Ifma384Lanes(8, True)", FIELD),
    ("P-384", "IFMA-512; one level; merge by shift and addition", "Ifma384Lanes(8, True, m16=False)", FIELD[:3]),
    ("P-384", "IFMA-512; fold by the multiplier", "Ifma384Columns(8, True, cut='')", FIELD),
    ("P-384", "IFMA-512; schoolbook; fold by the multiplier", "Ifma384Columns(8, True, cut='', kara=False)", FIELD[:2]),
    *[("P-384", f"IFMA-512; one level; factors of {a} and {b} units", f"sized(Ifma384Lanes(8, True, merge='chain'), {a}, {b})", FIELD[:1]) for a, b in ((1, 1), (2, 1), (4, 1), (3, 3), (7, 7))],
    ("P-384", "IFMA-512; schoolbook; factors of 52 bits", "sized(Ifma384Lanes(8, True, merge='chain', kara=False), 16, 16)", FIELD[:1]),
    ("P-384", "IFMA-512; schoolbook; fold by the multiplier; factors of 52 bits", "sized(Ifma384Columns(8, True, cut='', merge='chain', kara=False), 16, 16)", FIELD[:1]),
    ("P-384", "IFMA-256; a round of four", "Ifma384Lanes(4)", ["p384-256-lanes.plane.icx.0"]),
    ("P-384", "IFMA-256; two registers an element", "Ifma384Rows(4, 2, bytes=True, start=1)", CHAIN + ["p384-256-row.tangent.icx.0"]),
    ("P-384", "IFMA-512; one register an element", "Ifma384Rows(8, 1, start=1)", CHAIN + ["p384-512-row.tangent.icx.0"]),
    ("P-384", "AVX2; doubles; offset limbs", "Fma384Lanes(4, True)", CHAIN + ["parts"]),
    ("P-384", "AVX2; doubles; offset limbs; a round of four", "Fma384Lanes(4)", ["q384-avx2-lanes.plane.icx.0"]),
    ("P-384", "AVX2; doubles; chained columns", "Fma384Lanes(4, True, 'chain')", CHAIN + ["parts"]),
    ("P-384", "AVX2; doubles; chained columns; a round of four", "Fma384Lanes(4, split='chain')", ["q384-avx2-chain.plane.icx.0"]),
    ("P-384", "AVX-512F; doubles; offset limbs", "Fma384Lanes(8, True)", CHAIN),
    ("P-384", "AVX-512F; doubles; chained columns", "Fma384Lanes(8, True, 'chain')", CHAIN),
    ("P-384", "AVX-512F; doubles; two lanes an element", "Fma384Pairs()", CHAIN + ["parts", "q384-512f-four-raw.plane.icx.0"]),
]


def line(n, lanes):
    total = lambda *cs: sum(n.get(c, 0) for c in cs)
    return sum(n.values()) - total("load", "loadw", "store", "smul", "smulh", "salu"), total("mul", "mulu", "fma"), total("smulh"), total("perm", "align", "shuf", "shufd"), total("load", "loadw"), total("store"), round(emit.pipe_bound(n, "icx", lanes), 1)


def tested(prog, e, late, plan):
    pl = Planner(prog, e, "icx")
    pl.late, pl.effort = late, 2000
    k = Kernel(pl, Plan.load(plan))
    g = k.solve()
    k.test()
    return line(emit.counts(g), g.lanes)


def counted(job):
    spec, formula, seed = job
    e = eval(spec)
    if formula == "parts":
        return [("part-" + name, line(e.prices("icx")[k], e.lanes)) for name, k in (("columns", "mul"), ("first-factor", "a"), ("second-factor", "b"), ("square-columns", "sqr"), ("carry", "carry"), ("carry-of-a-sum", "carryn"))]
    if formula in STORED:
        p = STORED[formula]
        assert p["engine"] == spec
        return [("+".join(p["formula"]), tested(Program(p["formula"], p["feed"]), e, p["late"], p["plan"]))]
    prog = Program([formula], {} if formula in CHAIN else {"out": "all"})
    pl, found = Planner(prog, e, "icx"), []
    for pl.strict in range(4):                      # plans that the exact ranges refuse are dropped; if all are, factors are held smaller
        for loads in (1, 0)[:1 + (e.slots > 1)]:
            for _, q in pl.race(-(-len(prog.products) // e.slots), loads, 1, 1500, seed, 0.3, (0, 1))[:3]:
                try:
                    found.append((formula, tested(prog, e, 0.3, q.dump())))
                except Refused:
                    pass
        if found:
            break
    return sorted(found)[:1]


if __name__ == "__main__":
    jobs = [(c, d, spec, f) for c, d, spec, fs in JOBS for f in fs]
    print("curve,design,kernel,operations,multiply,mulx,moves,loads,stores,ports")
    with Pool() as pool:
        found = pool.imap(counted, [(spec, f, seed) for _, _, spec, f in jobs for seed in range(3)])
        for c, d, _, f in jobs:
            three = [x for x in (next(found) for _ in range(3)) if x]
            if not three:
                sys.exit(f"no plan within the ranges: {c}, {d}, {f}")
            for name, n in min(three):
                print(c, d, name, *n, sep=",", flush=True)
