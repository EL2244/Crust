#!/usr/bin/env python3
"""fields.py [SET].. >> plans.jsonl: plans for the sets fields (one product, square or sum of two products a turn, one element a lane), chains (independent against dependent
multiplications), options (options of an engine, one against another), splits (products and squares in floating point) and open (doublings for one point a lane)."""
import json
import os
import sys
from multiprocessing import Pool
import gen
import races

P384 = "fold-plain fold-karatsuba montgomery-4 montgomery-4-karatsuba montgomery-52".split()
P521 = "11-plain 11-one-cut 11-two-cuts 12-two-cuts 10-digit 10-sign".split()
JOBS = [("fields", f"fields-{w}-vertical-{f}", op) for w in (128, 256, 512) for f in P384 for op in ("product", "square", "sum")] + \
       [("fields", f"limbs-{w}-vertical-{f}", op) for w in (128, 256, 512) for f in P521 for op in ("product", "square")] + \
       [("chains", e, op) for e in "p384-256-vertical p384-256-row p384-512-vertical p384-512-row p521-256-vertical11 p521-256-row p521-512-vertical11 p521-512-two p521-512-row".split()
        for op in ("product", "product-chain", "square", "square-chain") if "chain" in op or "two" not in e]
JOBS += [("splits", f"q384-{w}-vertical-{f}", op) for w in ("avx2", "512f") for op, fs in (("product", "constants chained chained-one-level chained-schoolbook offset"),
                                                                                            ("square", "constants constants-doubled chained chained-doubled offset")) for f in fs.split()] + \
        [("splits", f"q521-{w}-vertical-{f}", op) for w in ("avx2", "512f") for f, op in (("schoolbook", "product"), ("one-cut", "product"), ("two-cuts", "product"), ("schoolbook", "square"))] + \
        [("splits", "q521-avx2-vertical-integers", op) for op in ("product", "square")] + [("splits", f"q{c}-512f-four-pairs", op) for c in (384, 521) for op in ("product-chain", "square-chain")]
JOBS += [("options", name, op) for name, (k, form, _) in races.OPTION.items() for op in races.OPTIONS[k][2] if (k, op) != ("integers", "square") or "tower" in form]


def plan(job):
    kind, name, op = job
    (formula, feed, _), spec = races.FIELD[op][0], races.ENGINES[name][0]
    found = sorted((x for loads in (1, 0) for x in gen.one((spec, [formula], feed, "icx", 2 if op == "sum" else 1, loads, 1, 0.3, 2000, 0, 1))), key=lambda x: x[0])
    return found and dict(set=kind, kernel=f"{name}.{op}.icx.0", engine=spec, formula=[formula], feed=feed, core="icx", late=found[0][3], plan=found[0][4])


def doubling(formula):
    spec, k = races.ENGINES["p521-512-vertical11"][0], 7 * races.per_turn(formula)
    found = sorted((x for seed in (0, 1) for x in gen.one((spec, [formula], {}, "icx", k, 1, 1, 0.3, 7000 * k // 7, seed, 2))), key=lambda x: x[0])
    return dict(set="open", kernel=f"p521-512-vertical11.{formula}.icx.0", engine=spec, formula=[formula], feed={}, core="icx", late=found[0][3], plan=found[0][4])


if __name__ == "__main__":
    with Pool(len(os.sched_getaffinity(0))) as pool:
        wanted = lambda name: name in sys.argv[1:] or len(sys.argv) == 1
        for x in [*pool.imap(plan, [j for j in JOBS if wanted(j[0])]), *pool.imap(doubling, races.OPEN * wanted("open"))]:
            if x:
                print(json.dumps(x, separators=(",", ":")))
