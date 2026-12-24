#!/usr/bin/env python3
"""The range of the lattice aggregate's proof against SIS, with each commitment priced at its own modulus.

Run from code/calc/aggregate: python3 lattice-sis.py
A commitment has a wide block u and an identity block x with bounds of their own. Our cost models take one
bound, so each instance is read in two ways that every solution meets: the larger bound on all entries, as the Dilithium
specification prices its SIS (appendix C.3), and one Euclidean bound on both blocks. It takes the higher of the two.
The tables of level 1 have only the first reading, and the last level only the second.
Prices are classical core-SVP bits. A solver reruns the attacker, so the range is half of a price less its factor.
Tiers of trees have one bound, and their terms lie over 40 bits under those that bind here (lattice-ranges.py).
The commitments come from _lattice-parameters.jsonl and _lattice-192-parameters.jsonl, at all sets, forms and sizes.
Bounds 1 and 2 are two counts of the extractor's reruns, as the parameter files give them: bound 1 has the smaller factor and so the better range, bound 2 the smaller error of a fold.
"""
import json
from importlib.util import module_from_spec, spec_from_file_location
from math import hypot, log2, sqrt
from multiprocessing import get_context
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("ranges", HERE / "lattice-ranges.py")
ranges = module_from_spec(spec)
spec.loader.exec_module(ranges)


def price(q, rows, width, scale, bounds):
    """[(price, norm, bound)]. Two bounds are lengths of pairs, which allow entries up to 2 / sqrt(3) times as large.
    Four are the Euclidean lengths of u and x and their largest entries. One is the length of u beside x / 2^scale."""
    euclidean = [hypot(*bounds[:2])] if len(bounds) == 4 else [bounds[0] * 2 ** scale] if len(bounds) == 1 else []
    largest = [max(bounds[2:])] if len(bounds) == 4 else [max(bounds) * 2 / sqrt(3)] if len(bounds) == 2 else []
    return ([(ranges.euclidean(rows, width, log2(q), b), "l2", b) for b in euclidean]
            + [(ranges.largest(rows, width, log2(q), b), "linf", b) for b in largest])


PRICES = {}


def instance(line, rows, width, scale, bounds, wider=1):
    return line["modulus"], rows, min(width, 6 * rows + 4096), scale, tuple(wider * b for b in bounds)


def readings(*key):
    if key not in PRICES:
        PRICES[key] = price(*key)
    return PRICES[key]


def terms(line, theorem=0, wider=1, pick=max):
    """[(price less factor, name, rows, width, factor, readings)], the largest term first."""
    out = []
    for name, rows, width, scale, factor, bounds in line["instances"]:
        r = readings(*instance(line, rows, width, scale, bounds, wider))
        out.append((pick(r)[0] - factor[theorem], name, rows, width, factor[theorem], r))
    return sorted(out)


def reach(line, theorem=0, wider=1, pick=max):
    return -log2(sum(2.0 ** -t[0] for t in terms(line, theorem, wider, pick))) / 2


lines = []  # an instance: name, rows, width, log2 of the scale of x at the last level, log2 of the factors of bounds 1 and 2, bounds
for x in (json.loads(y) for c in ("lattice", "lattice-192") for y in open(HERE / f"_{c}-parameters.jsonl")):
    own = [i for i in x["instances"] if i["bounds"][0]["block"] != "digits"]
    lines.append(dict(x, instances=[[i["name"], i["degree"] * i["rank"], i["width"], i["scale"], i["log2_factor"],
                                     [round(b["value"]) for b in i["bounds"]]] for i in own]))
keys = sorted({instance(x, rows, width, scale, bounds) for x in lines for _, rows, width, scale, _, bounds in x["instances"]})
with get_context("fork").Pool() as pool:
    PRICES.update(zip(keys, pool.starmap(price, keys, 4)))

print("A. Four rows: the five largest terms")
for name, form, keys in (("standard", "direct", 15), ("standard", "direct, two blocks", 15), ("standard", "half", 15),
                         ("tight", "with a digest, two blocks", 14)):
    x = next(x for x in lines if (x["set"], x["form"], x["log2_keys"], x["log2_slots"]) == (name, form, keys, keys))
    print(f"  {name}, {form}, 2^{keys} keys: range for one key {ranges.down(reach(x))},",
          f"and {ranges.down(reach(x, pick=lambda r: r[-1]))} by the larger bound alone, where an instance has one")
    for left, part, rows, width, factor, r in terms(x)[:5]:
        print(f"    {part}: {rows} by {width}, factor {factor}, left {left:.1f};", "; ".join(f"{n} {b:.0f}: {p:.1f}" for p, n, b in r))

print("B. The range for one key at the worst and the best size, and the least price")
for name, form in (("standard", "direct"), ("standard", "half"), ("tight", "direct"), ("tight", "half"), ("tight", "with a digest"),
                   ("wide", "direct"), ("wide", "half")):
    own = [x for x in lines if x["set"] == name and x["form"].startswith(form)]
    cells = []
    for theorem in (0, 1):
        for cap in (10, 16):
            some = sorted(reach(x, theorem) for x in own if x["log2_keys"] <= cap)
            cells.append(f"{ranges.down(some[0])} to {ranges.down(some[-1])}")
    least = min((max(t[5])[0], t[1]) for x in own for t in terms(x))
    print(f"  {name}, {form}, {len(own)} sizes and forms: bound 1 {cells[0]} up to 2^10 keys, {cells[1]} up to 2^16;",
          f"bound 2 {cells[2]}, {cells[3]}; least price {least[0]:.1f} ({least[1]})")

for name in ("standard", "tight"):
    own = [x for x in lines if x["set"] == name and x["form"].startswith("direct")]
    x = min(own, key=reach)
    print(f"  {name}, direct, the worst size: {ranges.down(reach(x))} at 2^{x['log2_keys']} keys and 2^{x['log2_slots']} slots ({x['form']}; {terms(x)[0][1]})")
own = [x for x in lines if x["set"] == "standard" and x["form"] == "direct" and x["log2_keys"] == x["log2_slots"]]
print("  standard, direct, as many slots as keys:", ", ".join(f"{ranges.down(reach(x))} at 2^{x['log2_keys']}" for x in own))

print("C. Controls")
print(f"  ML-DSA-65's SelfTargetMSIS by the first reading: {ranges.largest(1536, 3072, log2(8380417), 724481):.1f}, printed 186")
x = next(x for x in lines if (x["set"], x["form"], x["log2_keys"], x["log2_slots"]) == ("standard", "direct", 15, 15))
assert reach(x, 0, 2) < reach(x) - 3
print(f"  bounds twice as wide lower the first range from {ranges.down(reach(x))} to {ranges.down(reach(x, 0, 2))}")
