#!/usr/bin/env python3
"""Compares the counts of proof_model.py with those that the prototype prints in prototype.out."""
import re
from proof_model import BLAKE2B, BLAKE3, Hash, Shape, merge, verify

HASHES = {"": Hash("BLAKE3", BLAKE3, 12, 0, 32, 3), "b2b": Hash("BLAKE2b-256", BLAKE2B, 20, 0, 32, 3),
          "p2,b2b": Hash("BLAKE2b-384", BLAKE2B, 20, 0, 48, 5)}


def shape(text):
    a = list(map(int, text.split(",")))
    return Shape(a[0], a[1], a[2], a[4], a[5] == 1, tuple(tuple(a[i:i + 4]) for i in range(6, len(a), 4)))


def report(what, model, counted, bound=False):
    ok = counted <= model < 1.03 * counted if bound else model == counted
    print(f"  {what:24} model {model:7} prototype {counted:7}")
    assert ok, what


missing = set(HASHES)  # hashes and circuits that the file has yet to show
for number, line in enumerate(open(__file__.replace("check_model.py", "prototype.out"))):
    n = {k: int(v) for k, v in re.findall(r"(\w+):? (\d+)", line)}
    if line.startswith("features"):
        features, shapes = re.match(r"features \[(.*)\] shapes (.*)", line).groups()
        h, (first, *rest) = HASHES[features], shapes.split()
        circuits, nodes = {1: shape(first)}, {}
        for x in rest:
            i, child, two, ib, k, s = x.split(":")
            circuits[int(i)], nodes[int(i)] = shape(s), (int(child), two == "1", int(ib), int(k))
        missing = missing - {features} | {(number, i) for i in circuits}
        block = number
        cube = lambda ib: max(s.nb for i, s in circuits.items() if i < 1 << ib)
        print(f"{h.name}: {h.core} words of additions, {h.used} words used of a block")
        continue
    i = n.get("id", 1)
    s = circuits[i]
    missing.discard((block, i))
    if i == 1:
        c, label = verify(h, s), "wallet proof, verifier's"
    else:
        child, two, ib, k = nodes[i]
        inner = nodes.get(child)
        c = merge(h, circuits[child], k, cube(ib), ib, cube(inner[2]) if inner else None, inner[2] if inner else 0, two)
        label = f"merge {i}, circuit's"
        report(label + " lin", c.eq // h.e, n["lin"])  # it prints the count before the last, partial row
    for name, value in (("hash", c.calls), ("mul", c.mul), ("aux", c.aux)):
        report(f"{label} {name}", value, n[name])
    # Three-child nodes sometimes omit a sibling, so the model's length is then an upper bound.
    report("proof bytes", verify(h, s).bytes, n["bytes"], h.arity == 3 and not s.binary)
assert not missing, missing
print("all counts agree")
