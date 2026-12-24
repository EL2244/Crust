#!/usr/bin/env python3
"""catalogue.py: multiplications, linear operations and rounds, read from the programs of the formula catalogue."""
import collections, math, os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../../formulas/tools")
import formula as F

REPS = F.load_reps()


def linear(e, c):
    """Additions and subtractions, small multiples, divisions by 2 or 4. A sign alone is not counted."""
    t = e[0]
    if t in "+-" and len(e) == 3:
        c["sums"] += 1
    elif t == "*" and any(x[0] == "n" and abs(x[1]) > 1 for x in e[1]) and any(x[0] != "n" for x in e[1]):
        c["multiples"] += 1
    elif t == "/":
        c["halvings"] += 1
    for x in F.children(e):
        linear(x, c)


def read(name):
    f = F.parse_formula(F.find_formula(name), REPS)
    cost, lin, kinds = F.cost(f), collections.Counter(), collections.defaultdict(set)
    for l in f.real_lines():
        linear(F.strip(l["expr"]), lin)
        if l["round"] is not None:
            c = {}
            F.count(l["expr"], set(f.const) | {"a", "b"}, c)
            kinds[(l["round"] - 1) % f.rounds_text] |= set(c)
    products = sum(v * (1 if k in "MS" else int(k[1:] or 2)) for k, v in cost.items() if k[0] in "MSD")
    return dict(products=products, rounds=len(kinds), squaring=sum(k == {"S"} for k in kinds.values()),
                sums=lin["sums"], multiples=lin["multiples"], halvings=lin["halvings"], linear=sum(lin.values()))


def table(names):
    print("formula                     products rounds of squarings  at S = 0.6   sums multiples halvings linear")
    for n in names:
        r = read(n)
        print("%-27s %8d %6d %12d %11.1f %6d %9d %8d %6d" % (n, r["products"], r["rounds"], r["squaring"], r["rounds"] - 0.4 * r["squaring"],
                                                             r["sums"], r["multiples"], r["halvings"], r["linear"]))


def P(n): return read(n)["products"]


print("1. Doublings in four lanes; the two forms named dbl2 make two doublings")
table(["plane-dbl-w-4m4s", "plane-dbl-4m4s", "plane-dbl2-20s", "plane-dbl2-3m17s", "dbl-all-squares-10s", "dbl-square-rounds-1m8s"])

print("\n2. Windows 16R + T in four lanes")
table(["win16-add-15r4", "win16-add-14r4", "win16-add-13r4", "win16-add-12r4", "win16-sub-12r4", "win16-add-13r4-w", "win16-add-13r4-w-sq4",
       "win16-add-13r4-sq5", "win16-add-13r4-sq6", "win16-add-squares-13r4", "win16-sub-13r4-sq7", "win16-sub-13r4-sq7-early", "win16-full-13r4"])

print("\n3. Sums of n affine points: multiplications. Trees return X, 2Y, Z; Z^2 and Z^3 cost two more; sequential additions return X, Y, Z^2, Z^3")
print("points  tree of pairs  with three-point additions  tree with Z, Z^2, Z^3  sequential additions")
PAIRS = {3: "tree-3", 4: "tree-4", 5: "tree-5", 6: "tree-6", 8: "tree-8", 12: "tree-12-split", 13: "tree-13", 16: "tree-16"}
THREE = {3: "three-points-10m2s", 5: "tree-5-27", 6: "tree-6-33", 7: "tree-7-40", 8: "tree-8-47", 9: "tree-9-54", 12: "tree-12-78", 13: "tree-13-86", 16: "tree-16-107"}
for n in sorted(set(PAIRS) | set(THREE)):
    p = P(PAIRS[n]) if n in PAIRS else None
    print("%6d %14s %27s %22s %21d" % (n, p or "", P(THREE[n]) if n in THREE else "", p + 2 if p else "", P("chain-start-3m2s") + (n - 2) * P("chain-add-7m2s") + 1))
assert P("tree-4-powers-17m5s") == P("tree-4") + 2
for n in ("tree-8", "tree-8-47"):
    print("%-10s %d linear operations" % (n, read(n)["linear"]))

print("\n4. One chain of six-bit windows in four lanes on P-384")
r = read("win64-sub-17r4-twice")["rounds"]
for t in ("table-32-chain-211", "table-32-chain-215"):
    k = math.ceil(P(t) / 4)
    print("63 windows of %d rounds and %s in %d rounds or more: %.2f rounds per bit" % (r, t, k, (63 * r + k) / 384))

print("\n5. 2A + C for an affine C")
print("(A + C) + A: %d; doubling and mixed addition: %d + %d in tangent coordinates, %d + %d in Jacobian; through a parabola, Z^2 and Z^3 carried: %d" % tuple(
    map(P, ["dadd-chords-13m5s", "dbl-tangent-uvf-4m3s", "madd-tangent-7m4s", "dbl-jac-3m5s", "madd-jac-7m4s", "dadd-parabola-step-13m4s"])))
