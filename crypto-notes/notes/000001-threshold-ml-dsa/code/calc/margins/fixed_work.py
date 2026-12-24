"""The fixed work behind Table 13 of security/margins.md, and the plateaus that its caption names.

Run: python3 fixed_work.py
A plateau is the loss of a term times the advantage that the work buys by the linear rule, on the stored prices of _data/prices.json. Parts 1
to 3 take the work from the entries in _data, where each item names the proof that states its count or calls it our own. Parts 4 to 6 name
their sources. All figures are estimates by the method of that page. They leave out the powers near 1 of the theorems and all quantum databases,
and the work of honest parties unless a line says otherwise. Rough terms are the calls of honest parties and 2^49 gates for the test on digits,
which part 4 counts. The page rounds a plateau up to a power of two.
Controls. Part 1: with two more bits of work on each item no line of the table is met. Part 6: without its loop, Lean's solver stays within a bit
of the table's line; the bound on the ends gives the listed depths as the least that serve; a direct sum lies under the bound by moments.
"""
import os
import re
from collections import Counter
from math import erfc, log, log2, sqrt

import _margins as mg
import tables

MODELS = {"ROM": ("gates",), "QROM": ("q40", "q64")}
signed = lambda xs: "; ".join("%.1f" % x for x in xs)
title = lambda row: row.get("fixed_name", row["name"]) + (", " + row["size"] if "size" in row else "")


def entry(row, oracle):
    return None if oracle == "QROM" and "quantum" not in row else tables.main_entry(row, oracle)


def items(d, model, counts):
    """(instance, log2 of the gates, loss) of the items that act at these counts."""
    p = tables.pricers[model]
    env = p.env(d, None, counts)
    found = [(t["instance"], mg.ev(t["work"], env) + p.m.hash_cost, mg.total(t.get("loss"), env)) for t in d.get("fixed_work", [])]
    return [x for x in found if min(x[1:]) > -500]


def plateau(d, model, counts, more=0, on=None):
    """With on, the items on the first instance, the key's, are charged on that problem. The entries give both problems one loss."""
    found = items(d, model, counts)
    found = [(on, w, x) for name, w, x in found if name == found[0][0]] if on else found
    return mg.lsum([x + tables.pricers[model].adv(name, w + more) for name, w, x in found])


def cells(row, more=0):
    out = [[plateau(d, m, row.get("counts", {}), more) for m in MODELS[o]] if (d := entry(row, o)) else [] for o in MODELS]
    return out[0] + out[1]


def show(label, name, oracle, on=None, **counts):
    row = next(r for r in tables.ROWS if r["name"] == name)
    d = entry(row, oracle)
    assert set(counts) <= set(d["counts"])
    counts = {**row.get("counts", {}), **counts}
    models = ("q64",) if on else MODELS[oracle]
    print("   %s: %.1f gates | %s" % (label, items(d, models[0], counts)[0][1], signed(plateau(d, m, counts, on=on) for m in models)))


print("1. Line of the table | instance, log2 of the gates, loss in bits | log2 of the plateau in gates; at depth 2^40; at depth 2^64")
rows = [r for r in tables.ROWS if entry(r, "ROM") and entry(r, "ROM").get("fixed_work")]
for r in rows:
    work = ", ".join("%s %.1f %.1f" % x for x in items(entry(r, "ROM"), "gates", r.get("counts", {})))
    print("   %s | %s | %s" % (title(r).replace(", without the honest parties' work", "").replace("$", ""), work, signed(cells(r))))
text = open(os.path.join(tables.HERE, "tables.out"), encoding="utf-8").read().split("### Fixed\n\n")[1].split("\n\n")[0].split("\n")[2:]
line = lambda r, more: "| " + " | ".join([title(r)] + ([tables.power(x) for x in cells(r, more)] + ["", ""])[:3]) + " |"
met = [sum((Counter(text) & Counter(line(r, more) for r in rows)).values()) for more in (0, 2)]
print("check: %d of the %d lines of tables.out are met; control, with two more bits of work: %d" % (met[0], len(text), met[1]))
assert met == [len(text), 0] and len(rows) == len(text)

print("2. The gates on the key, spent on quantum calls against SelfTargetMSIS at depth 2^64")
for name, on in (("Pingo, on a ramp", 65), ("Pingo, on stock pieces", 65), ("Glaze", 65), ("Glaze, proofs at 228 bits", 65)):
    show(name, name, "QROM", "stmsis-%d" % on)

print("3. Other counts. Gates on the key | plateau in gates, or at the depths 2^40; 2^64")
show("one sample, 2^10 set-ups and stores", "Glaze with commitments by one sample", "ROM", Rs=10, ns=10)
show("one sample, wide level, 2^10 set-ups and stores", "Glaze with commitments by one sample, wide level", "QROM", Rs=10, ns=10)
show("Glaze, with the hash calls of honest parties", "Glaze", "QROM", allcalls=1)
show("   the same on SelfTargetMSIS at depth 2^64", "Glaze", "QROM", "stmsis-65", allcalls=1)

print("4. The test on digits, for one run and one corrupt prover (proofs/glaze-lasting-samples.md, sections 1, 2 and 6)")
proofs, places, columns, digits, lanes = 64, 557 + 20, 20, 2048, 5  # a task names at most 64 groups, one for each call (proofs/glaze-lasting-pool.md)
product = lambda a, b: 6 * a * b  # an AND and a full adder of five gates for each pair of bits
key = product(11, 176) + product(45, 45) + product(44, 132) + lanes * 3 * product(44, 44)  # digit times sample, quotient by Q (132 bits), lanes modulo P (44 bits)
print("   2^%.1f keys at 2^%.1f gates each: 2^%.1f gates, beside the 2^49 of the entries" % (
    log2(proofs * places * columns * digits), log2(key), log2(proofs * places * columns * digits * key)))

print("5. Forms on ML-DSA-65's verifier with no line in the table, on the loop of their base. log2 of the attempts | instance, loss | plateau in gates")
LOOPS = ((18, "proofs/glaze-calls.md, the theorem", ("Glaze, no dealer", "Glaze with more signers")),
         (25, "proofs/pingo.md, the theorem", ("Late-binding Pingo", "Pingo with helpers online, on a ramp", "Pingo on teams",
                                               "Pingo on pairs and a triangle", "Dealt Pingo")),
         (23, "2^20 trials on eight values, proofs/glaze-committees.md, Theorem 1", ("Ogive, three signers, stock pieces", "Ogive, three signers, Gaussian pieces")))
for loop, source, names in LOOPS:
    print("   2^%d calls for each attempt (%s)" % (loop, source))
    for r in (next(r for r in tables.ROWS if r["name"] == name) for name in names):
        d, p = entry(r, "ROM"), tables.pricers["gates"]
        env, t = p.env(d, None, r.get("counts", {})), d["terms"][0]
        tries, loss = env.get("Qa", env.get("Q")), mg.total(t.get("loss"), env) + mg.total(t.get("loss_in"), env)
        print("      %s: %.1f | %s %.1f | %.1f" % (r["name"].replace("$", ""), tries, t["instance"], loss, loss + p.adv(t["instance"], tries + loop + p.m.hash_cost)))

print("6. The solvers of Lean's bounds for Pingo at 2^72 attempts, with the loop for the tilted draw (lean/Pingo/Statement/Looped.lean)")
print("   T of N, active | depth | as written: log2 of matrices, products, gates; plateau in gates | with a test on the shifts first: matrices; plateau")
# A trial forms one matrix for each of j <= f cheaters, and an attempt takes at most 2^k + 1 trials in the mean. The same draw results if a trial
# first bounds each upper end by its shell, as `most` does for the last shell, and forms matrices only if the total v passes at these bounds.
# With K < 0 such trials number at most E 2^((n + digits + bounds - v0)/256) in an attempt, where E 2^(n/256) = 1 and the digits stay under 256.
# With K >= nE they number 2^-nE. The expansion of strings, the honest totals and the matrices of the kept trial are left out.
lean = lambda name: open(os.path.join(tables.HERE, "../../../lean/Pingo", name), encoding="utf-8").read()
numbers = lambda text: [eval(x.strip().replace("^", "**")) for x in text.split(",")]
listed = lambda name, head: numbers(re.search(re.escape(head) + r".*?\[([\d\s,*^]+)\]", lean(name), re.S).group(1))
ROWS = [(key, *numbers(rest)) for key, rest in re.findall(r"⟨\.(\w+), ([\d, ]+)⟩", lean("Coin/Statement/Rows.lean"))]
depths = listed("Statement/Looped.lean", "def depths")
start, ends = listed("Scores/Statement/Shells.lean", "def start") + [0], listed("Scores/Statement/Shells.lean", "def ends")
assert len(ROWS) == len(depths) == len(ends) == len(start) - 1 == 16
products = log2(sum(2 * (257 - t) for j in range(257) for t in range(j + 1)))  # column j passes the reflections j to 0 (Squares/Statement/Programs.lean)
each = log2(product(28, 41))
calls = log2(15 / 14) + 96  # Statement/Solvers.lean
# Calls/Statement.lean; on a covering no claim bounds R, and its line leaves this factor out
ENDS = {"ramp": ("mlwe-cont-glaze", 0.732 + log2(1.131)), "stock": ("mlwe-65", 0.732 + log2(1.35)), "covering": ("mlwe-65", 0.732)}
unit = log(2) / 256


def direct(j, h, B, v0, k, most):
    """The mean number of trials with K < 0 that pass the test, with normal tails for the honest total, the digits at 128 and no rounding."""
    law = {0: 1.0}
    for _ in range(j):
        step = Counter()
        for s, x in law.items():
            for l in range(16):
                step[s + most(ends[l])] += x * (start[l] - start[l + 1]) / 2**32
        law = step
    tail = lambda v: erfc((v * unit + h * B * B / 2) / (B * sqrt(2 * h))) / 2
    return sum(x * 2 ** (-K - 1) * tail(v0 - s - 256 * K - 128) for s, x in law.items() for K in range(-k, 0))


p = tables.pricers["gates"]
found, robust, gaps = {}, [], []
for (key, T, N, f, active, _, _, _, _, nE, Bt, v0, _, _, half, theta, _), k in zip(ROWS, depths):
    if key in ENDS:
        most = lambda end: (theta + 2**32 - half + end * Bt * (2**13 + 8) * (2**24 + 504)) // 2**63
        moment = sum((start[l] - start[l + 1]) / 2**32 * 2 ** (most(ends[l]) / 256) for l in range(16))
        B = Bt * unit / 2**14
        deep = lambda k: all(sqrt(125 * h) * B + h * (B * B / 2 + 1.001 * unit) <= (v0 - (active - h) * most(ends[15]) + 256 * k) * unit
                             for h in range(active - f, active + 1))
        assert deep(k) and not deep(k - 1)
        gaps.append(log2(2 * moment**f * 2 ** (-v0 / 256) / direct(f, active - f, B, v0, k, most)))
        written = 72 + log2(f * (2**k + 1))
        tested = 72 + log2(max(j * (2 * moment**j * 2 ** (-v0 / 256) + 2**-nE) for j in range(1, f + 1)))
        level = lambda matrices: ENDS[key][1] + p.adv(ENDS[key][0], mg.lsum([calls + p.m.hash_cost, matrices + products + each]))
        found[key, T, N, active] = (level(-500), level(written), level(tested))
        if key == "ramp" and (T, N, active) in ((7, 10, 7), (13, 19, 13), (17, 25, 17)):  # Robust/Statement/Design.lean: 2^96 calls, 0.4 bit
            robust.append("%d of %d %s" % (T, N, signed(0.4 + p.adv(ENDS[key][0], mg.lsum([96 + p.m.hash_cost, x + products + each])) for x in (written, tested))))
        print("   %s, %d of %d, %d | %d | %.1f, %.1f, %.1f; %.1f | %.1f; %.1f" % (
            key, T, N, active, k, written, written + products, written + products + each, level(written), tested, level(tested)))
print("   robust form, plateau as written; with the test: " + ", ".join(robust))
print("   a matrix: 2^%.1f products of 28 by 41 bits at 2^%.1f gates; the calls of the solver: 2^%.1f gates" % (products, each, calls + p.m.hash_cost))
table = {key: cells(next(r for r in rows if title(r).startswith("Pingo on " + name)))[0] for key, name in (("ramp", "a ramp"), ("stock", "stock"), ("covering", "stock"))}
print("check: at 17 of 25 the loop lifts the plateau %.1f bits over the table's line, or %.1f with the test; control, with no loop: within %.1f" % (
    found["ramp", 17, 25, 17][1] - table["ramp"], found["ramp", 17, 25, 17][2] - table["ramp"], max(abs(x[0] - table[r[0]]) for r, x in found.items())))
print("check: the listed depths are the least that serve; the bound by moments lies %.1f to %.1f bits over a direct sum" % (min(gaps), max(gaps)))
assert 0 < min(gaps) and max(gaps) < 3
assert found["ramp", 17, 25, 17][2] > table["ramp"] + 1 and all(abs(x[0] - table[r[0]]) < 1 and x[2] <= x[1] for r, x in found.items())
