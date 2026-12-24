#!/usr/bin/env python3
"""Figures in the text of security/margins.md that no table prints.
Run: python3 margins.py   (from code/calc/terms; standard library only; under a minute)

Levels and margins come from the programs of ../margins on the stored prices of ../margins/_data/prices.json. No instance is priced here.
Each line gives the computed values, then the figures of the page, which they must meet to the digits shown. Logarithms are base 2.
Controls: the unchanged models give the cells of tables.out, and a planted change is refused.
"""
import importlib
import os
import re
import sys
from math import comb, log2
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
mg, tables = (importlib.import_module(m) for m in ("_margins", "tables"))
read = lambda *path: open(os.path.join(HERE, "..", *path), encoding="utf-8").read()
failed = []


def show(label, ours, page, within=0.0501, digits=2):
    ok = all(abs(x - y) <= within for x, y in zip(ours, page)) and len(ours) == len(page)
    print("%s %s: %s | page %s" % ("ok  " if ok else "FAIL", label, ", ".join("%.*f" % (digits, x) for x in ours), ", ".join("%g" % y for y in page)))
    failed.extend([] if ok else [label])


def holds(label, ok):
    print("%s %s" % ("ok  " if ok else "FAIL", label))
    failed.extend([] if ok else [label])


class OneOracle(mg.Pricer):
    """SelfTargetMSIS with the terms of Lemma 10 in proofs/ladder-lemmas.md, at one call of the hash for each query."""
    TERMS = {6: (384, 400), 8: (512, 331)}

    def lattice(self, inst, w, self_target):
        a, q = super().lattice(inst, w, self_target), w - self.m.hash_cost
        return mg.lsum([a, 2 * q - self.TERMS[inst["rows"]][0], q - self.TERMS[inst["rows"]][1]]) if self_target else a


stored = tables.pricers
sieve = {m: mg.Pricer(tables.instances, tables.designs, mg.Model(tables.PRICES["estimator-default"], 21, 19, maxdepth=d)) for m, d in (("q40", 40), ("q64", 64))}
lemma = OneOracle(tables.instances, tables.designs, tables.models["gates"])
base = lambda p: mg.yardstick(p, False)


def margin(p, row, oracle):
    d = tables.main_entry(row, oracle)
    return p.level(d, row.get("counts", {}))[0] - mg.yardstick(p, mg.is_strong(d))


def moved(job):
    """The margin of a row under the stored model and under the changed one."""
    row, oracle = job
    old, new = (stored["q40"], sieve["q40"]) if oracle == "QROM" else (stored["gates"], lemma)
    return row["name"], margin(old, row, oracle), margin(new, row, oracle)


def message(name, parties=25, bits=2**12):
    """log2 of the steps for one short message in the solver for MLWE, from places 32 to 44 of the file at the caps of its Priced for g = 2^13."""
    text = read("..", "..", "lean", "MoulinMajority", "Counted", name).split("def place")[1].split("| _")[0]
    c = {int(j): eval(row.replace("^", "**"))[1] for j, row in re.findall(r"\| (\d+) => (\[.*\])", text)}
    prices = {32: 1, 33: 2**20, 34: 2**12, 35: 2**24, 36: 2**13, 37: 2**24, 40: bits, 41: 2**13 * (bits // 1088 + 1), 43: parties, 44: 2**24}
    return log2(sum(c.get(j, 0) * y for j, y in prices.items()))


if __name__ == "__main__":
    signers, variants = tables.rows("signers"), tables.rows("variants")
    glaze = next(r for r in variants if r["name"] == "Glaze")
    with Pool() as pool:
        quantum = pool.map(moved, [(r, "QROM") for r in signers + [glaze] if "quantum" in r], 1)
        classical = pool.map(moved, [(r, "ROM") for r in signers + variants], 1)
    pick = lambda found, name: list(next(x for x in found if x[0] == name)[1:])
    rest = lambda found, names: max(abs(b - a) for n, a, b in found if n not in names)
    g, core = stored["gates"], stored["core"]

    print("1. The step to the published SelfTargetMSIS (security/margins.md, Conventions; Lemma 10 of proofs/ladder-lemmas.md)")
    show("queries that the levels at depth 2^64 and 2^40 buy, at 2^21 gates", [base(stored[m]) - 21 for m in ("q64", "q40")], [169, 171], 0.5)
    show("level of Q_h^2 2^-384 in gates, and the price", [384 / 2 + 18, g.price("stmsis-65")], [210.0, 211.5])
    show("cap on margins, stored and charged", [p.price("stmsis-65") - base(p) for p in (g, lemma)], [7.7, 6.0])
    nilas = next(r["name"] for r in variants if r["name"].startswith("Nilas") and "ML-DSA-87" in r["name"])
    show(nilas + ", stored and charged", pick(classical, nilas), [3.1, 2.8])
    holds("the standard key and the other rows of Tables 5 and 8 move by under 0.1 bit", abs(base(lemma) - base(g)) < 0.1 and rest(classical, [nilas]) < 0.1)

    print("2. The lattice prices of Gates in the quantum models (security/margins.md, Five cost models)")
    show("level of ML-DSA-65 at depth 2^40 and 2^64", [base(sieve["q40"]), base(sieve["q64"])], [203.8, 190.3], digits=1)
    for name, page in (("mlkem-1024", [52.4, 41.2]), ("collision-384", [4.7, -7.3])):
        show("reserve of %s at depth 2^40, stored and changed" % name, [p["q40"].price(name) - base(p["q40"]) for p in (stored, sieve)], page)
    named = {"Nilas, at its own widths": [-4.7, -13.7], "Nunatak, masks at their own width": [-3.2, -0.1], "Glaze": [-25.2, -37.1]}
    for name, page in named.items():
        show(name + " at depth 2^40, stored and changed", pick(quantum, name), page)
    holds("the other rows of Table 7 move by under 0.1 bit", rest(quantum, named) < 0.1)

    print("3. The failure term of ML-KEM-1024 (security/margins.md, Reserves): q delta and 16 q^2 delta, ePrint 2021/1351, at delta = 2^-174.8, FIPS 203")
    level = {m: 174.8 + stored[m].m.hash_cost for m in ("core", "rough", "gates")}
    show("classical level in Core and Gates, and its distance under ML-DSA-65", [level["core"], level["gates"], base(core) - level["core"], base(g) - level["gates"]], [174.8, 192.8, 6.2, 11.0])
    void = (174.8 - 4) / 2
    show("queries at which the quantum term reaches 1", [void], [85.4])
    level.update(q40=void + 21, q64=void + 21)
    holds("the term lies under the level of ML-DSA-65 in all five models", all(level[m] < base(stored[m]) for m in stored))

    print("4. The counted reductions (security/margins.md, under Table 12): steps, factors and losses of ../margins/_counted.json, 72 gates a step")
    counted, step = {c["name"]: c for c in tables.COUNTED}, log2(72)
    own, rime, plain, ident, gyre = (counted[n] for n in ("ML-DSA-65, its own proof", "Rime", "Majority Moulin, plain, packed or helped",
                                                          "Majority Moulin, with identification", "the same, masks on MLWE-65"))
    price, low = g.price("mlwe-65"), stored["q40"].m.price(tables.instances["mlwe-65"])
    show("rise of a plateau at the price with a quantum sieve", [price - low], [12], 0.5)
    holds("Gyre's masks on MLWE-65: the plateau of 2^%.1f passes 1" % (top := gyre["loss"] + gyre["steps"] + step - low), top > 0)
    mean = float(re.search(r"2\^(\S+) in the mean", read("methods", "counted_factors.out"))[1]) + gyre["loss"] - 64  # for 2^64 attempts there
    show("the same at the mean count of steps", [gyre["loss"] + mean + step - low], [-15], 0.5)
    show("work t_B / r_H for Rime, majority Moulin and with identification", [c["steps"] + step - log2(c["r"]) for c in (rime, plain, ident)], [120, 129, 138], 0.5)
    steps = [own["steps"] - 64, message("ForgeryNumbers.lean"), message("CombinedNumbers.lean")]
    print("     steps for one request, or one message of 2^12 bits among 25 parties (lean/MoulinMajority/Counted): %.1f, %.1f, %.1f" % tuple(steps))
    show("work over bound at one hash call each: standard key, majority Moulin, with identification",
         [18 + price - c["loss"] - step - s for c, s in zip((own, plain, ident), steps)], [176, 162, 154], 0.5)

    print("5. The finite draws on a lasting engine key (security/margins.md, under Table 13), from Work in section 4 of proofs/glaze-lasting-pool.md:")
    print("     under 2^20.2 draws (late) and 2^16.9 (main) in a run, 52 weights a draw, 2^27 gates a weight, 2^64 runs")
    draws = {late: 64 + n + log2(52) + 27 for late, n in ((1, 20.2), (0, 16.9))}
    show("gates, late and main", [draws[1], draws[0]], [117, 114], 0.5)
    lines = []
    for tail in ("late check", "main form", "late check, ML-DSA-65"):
        row = next(r for r in variants if r["name"] == "Glaze on a lasting engine key, " + tail)
        d, work = tables.main_entry(row, "ROM"), draws[row["counts"]["late"]]
        env = g.env(d, None, row["counts"])
        key = [mg.total(t["loss"], env) + g.adv(t["instance"], mg.lsum([work, mg.ev(t["work"], env) + 18])) for t in d["fixed_work"]]
        lasting = [mg.total(t["loss"], env) + g.adv(t["instance"], work) for t in d["terms"] if "-lasting-" in t["instance"]]
        lines.append(mg.lsum(key + lasting))
    print("     plateaus on the signing key and the lasting key together: %.1f, %.1f, %.1f" % tuple(lines))
    show("rounded up as in the table", [-int(0.05 - x) for x in lines], [-100, -107, -87], 0, 0)

    print("6. Single terms")
    show("N Q_v^2 2^-257 at 25 keys and 2^64 signatures (security/margins.md, notes on Table 9)", [log2(25) + 128 - 257], [-124], 0.5)
    found = re.search(r"2\^64 \|.*\| (\S+)$", read("variants", "glaze_quantum_terms.out").split("\n6. ")[1], re.M)
    show("the search among challenges at 2^64 layers reaches 1 (ideas/across/margins.md; part 6 of ../variants/glaze_quantum_terms.out)", [128 - float(found[1])], [161], 0.5)
    show("Nunatak in three messages: 3 terms at 6.57 attempts less 1 at 9.41 (security/margins-games.md; proofs/nunatak-rate.md)", [log2(3 * 6.57 / 9.41)], [1.1])
    show("Glaze at 7 of 10 with no corrupt party: C(10, 2) / C(4, 2) (security/margins-notes.md; Corollary 3 of proofs/glaze-strong.md)", [log2(comb(10, 2) / comb(4, 2))], [2.9])

    cells = [float(x.replace("\u2212", "-")) for x in re.search(r"^\| ML-KEM-1024 \|(.*)\|$", read("margins", "tables.out"), re.M)[1].split("|")]
    holds("control: the stored models give the reserves of ML-KEM-1024 in tables.out", all(abs(p.price("mlkem-1024") - base(p) - x) < 0.0501 for p, x in zip(stored.values(), cells)) and len(cells) == len(stored))
    holds("control: the changed model misses the cell at depth 2^40", abs(sieve["q40"].price("mlkem-1024") - base(sieve["q40"]) - cells[3]) > 1)
    print("all checks hold" if not failed else "a check failed")
    sys.exit(bool(failed))
