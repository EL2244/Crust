#!/usr/bin/env python3
"""Sums and comparisons in proofs/glaze-lasting-pool.md (sections 4 and 8) and ideas/test-hidden/glaze-lasting-pool.md that rest on lasting_pool_rows.py and lasting_late_prices.py.
Run: python3 lasting_pool_sums.py   (from code/calc/variants; needs numpy, scipy and mpmath; some seconds)

Parts 1 to 3 take phi, the losses of a run and the chance of known columns from the conditions of lasting_pool_rows.py,
and the price of a store in the factor eta' of Theorem Q1 from _lasting_setup.py.
Parts 4 to 7 are counts of bytes on row 142 by the functions of lasting_late_prices.py, in kB sent by one party. Logarithms are base 2.
Controls: a third group, or 2^10 stores, take a run past its bound, fewer lanes miss the level,
and the counts return stored cells of lasting_late_prices.out and any_set_rivals.out.
"""
import re
import sys
from math import log, log2
from pathlib import Path

import _lasting_late as late
import _lasting_pool as engine
import _lasting_setup as setup
import glaze_tossed_sizes as tossed
import lasting_late_prices as L
import lasting_pool_rows as rows
from lasting_setup_costs import FORMS

ok = []
def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text)


P, QA, RUNS = engine.P, 72, 64      # the caps on attempts and on runs, as log2: Counts in proofs/glaze.md, and Theorem 5
found = {name: {what: float(v) for what, v, _, _ in rows.figures(name, r)} for name, r in engine.ROWS.items()}
worst = lambda what, names=tuple(found): max(found[n][what] for n in names)
one, cap = worst("phi at 17 of 25, one set-up"), worst("phi at 17 of 25, 2^10 set-ups")
group = float(P) ** -3
iota = dict(zip(("final", "late 256", "late 1024"), (2 ** setup.conditions(f)["iota"] for _, f in FORMS)))
# eta' = eta_T eta in bits: the engine's eta (Lemma C of proofs/glaze.md), the stores and the masks of set-ups (Lemma T), and the sessions (Theorem 5)
factor = lambda name, stores: (2.0 ** (RUNS - 75.78) + stores * iota[name] + 2.0 ** (setup.STARTS - 82) + 2.0 ** (RUNS - 78)) / log(2)

print("1. A run at 17 of 25, with phi %.2f after one set-up and %.2f at the cap of 2^10: form | the term of Theorem 5 after one set-up; at the cap | times eta' on one store; on 2^10 stores" % (one, cap))
run = {}
for name, row, groups in (("main", "final", 0), ("late, plain proof", "late 256", 0), ("late, tossed proof, two groups", "late 256", 2), ("late, tossed proof, three groups", "late 256", 3)):
    term = 2 ** found[row]["log2 of a run's losses over phi"] + groups * group
    run[name] = [log2(one * term), log2(cap * term), log2(cap * term) + factor(row, 1), log2(cap * term) + factor(row, 2 ** setup.STARTS)]
    print("   %s | %.2f; %.2f | %.2f; %.2f" % (name, *run[name]))
print("   a group on three tossed lanes adds 2^%.2f at the cap; eta' costs %.4f and %.4f bit on one store of the main and the late form, and %.2f and %.2f on 2^10" % (
    log2(cap * group), *[factor(x, s) for s in (1, 2 ** setup.STARTS) for x in ("final", "late 256")]))
plain, two = [run["main"], run["late, plain proof"]], run["late, tossed proof, two groups"]
check(max(x[2] for x in plain) < -128 and two[2] < -127, "on one store, with up to 2^10 set-ups started, a run errs with under 2^-128, and with under 2^-127 on tossed lanes with two groups")
check(run["late, tossed proof, three groups"][2] > -127 and run["main"][3] > -128 and two[3] > -127, "control: a third group passes 2^-127, and on 2^10 stores the first bound fails in the main form and the second in the late one")

print("2. Lost marks at 17 of 25: marks | phi after one set-up, for so many in all at a verifier | nine known columns after one set-up; at the cap")
known = {0: worst("log2 of d + 1 known columns, 144 pairs, 2^10 set-ups") - 10, 8: worst("the same at one set-up and 8 lost marks")}
for lost, whole in ((0, one), (8, worst("phi at 17 of 25, one set-up, 8 lost marks"))):
    print("   %d | %.2f | %.2f; %.2f" % (lost, whole, known[lost], known[lost] + 10))

print("3. Lanes: weights tossed once for a pool, over 2^72 attempts | tossed lanes of Check at the cap on set-ups, over 2^64 runs, before eta'")
lane = log2(2 / (P - 1))
print("   a lane %.2f; three %.2f, over all attempts %.2f; four %.2f, over all attempts %.2f | three lanes, two groups %.2f; 64 groups %.2f" % (
    lane, 3 * lane, QA + 3 * lane, 4 * lane, QA + 4 * lane, *[RUNS + log2(g * cap * group) for g in (2, 64)]))
check(QA + 4 * lane < -64 < QA + 3 * lane and RUNS + log2(2 * cap) - 2 * log2(P) > -30, "four lanes tossed once stay under 2^-64; control, three do not, and two lanes of Check pass 2^-30")

kb = lambda x: x[0][0] / 1e3
cell = lambda form, tree, **k: L.best(142, form, merged=True, trees=(tree,), rows=("late 256",), **k)
stored = Path(__file__).with_name("lasting_late_prices.out").read_text()
print("4. The late form against the main one, early order and merged block: tree | main | late | kB and rounds saved")
pairs = [(cell("early", t), cell("late", t)) for t in (False, True)]
for t, (a, b) in zip(("no", "yes"), pairs):
    print("   %s | %.1f (%.1f) | %.1f (%.1f) | %.1f; %.1f" % (t, kb(a), a[4], kb(b), b[4], kb(a) - kb(b), a[4] - b[4]))
line = re.search(r"^11\..*?^142 \| [^|]*\| (\d+);[^|]*\| (\d+);[^|]*\| (\d+);[^|]*\| (\d+);", stored, re.M | re.S)
check([round(kb(x)) for x in (pairs[0][0], pairs[1][0], pairs[0][1], pairs[1][1])] == list(map(int, line.groups())), "control: the four prices are those of part 11 of lasting_late_prices.out")

r, x = L.by[142], pairs[1][1]
own, _, _, _, calls = L.signing(142, False, True)
slots, opened, openings = late.shape("late", r.chain, r.comb, r.k, x[1], x[2], True)
part = {a: b / 1e3 for a, b, _ in engine.fields(r.signers, slots, opened, openings, x[5], 10 * x[2])}
made = part["samples"] + part["products"] + part["openings"]
eps = calls * 5.5 * late.call_openings(r.chain, r.comb, True) / 1e3
tests = part["corrections"] + part["tosses"] + part["projections"] + part["early test"] + calls * L.call_of(r, False, True, x[5])[0] / 1e3
bare = {a: b / 1e3 for a, b, _ in engine.fields(r.signers, *late.shape("late", r.chain, r.comb, r.k, x[1], 0, True), x[5])}
print("5. The late form with the tree, %.1f kB by field: signing %.1f; samples, squares and openings of the pool %.1f, of which %.1f serve the spare slots of Check;" % (
    kb(x), own[0] / 1e3, made, made - bare["samples"] - bare["products"] - bare["openings"]), "the tests %.1f, of which %.1f are openings at a call; nonces and lists %.1f" % (tests, eps, kb(x) - own[0] / 1e3 - made - tests))
check(0 < kb(x) - own[0] / 1e3 - made - tests < 1, "the three parts leave under 1 kB")

print("6. Messages on one pool, with the key block; with the merged block: m | plain, main | plain, late | tossed, main | tossed, late")
pays = {}
for m in range(1, 8):
    got = [[min((y for f in forms for y in [L.best(142, f, m, toss=t, merged=g, trees=(False, True), rows=("late 256",))] if y), default=None) for g in (False, True)]
           for t in (False, True) for forms in (("main", "early"), ("late",))]
    pays[m] = [kb(b) < kb(a) for a, b in got]
    print("   %d | %s" % (m, " | ".join("%.1f; %.1f" % (kb(a), kb(b)) for a, b in got)))
last = [max(m for m in pays if pays[m][j]) for j in range(4)]
print("   the merged block sends less up to %d and %d messages under the plain proof, and up to %d and %d under the tossed one" % tuple(last))
check(all(pays[m][j] == (m <= last[j]) for m in pays for j in range(4)) and max(last) < 7, "control: past these counts the key block sends less, in each column")

print("7. Pools on session keys: messages | plain | tossed | kB saved")
least = lambda m, t: min(L.on_squares(142, m, t, tree=tree)[0][0] for tree in (False, True)) / 1e3
full = [L.price(r, k=r.k)["sent"], tossed.tossed_price(r, L.TOSSED)["sent"]]
prices = [[least(10, t) for t in (False, True)], [least(100, t) for t in (False, True)], full]
for name, (a, b) in zip(("10", "100", "a full pool"), prices):
    print("   %s | %.2f | %.2f | %.1f" % (name, a, b, a - b))
rivals = Path(__file__).with_name("any_set_rivals.out").read_text()
cells = re.search(r"pool of squares, as built \|[^|]*\| [^,]*, (\d+);[^,]*, (\d+);", rivals).groups() + re.search(r"row 142 (\d+);", rivals).groups()
check([round(a) for a, _ in prices] == list(map(int, cells)) != [round(b) for _, b in prices], "control: the plain prices are the stored %s, %s and %s of any_set_rivals.out, and the tossed ones are not" % cells)
print("all checks hold" if all(ok) else "A CHECK FAILS")
sys.exit(0 if all(ok) else 1)
