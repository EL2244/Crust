"""Bytes and rounds of Rime in turns, beside its rivals in one model of sessions.

Run: python3 rime_turns_costs.py   (--controls lengthens every shift by a tenth, and each check must then fail)
A worker pays Rime's session with accept bits first. An approver sends 32 bytes to each worker, once for a message.
Rounds count from the message on, and spare commitments wait for the repeats of failed sessions.
Rows marked est. come from a first-order model, in which ln M follows the typical length of the shift by a fit to Rime's rows.
"""
import importlib
import re
import sys
from math import comb, exp, log2, sqrt
from pathlib import Path

import numpy as np

import _ramp
from _all_live import FIT, PRINTED
from _few import ROUNDING, _fit, at_rounds, points, session, widths
from _ramp_rows import ATTEMPTS
from _rime_turns import FAMILIES, GAUSS_ROWS, ROWS, all_sets, combining, shares

sys.path.insert(0, str(Path(__file__).absolute().parents[1] / "atlas"))
rest, row = importlib.import_module("_rests").rest, importlib.import_module("_table").row
STRETCH, ROUNDS, failed, count = 1.1 if "--controls" in sys.argv else 1, (3.3, 3.5, 4, 5, 6, 8), [], 0
energy = lambda v1, v2: 49 * (1280 * v1 / 32 + 1536 * v2)
STOCK, GAUSS, KEPT, HARD = energy(20 / 3, 20 / 3), energy(54.7, 2.23), energy(51.47, 2.165), energy(7.04**2, 1.403**2)
SLOPE = {3: 6.625, 4: 6.0, 5: 5.625, 6: 5.4, 7: 5.1875, 8: 5.05, 9: 4.9375}  # certified at 4, 5, 7, 9 (3: the all-live signer), interpolated between


def check(name, value, printed, within):
    global count
    count += 1
    ok = abs(value / printed - 1) <= within
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {value:.2f}, printed {printed}")
    failed.extend([] if ok else [name])


def printed(name, t, n):
    r = row(name, t, n)
    return r.M**(-t * STRETCH), r.c if name != "MASKED_65" else combining(t, r.V)[1], r.K


def fitted(rows, name):
    active, d, _ = shares(FAMILIES[name])
    t = len(active[0])
    return exp(-t * STRETCH * rows[name][2] / (64 * d * d * rows[name][1])), combining(t, rows[name][1])[1], rows[name][0]


ON_STOCK, ON_GAUSS = lambda nu: nu * (8.9 + 17 * nu), lambda nu: nu * (8.3 + 27 * nu)


def model(tests, m, size, ratio, roundings=None, cell=ROUNDING, narrow=False):
    """(p, c) at the widths with the fewest bytes in a rough count. narrow: hints at the ramp's filter 1,250 (_ramp.py) and not at Rime's 2,048."""
    curve = _fit.hint_curve(65)[0]
    fits = lambda hid, c: (c + _fit.MARGIN) / curve(hid) / (1 + exp(-np.polyval(_ramp.FIT, hid / 1e4))) - _fit.MARGIN if narrow else c
    found = [(exp(-tests * ratio(STRETCH * sqrt(m * size / v))), fits(hid, c)) for hid, v, c in widths(tests, roundings or tests, cell)]
    return min(found, key=lambda x: (2.4 / x[0] + 4) / x[1])


def ramp(t, n, f, least=4):
    """(p, c, kB of cells) for t signers of a ramp key: a matched table from 'least' honest signers on, else Rime's test."""
    m, fine = rest(t, t, n, f, [s for s in (2, 3) if s < n - t + 1]), t > 10
    cap = 1.24 + 0.0056 * (log2(n * comb(n - 1, t - 1)) - 9.7)  # the table's B over the typical shift, by the number of rests
    cap = 1.26 if t - f == 3 else cap  # as on the all-live signer's row for three honest signers
    ratio = (lambda nu: cap * SLOPE[min(t - f, 9)] * nu) if t - f >= least else lambda nu: 9.7 * nu
    return (*model(t, m, HARD, ratio, cell=ROUNDING / (4 if fine else 1), narrow=True), 2.112 if fine else 1.92)


worker = lambda p, c, cells=1.92, response=3.68, fixed=0.178, cap=None: [x for x in points(p, c, cells, response, fixed) if x[2] <= (cap or x[2])]
line = lambda pts, load=1, more=0: " | ".join("-" if (x := at_rounds(pts, r)) is None else f"{load * x + more:.1f}" for r in ROUNDS)


def received(p, c, t, rounds=4):
    """kB that a worker receives under the cheapest single schedule within this many rounds, and that schedule."""
    r, kb, K, want = min((x for x in worker(p, c) if x[0] <= rounds), key=lambda x: x[1])
    return session(K, p, c, 1.92, 0.065 / want, 0.291 + 0.112 * t, want=want)[1], K, want, r, kb


def show(name, T, f, load, pc):
    t, pts = f + 1, worker(*pc[:2], cap=(pc + (None,))[2])
    down, K, want, r, kb = received(*pc[:2], t)
    print(f"{name} | {1 / (pc[0] * pc[1]):.1f} | {load:.2f} | {line(pts, load, (1 - load) * 0.032 * t)} | "
          f"{at_rounds(pts, 4):.1f} | {t * at_rounds(pts, 4) + (T - t) * 0.032 * t:.0f} | {load * down:.1f} | "
          f"K {K}, {want}: {r:.2f}, {load * kb + (1 - load) * 0.032 * t:.1f}, {session(K, *pc[:2], 0, 0, 1, want=want)[1]:.2f}")


print("1. Checks against printed figures")
check("Rime 2 of 5, K = 3, kB (atlas/joint-test-majority.out)", session(3, *printed("STOCK_65", 2, 5)[:2], 1.92, 3.68, 0.177)[1], 15.1, 0.01)
check("Rime 3 of 5, K = 28, kB", session(28, *printed("STOCK_65", 3, 5)[:2], 1.92, 3.68, 0.180)[1], 71.2, 0.01)
check("Rime 3 of 5, K = 28, rounds with one more for each repeat (rime/bytes.out)", sum(session(28, *printed("STOCK_65", 3, 5)[:2], 0, 0, 1)) - 1, 3.48, 0.01)
tries = lambda pc: 1 / (pc[0] * pc[1])
for t, n, m, value in ((2, 5, 1.75, 3.76), (3, 3, 1, 6.0), (3, 5, 19 / 9, 13.95)):
    check(f"model, stock {t} of {n}, attempts", tries(model(t, m, STOCK, ON_STOCK)), value, 0.02)
for t, n, value in ((3, 5, 4.76), (4, 7, 12.5), (5, 9, 45.0)):
    check(f"model, estimates {t} of {n}, attempts", tries(model(t, rest(t, t, n, t - 1, (1, 2)), KEPT, ON_GAUSS)), value, 0.02)
for t, n, f in ((3, 5, 1), (7, 10, 3), (9, 13, 4), (13, 19, 6), (17, 25, 8)):
    check(f"model, ramp {t} of {n}, attempts" + ", within 3% on Rime's test" * (t == 3), tries(ramp(t, n, f)), ATTEMPTS[t], 0.03 if t == 3 else 0.02)
own = float(re.search(r"7 of 10, f = 3: share that fits [\d.]+; ([\d.]+)", (Path(__file__).absolute().parent / "rime_wider_own_test.out").read_text())[1])
check("model, ramp 7 of 10 on Rime's test (not fitted), attempts", tries(ramp(7, 10, 3, 99)), own, 0.05)

head = "attempts | load | kB of the busiest at " + ", ".join(map(str, ROUNDS)) + " rounds | a worker at 4 | all signers at 4 | received near 4 | one schedule: rounds, kB, sessions"
print("\n2. Turns on stock pieces (rung 2): setting, key | " + head)
est = lambda t, n: model(t, rest(t, t, n, t - 1, (1, 2)), KEPT, ON_GAUSS)
for kind, rows, name in (("stock", ROWS, "STOCK_65"), ("Gaussian", GAUSS_ROWS, "MASKED_65")):
    show("3 of 3, 1, Rime 2 of 3", 3, 1, 2 / 3, printed(name, 2, 3))
    show("3 of 5, 1, Rime 2 of 5", 3, 1, 2 / 3, printed(name, 2, 5))
    show("3 of 10, 1, Rime 2 of 10", 3, 1, 2 / 3, fitted(rows, "2 of 10"))
    show("3 of 10, 1, teams of two, worst set", 3, 1, 1, printed(name, 2, 5))
    show("3 of 25, 1, Rime 2 of 25", 3, 1, 2 / 3, fitted(rows, "2 of 25"))
    show("3 of 25, 1, teams of two, worst set", 3, 1, 1, fitted(rows, "2 of 13"))
    show("3 of 25, 1, teams of two, three teams present", 3, 1, 2 / 3, fitted(rows, "2 of 13"))
    show("4 of 5, 1, teams 2, 2, 1", 4, 1, 1 / 2, printed(name, 2, 3))
    show("5 of 5, 2, four blocks", 5, 2, 2 / 3, fitted(rows, "four blocks"))
    show("5 of 5, 2, Rime 3 of 5", 5, 2, 3 / 5, printed(name, 3, 5))
    show("5 of 7, 2, Fano plane", 5, 2, 3 / 5, fitted(rows, "Fano plane"))
    show("5 of 9, 2, affine plane", 5, 2, 3 / 5, fitted(rows, "affine plane"))
    show("7 of 10, 2, six blocks", 7, 2, 1 / 2, fitted(rows, "six blocks"))
    show("17 of 25, 2, Fano plane on seven teams", 17, 2, 3 / 17, fitted(rows, "Fano plane"))
    show("17 of 25, 3, affine space on eight teams", 17, 3, 1 / 4, fitted(rows, "affine space"))
    show("7 of 10, 3, teams of two, worst set", 7, 3, 1, printed(name, 4, 5))
    show("7 of 10, 3, teams of two, five teams present", 7, 3, 2 / 3, printed(name, 4, 5))
    if kind == "stock":
        print("\n3. Turns on Gaussian pieces (rung 3): the same columns")
print("\n4. Turns with share estimates (rung 3): the same columns")
show("5 of 5, 2, Rime 3 of 5, suite 7", 5, 2, 3 / 5, printed("ESTIMATES_65", 3, 5))
for T, n, f in ((3, 5, 1), (3, 10, 1), (3, 25, 1), (5, 7, 2), (5, 9, 2), (7, 10, 2), (7, 10, 3), (9, 13, 4)):
    show(f"{T} of {n}, {f}, Rime {f + 1} of {n}, est., m {rest(f + 1, f + 1, n, f, (1, 2)):.2f}", T, f, (f + 1) / T, est(f + 1, n))

print("   with estimates held by groups (rime-wider; a sketch), at the printed rates")
show("3 of 25, 1, Rime 2 of 25, groups of 16", 3, 1, 2 / 3, (1 / (3.5 * .94), .94))
show("5 of 9, 2, Rime 3 of 10, groups of 5", 5, 2, 3 / 5, (1.702**-3, 1.702**3 / 5.5))
show("7 of 10, 2, Rime 3 of 10, groups of 5", 7, 2, 3 / 7, (1.702**-3, 1.702**3 / 5.5))
print("   suite 7 on teams of two (no proof), worst set")
show("7 of 10, 3, Rime 4 of 5", 7, 3, 1, printed("ESTIMATES_65", 4, 5))
show("9 of 13, 4, Rime 5 of 7", 9, 4, 1, printed("ESTIMATES_65", 5, 7))
print("   shaped nonces on stock pieces (rime/shaped_rows.out; 80 bytes more for each co-worker; no proof with gates)")
for name, T, f, load, M, c in (("3 of 3, 1", 3, 1, 2 / 3, 1.619, .9358), ("3 of 5, 1", 3, 1, 2 / 3, 1.768, .9236), ("4 of 5, 1", 4, 1, 1 / 2, 1.619, .9358),
                               ("5 of 5, 2, Rime 3 of 5", 5, 2, 3 / 5, 2.113, .8585), ("7 of 10, 3, worst set", 7, 3, 1, 2.149, .7748)):
    print(f"{name} | {line(worker(M**-(f + 1), c, fixed=0.178 + 0.08 * f), load, (1 - load) * 0.032 * (f + 1))}")

print("\n5. Rivals: attempts | kB of a signer at the same rounds")
admitted = lambda t, *pc: [x for x in worker(*pc) if 2 * x[2] + 3 > t]  # sessions as long as the proofs of the ramp and of the all-live signer ask; calls of three or four attempts stay in, where their parties take two
for name, t, T, n, f in [("ramp", T, T, n, f) for T, n, f in ((3, 3, 1), (3, 5, 1), (3, 10, 1), (3, 25, 1), (4, 5, 1), (5, 5, 2), (5, 7, 2), (5, 9, 2), (7, 10, 2),
                                                                  (17, 25, 2), (17, 25, 3), (7, 10, 3), (9, 13, 4), (17, 25, 8))] + \
        [("ramp in turns", t, T, n, f) for t, T, n, f in ((4, 5, 7, 2), (5, 7, 10, 3), (6, 7, 10, 3), (8, 9, 13, 4), (6, 17, 25, 2), (7, 17, 25, 3), (9, 17, 25, 4), (16, 17, 25, 8))]:
    p, c, cells = ramp(t, n, f)
    print(f"{name}, {t} of {T} signers work, N {n}, {f} corrupt, est. | {1 / (p * c):.1f} | {line(admitted(t, p, c, cells), t / T, (1 - t / T) * 0.032 * t)}")
for T, n, f in ((4, 5, 1), (5, 5, 2), (5, 7, 2), (5, 9, 2)):
    p, c, cells = ramp(T, n, f, 3)
    print(f"ramp with a matched table for three honest signers, {T} of {n}, est. | {1 / (p * c):.1f} | {line(admitted(T, p, c, cells))}")
for T, n, pb, cells in ((7, 10, 6.0 * .0414, 1.92), (9, 13, 5.625 * .0415, 1.92), (17, 25, 4.9375 * .0427, 2.112)):
    a = ATTEMPTS[T]
    print(f"ramp, {T} of {n}, from its printed table | {a} | {line(admitted(T, exp(-T * pb), exp(T * pb) / a, cells))}")
print(f"ramp, 3 of 5, at its printed rate | 2.5 | {line(admitted(3, 1 / 2.4, .96))}")
for kind, T, n in (("stock", 3, 5), ("narrow", 5, 9)):
    a, c = PRINTED[kind, T][0], FIT[kind, T]
    print(f"all-live, {kind} pieces, {n} of {n}, {T - 1} corrupt | {a} | {line(admitted(n, 1 / (a * c), c))}")
for name, a in (("STOCK_65", 3.8), ("MASKED_65", 2.6)):
    print(f"Rime alone, 2 of 5, {name}, three attempts or more in a session as its proof asks | {a} | {line([x for x in worker(*printed(name, 2, 5)[:2]) if x[2] > 2])}")


print("\n   Two rounds after the message (Rime's suite 1 in turns, with spare commitments), kB of the busiest at 2.25 rounds, stock; Gaussian")
for name, T, f, load, pcs in (("3 of 3, 1", 3, 1, 2 / 3, (printed("STOCK_65", 2, 3), printed("MASKED_65", 2, 3))),
                              ("3 of 5, 1", 3, 1, 2 / 3, (printed("STOCK_65", 2, 5), printed("MASKED_65", 2, 5))),
                              ("4 of 5, 1", 4, 1, 1 / 2, (printed("STOCK_65", 2, 3), printed("MASKED_65", 2, 3))),
                              ("4 of 4, 1, two teams", 4, 1, 1 / 2, (printed("STOCK_65", 2, 2), printed("MASKED_65", 2, 2))),
                              ("9 of 9, 2, three teams", 9, 2, 1 / 3, (printed("STOCK_65", 3, 3), printed("MASKED_65", 3, 3))),
                              ("17 of 25, 2", 17, 2, 3 / 17, (fitted(ROWS, "Fano plane"), fitted(GAUSS_ROWS, "Fano plane")))):
    both = [load * (at_rounds(points(p, c, 1.92 + 3.68 * p**(1 / (f + 1)), 0, 0.178, release=0, most=K), 2.25) or 0) + (1 - load) * 0.032 * (f + 1)
            for p, c, K in pcs]
    print(f"{name} | {both[0]:.1f}; {both[1]:.1f}")

print("\n6. Other forms at 3 of 5 and 4 of 5, one corrupt, est.: attempts | kB of a signer")
for kind, size, ratio in (("stock", STOCK, ON_STOCK), ("Gaussian", GAUSS, ON_GAUSS)):
    for name, tests, m, part in (("one signer and one pair, roles in turns", 2, 2.125, 2 / 3), ("three pair tests, thirds", 3, 11 / 9, 2 / 3),
                                 ("three pair tests, coded halves", 3, 11 / 9, 1 / 2), ("4 of 5 as two pairs, key for 2 of 5", 2, 2.25, 1 / 2),
                                 ("4 of 5 as two pairs, teams 2, 2, 1", 2, 2, 1 / 2)):
        pc = model(tests, m, size, ratio, 2)
        print(f"{kind}, {name} | {tries(pc):.1f} | {line(worker(*pc, 1.92 * part, 3.68 * part, 0.34))}")


def late(M, c, form):
    """Schedules in which one of two workers keeps its cells back; kB for the mean of the two roles."""
    out = []
    for K in range(1, 40):
        for want in range(1, min(K, 4) + 1):
            joint = [comb(K, j) * M**(-2 * j) * (1 - M**-2)**(K - j) for j in range(K + 1)]
            fail, called = sum(x * (1 - c)**min(j, want) for j, x in enumerate(joint)), sum(x * min(j, want) for j, x in enumerate(joint))
            some, call = 1 - (1 - 1 / M)**K, 1 - joint[0]
            rounds = 2 + some + call * (1 if form == "at its pass" else 2)
            opened = 1.952 * K / M if form == "at its pass" else 0.048 * K / M + 1.952 * called
            out.append((rounds / (1 - fail), (0.178 + 0.13 + 1.92 * K + 0.064 * K + opened + 7.36 * called) / 2 / (1 - fail), K, want))
    return out


print("\n7. Levers at 3 of 5, one corrupt, stock pieces, load 2/3: kB of the busiest; a last column at 10 rounds")
p, c, _ = printed("STOCK_65", 2, 5)
for name, pts in (("turns", worker(p, c)), ("late cells, sent at the holder's own pass", late(p**-.5, c, "at its pass")),
                  ("late cells, sent at a call", late(p**-.5, c, "at a call")), ("responses of 20 bits", worker(p, c, response=3.2)),
                  ("cells of 9 bits, est.", worker(*model(2, 1.75, STOCK, ON_STOCK, cell=4 * ROUNDING), 1.728))):
    print(f"{name} | {line(pts, 2 / 3, 0.021)} | {2 / 3 * at_rounds(pts, 10) + 0.021:.1f}")
for K in (1, 2):
    r, mean = session(3 * K, p, c, 1.28, 3.68 * 2 / 3, 0.356, want=1)
    print(f"three sessions of {K} at once, one for each pair: {r:.2f} rounds, mean {mean + 0.064:.1f} kB, busiest in one signature at most "
          f"{session(3 * K, p, c, 1.28, 3.68, 0.356, want=1)[1] + 0.064:.1f}; turns by message {at_rounds(worker(p, c), r):.1f}")
print("bound turns, bytes in each session for a worker; an approver: " + ", ".join(f"{80 * f}; {64 + 80 * (f + 1)} at f = {f}" for f in (1, 2)))


def setup(blocks, teams):
    """Bytes that the busiest party sends in key generation, and bytes of the recovery data, by the lengths of Rime's specification."""
    team = [k for k, size in enumerate(teams) for _ in range(size)]
    n, held = len(team), lambda i: [u for u in blocks if team[i] not in u]
    box = lambda i: 32 * (n + len(held(i))) + 64 + 4627
    dealt = lambda i: [u for u in held(i) if all(team[l] in u for l in range(i))]
    sent = lambda i: (96 + 6227 + 64 + 1760 * (n - 1 - i) + sum(32 for l in range(i + 1, n) for u in dealt(i) if team[l] not in u)
                      + (112 + 4416 * len(dealt(i)) if dealt(i) else 0) + box(i))
    return max(map(sent, range(n))), 13 + 2592 * n + 160 + 32 * n * (n + 1) + 4416 * len(blocks) + sum(map(box, range(n))), max(len(held(i)) for i in range(n))


print("\n8. Set-up: key | kB that the busiest party sends | kB of recovery data | pieces that a party holds")
check("key generation at 2 of 5, bytes", STRETCH * setup(all_sets(5, 1)[2], [1] * 5)[0], 36566, 1e-9)
check("recovery data at 3 of 5, bytes", STRETCH * setup(all_sets(5, 2)[2], [1] * 5)[1], 83468, 1e-9)
check("the same with five acknowledgements, 15 bytes of frame and the seed (benchmarks/designs/rime.md, store)", STRETCH * setup(all_sets(5, 2)[2], [1] * 5)[1] + 5 * 4627 + 15 + 32, 106650, 1e-9)
for name, teams in (("four blocks", [1] * 5), ("Fano plane", [1] * 7), ("affine plane", [1] * 9), ("six blocks", [1] * 10),
                    ("Fano plane", [3, 3, 4, 3, 4, 4, 4]), ("affine space", [4] + [3] * 7), ("2 of 10", [1] * 10), ("2 of 13", [2] * 12 + [1]), ("2 of 25", [1] * 25)):
    sent, data, held = setup(FAMILIES[name][2], teams)
    print(f"{name}, {sum(teams)} parties | {sent / 1000:.0f} | {data / 1000:.0f} | {held}")
print(f"acknowledgements add {4627 / 1000:.1f} kB to what a party sends, and as much for each party to the data: {25 * 4627 / 1000:.0f} kB among 25")
print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if STRETCH > 1 else not failed) else 1)
