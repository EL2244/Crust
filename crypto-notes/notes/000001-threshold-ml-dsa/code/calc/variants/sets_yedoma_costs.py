"""Costs of Yedoma on ML-DSA-44 and ML-DSA-87 (proofs/other-sets-yedoma.md): bytes, rounds, work and storage per signature.

Run:  python3 sets_yedoma_costs.py              (about ten minutes)
The counts are those of exact_seeds_costs.py, exact_slots_costs.py and names_costs.py, with parameters. Controls: ML-DSA-65 returns their figures, and a wrong set does not.
"""
import sys

from _sets_profile import FIVE, FIVE_RUNS, TODAY, TWO
from _sets_yedoma import plain87
from _sets_yedoma_costs import *

bad = []
def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


FULL, SPARE, KEYS = ((3, 1), (5, 2), (9, 4), (17, 8), (25, 12)), ((4, 1, 2), (7, 2, 3), (10, 3, 4), (13, 4, 5), (25, 8, 9)), ("up", "down", "post", "rounds", "ahead", "secs")
same = lambda a, b: all(abs(a[k] / b[k] - 1) < (0.01 if k == "secs" else 1e-6) for k in KEYS)      # bytes and rounds exactly, work within 1%
line = lambda r: "%.1f; %.0f | %.1f | %.1f | %d | %.2g" % tuple(r[k] for k in KEYS)
P = Par(65)
check("65, no slots: the rows, first signatures and key generation of exact_seeds_costs.py", all(same(Cost(P).row(*r), EX.row(*r)) and same(Cost(P).row(*r, k=8), EX.row(*r, k=8)) and abs(Cost(P).keygen(*r)[0] - EX.keygen(*r, 1)[0]) + abs(Cost(P).first(*r, 8)[0] - EX.first(*r, 1, 8)[0]) < 1e-6 for r in FULL))
check("65, slots: the rows of exact_slots_costs.py", all(same(Slots(P, TODAY, *r, **o).later(n, late), SL.Row(*r, **o).later(n, late)) for r in SPARE for o, n, late in (({}, 1, False), ({}, 8, False), (dict(T=2 * r[1] + 1), 1, False), (dict(packed=True, brief=True), 1, True)))
      and all(abs(Slots(P, TODAY, *r).keygen() - SL.Row(*r).keygen()[0]) < 1e-6 for r in SPARE))
check("65, robust: the rows of names_costs.py", all(same(Robust(P).rrow(3 * f + 1, f, M), NC.row(3 * f + 1, f, M)) for f in (1, 2, 3, 4, 8) for M in (3 * f + 1, 2 * f + 1)))
check("printed: 146, 285, 46, 55 and 41; 286", [round(x["up"]) for x in (Cost(P).row(3, 1), Cost(P).row(17, 8), Slots(P, TODAY, 25, 8, 9).later(), Slots(P, TODAY, 25, 8, 9, T=17).later(), Robust(P).rrow(25, 8), Robust(P).rrow(25, 8, 17))] == [146, 285, 46, 55, 41, 286])
check("control: another set does not return them", not same(Cost(Par(44)).row(17, 8), EX.row(17, 8)))

print("\nkB sent; received | of it after the message | rounds after it | rounds of a batch | core-seconds on AES")
for name, P, profs in (("65", Par(65), (TODAY,)), ("65, F beside w", Par(65, stages=("wF", "K")), (TODAY,)), ("87", Par(87), (FIVE, TODAY, FIVE_RUNS)), ("44", Par(44), (TWO, TODAY)),
                       ("87, F beside K", Par(87, stages=("w", "KF")), (FIVE,)), ("44, F beside K", Par(44, stages=("w", "KF")), (TWO,)), ("87 on the circuits for 65, gates of 10 bits", plain87(), (TODAY,)), ("87 on the circuits for 65, gates of 8 bits", plain87(b=8), (FIVE,))):
    for pr in profs:
        main = pr in (FIVE, TWO) and "," not in name or name == "65"; C = Cost(P, pr); print(f"\nML-DSA-{name}, profile {pr.name}")
        for r in FULL:
            print(r, line(C.row(*r)) + main * (" | Keccak %.2g s | four, six, eight at once %.0f in %.1f, %.0f in %.1f, %.0f in %.1f | parts ahead %d rounds | first from 6 and 8: %.0f, %.2f; %.0f, %.2f | key generation %.0f | set-up %.2g" % (
                Cost(P, pr, True).row(*r)["secs"], *[C.row(*r, k=k)[x] for k in (4, 6, 8) for x in ("up", "rounds")], C.row(*r)["split"], *C.first(*r, 6), *C.first(*r, 8), C.keygen(*r)[0], C.setup(*r))), flush=True)
        for r in SPARE:
            s = lambda **o: Slots(P, pr, *r, **o); x = s().later()
            print(r, line(x), "|| 2f + 1 sign", line(s(T=2 * r[1] + 1).later()) + main * (" || levers %s | Keccak %.2g s | four, six, eight at once %.0f in %.1f, %.0f in %.1f, %.0f in %.1f | parts ahead %d rounds | first from 6 and 8: %.0f, %.2f; %.0f, %.2f | key generation %.0f | set-up %.3g | AES 2^%.1f" % (
                line(s(packed=True, brief=True).later(late=True)), s(keccak=True).later()["secs"], *[s().later(k)[z] for k in (4, 6, 8) for z in ("up", "rounds")], x["split"], *s().first(6), *s().first(8), s().keygen(), C.setup(*r[:2]), x["aes"])), flush=True)
        R = Robust(P, pr)
        for f in (1, 2, 3, 4, 8): N = 3 * f + 1; print("robust", N, line(R.rrow(N, f)), "|| f left out", line(R.rrow(N, f, 2 * f + 1)) + main * (" | stock from calm %.0f | Keccak %.2g, %.2g s" % (R.rrow(N, f, N, 2 * f + 1)["up"], *[Robust(P, pr, True).rrow(N, f, M)["secs"] for M in (N, 2 * f + 1)])), flush=True)

print("\nkbit ahead for one attempt among 17: rounding, nonces, sorting, digits with powers, masks | attempts in a batch at 2^17 numbers for a dealer, among 3, 5 and 7 | kB of memory for an attempt and for the key")
for P in (Par(65), Par(87), Par(44)):
    C, pc = Cost(P), place_counts(P, (17, 8)); a, y = C.wave(1)[:2]; u = dict(w=1, K=y / a, F=1)
    bits = lambda t: t.get("kept", 0) + P.n * t.get("prod_p", 0) + 9 / 17 * (t.get("open1", 0) + 23 * t.get("open_q", 0)) + (t.get("in_q", 0) + t.get("in_p", 0)) / 17
    row = [P.nw * bits(pc["rounding"]), sum(P.parts[x][0] * u[x] * bits(pc["nonce"]) for x in "KF")] + [sum(u[x] * bits(part_counts(P, (17, 8), x)[k]) for x in "wKF") for k in ("sort", "fetch", "masks")]
    cap = lambda M, f: (lambda t: 2**17 * 32 * M / (t["in_q"] / 23 + t["in_p"] / P.n + 32 / a * P.nw * f))(C.load((M, f), 32, 32)); mem = P.ny * 23 + P.top * 5 + sum(j * (P.n * (h + b + 1) + (P.table + 33) * 5) for j, h, b in C.sh.values())
    print(P.name, " ".join("%.0f" % (v / 1e3) for v in row + [sum(row)]), "| %.0f %.0f %.0f" % (cap(3, 1), cap(5, 2), cap(7, 3)), "| %.0f, %.1f" % (mem / 8e3, (P.nw + P.ny) * (23 + P.n) / 8e3))
print("\nGates of other widths at 17 of 25 and among 17: kB sent, rounds")
for name, pr in ((87, FIVE), (44, TWO)): print(name, "; ".join("b = %d: %.1f, %.1f and %.1f, %.1f" % (b, *[x[k] for x in (Slots(Par(name, b=b), pr, 25, 8, 9).later(), Cost(Par(name, b=b), pr).row(17, 8)) for k in ("up", "rounds")]) for b in (8, 9, 10)))
sys.exit(1 if bad else 0)
