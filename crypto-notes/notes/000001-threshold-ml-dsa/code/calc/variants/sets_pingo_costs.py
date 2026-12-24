"""Pingo beside Frazil on ML-DSA-44, if all holders prepare (ideas/across/other-sets.md, "Beside other signers").

Run:  python3 sets_pingo_costs.py              (about five minutes)
      python3 sets_pingo_costs.py --controls   lengthens every shift of Pingo by a tenth; the first check must then fail

kB sent by the busiest party for a later signature, for Pingo in the mean over turns. Pingo takes the model of nearer_costs.py and these keys: on rung 2 stock
coefficients on a covering and the widths (3.1, 3.1) and (2.9, 2.8), on rung 3 the widths (2.0, 1.1). On a ramp each number of active signers from f + 1 to T
is tried. These keys serve each set of T signers, and part 3 has keys that do not. Pingo's figures on this set are estimates, and so are
those for teams among 13 and 19. Frazil takes the model of sets_frazil_costs.py.
"""
import re
import sys
from math import comb
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []
text, P = (HERE / "nearer_costs.py").read_text(), {"__file__": str(HERE / "nearer_costs.py")}
exec(text.split('print("1. The model')[0] + "def own_cover" + text.split("def own_cover")[1].split("def row(")[0], P)
LONGER, sys.argv = P["STRETCH"] > 1, sys.argv[:1]      # a script that Frazil's model reads has a control of its own under this flag

from _sets_frazil import forms
from _sets_frazil_costs import pick, rows
from _sets_profile import BY_SET

SIZES = ((3, 4, 1), (5, 7, 2), (7, 10, 3), (9, 13, 4), (13, 19, 6), (17, 25, 8))
STOCK, sent = P["U"][44], lambda r, rounds=5: P["at_rounds"](r["points"], rounds)
covering = lambda T, N, f: P["seeds"](44, T, N, f, T, STOCK, P["own_cover"](44, N, T))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def ramp(T, N, f, key, variances):
    """The row with the fewest bytes at five rounds. A level that no chain of the model reaches gives no row."""
    found = []
    for active, v in variances.items():
        try:
            found.append(P["seeds"](44, T, N, f, active, key, v))
        except StopIteration:
            pass
    return min(found, key=sent)


stored = lambda label: float(re.search(re.escape(label) + r" \|.*\|\| [\d.]+; ([\d.]+);", (HERE / "nearer_costs.out").read_text())[1])
pairs = [(sent(covering(9, 13, 4)), stored("44, covering, 9 of 13")), (sent(P["seeds"](44, 13, 19, 6, 13, (2.0, 1.1))), stored("44, widths (2.0, 1.1), 153.9 bits, 13 of 19"))]
check("1. two rows of nearer_costs.out return: " + "; ".join(f"{a:.1f}, stored {b}" for a, b in pairs), all(abs(a - b) < 0.051 for a, b in pairs))
if LONGER:
    sys.exit(len(bad) != 1)

print("2. T of N, f | Frazil at 3.2 and at 5 rounds | Pingo at 5 rounds (at 8; active signers): covering; widths (3.1, 3.1); (2.9, 2.8) | (2.0, 1.1)")
leads = {2: [], 3: []}
for T, N, f in SIZES:
    own = rows(forms(44, 3), BY_SET[44], N, f, T, f + 1)
    frazil = [pick(own, at)["any"] for at in (3.2, 5)]
    variances = {a: P["ramp_var"](a, N, f) for a in range(f + 1, T + 1)}
    two = [covering(T, N, f) if N in P["LISTED"] else None] + [ramp(T, N, f, key, variances) for key in ((3.1, 3.1), (2.9, 2.8))]
    three = ramp(T, N, f, (2.0, 1.1), variances)
    cell = lambda r: f"{sent(r):.1f} ({sent(r, 8):.1f}; {r['active']})" if r else "-"
    print(f"   {T} of {N}, {f} | {frazil[0]:.1f}, {frazil[1]:.1f} | " + "; ".join(map(cell, two)) + " | " + cell(three), flush=True)
    for rung, best in ((2, min(sent(r) for r in two if r)), (3, sent(three))):
        leads[rung].append({x < best for x in frazil})
for rung, first in ((2, 3), (3, 4)):
    check(f"on rung {rung} Frazil sends less from {SIZES[first][0]} of {SIZES[first][1]} on and more below, at both numbers of rounds", leads[rung] == [{i >= first} for i in range(len(SIZES))])
print("3. Stock pieces on f + 1 teams, two pairs and else triples (rung 2), which serve only the sets that meet each team: T of N, share of the sets | on ML-DSA-44 and on ML-DSA-87: kB at 5 rounds in the mean over turns, if all members come up in turn; for a signer that is alone in its team, as one in each set is; Frazil at 3.2")
for T, N, f in SIZES[3:]:
    teams = {n: P["seeds"](n, T, N, f, f + 1, P["U"][n], 1.0, f + 1, 1 / 2, 3 / 4, 1) for n in (44, 87)}      # a member of a pair is active in every second pool and signs in three of four
    share = sum((-1) ** (i + j) * comb(f - 1, i) * comb(2, j) * comb(N - 3 * i - 2 * j, T) for i in range(f) for j in range(3) if N - 3 * i - 2 * j >= T) / comb(N, T)
    alone = {n: P["seeds"](n, T, N, f, f + 1, P["U"][n], 1.0, f + 1, 1, 1, 1, at=(r["first"], r["second"], r["bits"])) for n, r in teams.items()}      # active in each block
    print(f"   {T} of {N}, {share:.2f} | " + " | ".join(f"{sent(r):.1f}; {sent(alone[n]):.1f}; {pick(rows(forms(n, 3), BY_SET[n], N, f, T, f + 1), 3.2)['any']:.1f}" for n, r in teams.items()))
sys.exit(1 if bad else 0)
