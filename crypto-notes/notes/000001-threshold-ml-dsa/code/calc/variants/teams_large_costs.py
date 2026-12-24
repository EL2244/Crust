"""Pingo on teams of two beside Frazil for large groups (section 6 of proofs/frazil-large.md).

Run:  python3 teams_large_costs.py              (under a minute)
      python3 teams_large_costs.py --controls   lengthens Pingo's shifts by a fifth and doubles Frazil's gates; each check of section 1 must then fail

N holders bear f = (N - 1) / 3 cheaters, rounded down. An entry gives kB sent; received by the busiest party per signature, in the mean over turns.
Pingo runs the dealt check on N / 2 pairs at five rounds, in the model of wider_check_costs.py, with spare commitments ready. One member of each pair works in a block.
All N check in each block, or 2f + 1 in turns among all N, or in section 4 one fixed set of 2f + 1.
Its widths are fitted on keys of three parties, as there, and serve the other sizes of keys. These rows are counts on a sketch (proofs/pingo-wider-check.md),
and from 32 checkers on they pass the 31 that its theorem admits. Readers are a sketch there too, and the centred row is an estimate.
Frazil runs one attempt a list at 5.3 rounds, in the model of tables_large_costs.py, with the least T that 2T - N > f admits.
"""
import contextlib
import io
import sys
from pathlib import Path

HERE, WRONG, bad = Path(__file__).resolve().parent, "--controls" in sys.argv, []
W, F = ({"__file__": str(HERE / x), "__name__": x} for x in ("wider_check_costs.py", "tables_large_costs.py"))
text = (HERE / "wider_check_costs.py").read_text()
exec(text.split('print("1. The model')[0] + "FOUND = {}" + text.split("FOUND = {}")[1].split('print("\\nEach row')[0], W)
exec((HERE / "tables_large_costs.py").read_text(), F)
fit_row = W["fit_row"]
W["fit_row"] = lambda *x, **k: fit_row(*x, stretch=W["STRETCH"], **k)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def pingo(N, checkers, sizes, quiet=False, turns=True):
    """kB at five rounds, for each size of a key: sent, received, received with f readers, and the same three with a centred row. A dealer and a receivers share a key of a + 1 parties.
    With no turns one set of checkers serves all blocks, and a party whose teammate is absent works in each."""
    f, teams = (N - 1) // 3, N // 2
    make = lambda a: W["Design"](checkers, f, teams, *((1 / 2, checkers / N) if turns else (1, 1)), a=a, kappas=1)
    with contextlib.redirect_stdout(io.StringIO() if quiet else sys.stdout):
        r = W["row"](f"{teams} pairs, f = {f}, {checkers} check, a = 2", make(2), teams, 1.01 / (teams - f), [(f"a = {a}", make(a)) for a in sizes if a != 2])
    price = lambda pts: (W["at_rounds"](pts, 5), W["other"](pts, 5, 3), W["other"](pts, 5, 4))
    rows = r, W["fit_row"](make(2), teams, 1.01 / (teams - f), centred=True)
    return {a + 1: sum((price(W["hull"](make(a).schedules(x["top"], x["passes"], x["n"], x["bits"]))) for x in rows), ()) for a in sizes}


def frazil(N, g):
    f = (N - 1) // 3
    w, lanes = (6, 3) if N < 48 else (8, 4)      # bits of a point and lanes, as Table 1 of proofs/frazil-large.md has them at 34 and from 50 on
    e = F["Large"](N, f, g, w=w, lanes=lanes)
    wire = e.k * lanes      # batches fill whole wires: about 36 attempts or one wire of them, and about 272 kits
    x = F["rows"](e, (N + f) // 2 + 1, (wire * max(1, round(36 / wire)), wire * round(272 / wire)))
    return x["kB"], x["down"]


near = lambda x, y, within: all(abs(a - b) <= within for a, b in zip(x, y))
print("1. Controls: both counts beside their stored rows")
for N, stored in ((50, (57.0, 221.6, 45.1, 221.6)), (100, (220.1, 806.1, 173.3, 812.3))):
    x = pingo(N, N, (1, 2), True)
    check(f"Pingo on {N // 2} pairs, all check, keys of two and of three: %.1f; %.1f and %.1f; %.1f, and wider_check_costs.out has {stored}" % (x[2][:2] + x[3][:2]), near(x[2][:2] + x[3][:2], stored, 0.06))
for N, stored in ((34, (100, 74, 80, 74)), (50, (76, 57, 63, 58)), (64, (69, 51, 57, 51)), (100, (57, 43, 50, 43))):
    x = frazil(N, 2) + frazil(N, 3)
    check(f"Frazil among {N}, keys of two and of three: %.1f; %.1f and %.1f; %.1f, and tables_large_costs.out has {stored}" % x, near(x, stored, 0.51))
if WRONG:
    sys.exit(len(bad) != 6)

print("\n2. Pingo's rows, in the columns of wider_check_costs.out; a + 1 parties share a key")
SIZES = (*range(34, 65, 2), 100)
P = {(N, c): pingo(N, c, (1, 2, 3, 4) if N in (34, 50) else (1, 2), N not in (34, 50, 56, 64, 100)) for N in SIZES for c in (N, 2 * ((N - 1) // 3) + 1)}

print("\n3. N, f | for keys of two, then of three: Pingo if all check, if 2f + 1 check; Frazil | the least kB of Pingo in both directions: plain, with readers, with readers and a centred row; Frazil"
      " | Pingo's least kB sent with a centred row")
show, lead = lambda x: "%.1f; %.0f" % x[:2], {}
for N in SIZES:
    f, cells, sums, centred = (N - 1) // 3, [], [], []
    for g in (2, 3):
        forms, ours = (P[N, N][g], P[N, 2 * f + 1][g]), frazil(N, g)
        least = [min(x[i] + x[j] for x in forms) for i, j in ((0, 1), (0, 2), (3, 5))]
        cells.append(f"{show(forms[0])}, {show(forms[1])}; {show(ours)}")
        sums.append("%.0f, %.0f, %.0f; %.0f" % (*least, sum(ours)))
        centred.append("%.1f" % min(x[3] for x in forms))
        lead[N, g] = [ours[0] < min(x[0] for x in forms), ours[0] < min(x[3] for x in forms)] + [sum(ours) < x for x in least]
    print(f"{N}, {f} | " + " | ".join(cells) + " | " + " | ".join(sums) + " | " + ", ".join(centred), flush=True)
for g in (2, 3):
    print(f"keys of {g}: of these sizes Frazil leads from N = %d on in kB sent, from %d against a centred row, and in both directions from %d, from %d against readers and from %d against both" % tuple(
        next(N for k, N in enumerate(SIZES) if all(lead[M, g][i] for M in SIZES[k:])) for i in range(5)))
for N in (34, 50):
    print(f"among {N}, the form that sends less on keys of five, four, three and two:", ", ".join("%.2f; %.0f" % min(P[N, c][g] for c in (N, 2 * ((N - 1) // 3) + 1))[:2] for g in (5, 4, 3, 2)))
print("\n4. The other f or f + 1 holders stay absent, so one set of 2f + 1 that meets each team serves all blocks: N, f | Pingo on keys of two, three")
for N in (34, 50, 64, 100):
    f = (N - 1) // 3
    x = pingo(N, 2 * f + 1, (1, 2), True, False)
    print(f"{N}, {f} | {show(x[2])}, {show(x[3])}")
sys.exit(1 if bad else 0)
