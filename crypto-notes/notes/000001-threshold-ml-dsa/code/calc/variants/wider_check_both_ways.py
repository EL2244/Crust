"""Bytes sent and received by local tests beside the check of proofs/pingo-wider-check.md (the paragraph on both directions).

Run: python3 wider_check_both_ways.py   (under a minute)
The check and the model of local tests are those of wider_check_costs.py, at five rounds with spare commitments ready. All figures are counts in the
session model of _few.py. A signer receives the summed cells of each attempt, 112 bytes for each signer and session (all-live/sessions.py), and heads of
about 130 bytes a session and 70 a call, as in both_ways of _wider_check.py.
Masked rows take attempts, pass rate and cells from masked_images.out: the widths of the ramp's key, solved tables at 13 of 25 and for any 17 of 25, a
fitted slope at 33 signers and the slope of the table for nine honest signers on 25 pairs. There a signer also sends a handle of 64 bytes in each session
and receives one for each signer (its part 5). Rows on stock pieces take the first-order model of wider_check_rivals.py. Attempts of local tests are
rough, and lie 1 to 15% under printed rows, so totals within a tenth of each other are level.
"""
import contextlib
import io
import re

from _few import long_points
from _wider_check import *

HERE, failed = Path(__file__).absolute().parent, []
CALL, HEAD, EACH = 0.07, 0.13, 0.112


def check(name, ok):
    print("ok  " if ok else "FAIL", name, flush=True)
    failed.extend([] if ok else [name])


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": "part"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().split(mark)[0], space)
    return space


def ways(p, c, size, load, n, fixed, handles=0.0):
    """As both_ways, at any pass rate."""
    up, down = long_points(p, c, load * size, load * RESPONSE, fixed), long_points(p, c, load * size, CALL, HEAD + load * (EACH + handles) * n)
    pts = hull([(x[0], x[1], y[1]) for x, y in zip(up, down)])
    return at_rounds(pts, 5), other(pts, 5, 2)


def masked(section, line, load, n, more=1.0):
    text = (HERE / "masked_images.out").read_text().split("\n" + section)[1]
    number, bits_, c = re.search(re.escape(line) + r": ([\d.]+) attempts, .*?, (\d+) bits, fit ([\d.]+)", text).groups()
    return ways(1 / (more * float(number) * float(c)), float(c), cell(int(bits_))[0] / 1000, load, n, load * (0.12 + 0.064), 0.064)


def modelled(n, f, load, turns, centred):
    all_live(n, f, load, centred=centred, **(dict(variance=ramp(n, turns, f) / 1.01, rests=turns * comb(turns - 1, n - 1)) if turns else {}))
    return both_ways(*all_live.last)


def three_of_five(centred):
    """Rime with estimates in turns. A centred row changes its exponent and pass as for three tests of its slope in this model."""
    (p0, c0, _), (p1, c1, _) = (all_live(3, 0, stretch=1.4, variance=1.5, rests=30, centred=x)[2] for x in (False, centred))
    return both_ways(rime("_table").row("ESTIMATES_65", 3, 5).M**(-3 * log(p1) / log(p0)), 0.936 * c1 / c0, CELLS, 0.6, 3, 0.6 * 0.178 + 0.4 * 0.096)


FOUND, model = part("wider_check_costs.py", 'print("\\n5. Set-up')["FOUND"], part("wider_check_rivals.py", 'print("1. The first-order')["model"]
MASKED = {"13 of 25": (("2. All 25", "all-live, masked", 1, 25), ("2. All 25", "all-live, both", 1, 25)),
          "17 of 33": (("4. All sign", "33 parties, masked", 1, 33), ("   33 parties, masked", "and centred", 1, 33)),
          "17 of 50": (("2. All 25", "masked, slope 4.9375", 0.5, 25), None),
          "any 17 of 25": (("3. A ramp", "ramp, masked", 1, 17), ("3. A ramp", "ramp, both", 1, 17))}

print("1. Controls")
rivals = (HERE / "wider_check_rivals.out").read_text().split("\n3. ")[1].split("\n4. ")[0].splitlines()[1:]
printed = [int(rivals[i].split(": ")[1].split(";")[0]) for i in (1, 3, 4, 5, 7, 9, 10)]
rows = [x for pair in MASKED.values() for x in pair if x]
for more, want in ((1.0, True), (1.1, False)):
    found = [masked(*x, more)[0] for x in rows]
    check(f"masked rows at {more} times their attempts send " + ", ".join(f"{x:.0f}" for x in found) + (", within 1% of wider_check_rivals.out" if want else " (control: none is met)"),
          all((abs(x / y - 1) < 0.01) == want for x, y in zip(found, printed)))
modelled(17, 8, 1, 0, False)
check("this count and both_ways agree at 9 of 17", np.allclose(ways(*all_live.last), both_ways(*all_live.last)))

print("\n2. Row | local tests, kB sent; received; received less sent | both directions: the check, with f readers, local tests | change against local tests, with readers | the same with a centred row on both sides")
for name, key, rival in (("3 of 5", "3 of 5, T' = 3", None), ("4 of 7", "4 of 7, T' = 4", (6, 3, 6 / 7, 7)), ("5 of 9, seven draw", "5 of 9, T' = 7", (8, 4, 8 / 9, 9)), ("5 of 9, all draw", "5 of 9, T' = 9", (9, 4, 1, 0)),
                         ("7 of 13", "7 of 13, T' = 13", (13, 6, 1, 0)), ("9 of 17", "9 of 17, T' = 17", (17, 8, 1, 0)), ("5 of 25, teams", "6 teams of 25, f = 4", (8, 4, 1 / 3, 0)),
                         ("7 of 19, teams", "9 teams of 19, f = 6", (9, 6, 0.5, 0)), ("9 of 25, teams", "12 teams of 25, f = 8", (12, 8, 0.5, 0)), ("any 17 of 25", "any 17 of 25, f = 8, a = 4", None),
                         ("11 of 21", "11 of 21, a = 4", (21, 10, 1, 0)), ("13 of 25", "13 of 25, all present, a = 4", None), ("17 of 33", "17 of 33, a = 4", None),
                         ("13 of 40", "13 of 40, 20 pairs, 25 check, a = 4", (20, 12, 0.5, 0)), ("17 of 50", "17 of 50, 25 pairs, 33 check, a = 3", (25, 16, 0.5, 0))):
    out = []
    for centred in (False, True):
        table, pts = MASKED.get(name, (None, None))[centred], FOUND[key]["cpoints" if centred else "points"]
        up, down = masked(*table) if table else modelled(*rival, centred) if rival else three_of_five(centred)
        ours, read = at_rounds(pts, 5) + other(pts, 5, 3), at_rounds(pts, 5) + other(pts, 5, 4)
        out.append(f"{up:.1f}; {down:.1f}; {down - up:+.1f} | {ours:.1f}, {read:.1f}, {up + down:.1f} | {100 * (ours / (up + down) - 1):+.0f}%, {100 * (read / (up + down) - 1):+.0f}%")
    print(f"{name} | " + " | ".join(out), flush=True)

own = [sum(masked("2. All 25", "the all-live signer's own key, " + x, 1, 25)) for x in ("masked", "masked, centred")]
print(f"13 of 25 on the all-live signer's own, wider key: local tests move {own[0]:.0f} kB, and {own[1]:.0f} with a centred row")

print("\n3. Stock pieces, Rime in turns to first order: row | kB sent; received; received less sent | both directions: the check, local tests")
for f, kind, m, load, key in ((3, "pairs and a triangle", 1.25, 2 / 3, "pairs and a triangle, 7 parties, f = 3"), (4, "pairs and a triangle", 1.25, 2 / 3, "pairs and a triangle, 9 parties, f = 4"),
                              (6, "pairs and a triangle", 1.25, 2 / 3, "pairs and a triangle, 13 parties, f = 6"), (8, "pairs and a triangle", 1.25, 2 / 3, "pairs and a triangle, 17 parties, f = 8"),
                              (6, "pairs", 1, 1 / 2, "7 pairs, f = 6"), (8, "pairs", 1, 1 / 2, "9 pairs, f = 8")):
    _, p, c, size = min((size / (p * c), p, c, size) for rounding, size in ((ROUNDING, 1.92), (ROUNDING / 4, 2.112)) for p, c in [model(f + 1, m, rounding, size)])
    up, down = ways(p, c, size, load, f + 1, load * 0.178 + (1 - load) * 0.032 * (f + 1))
    pts = FOUND[key]["points"]
    print(f"{kind}, f = {f} | {up:.1f}; {down:.1f}; {down - up:+.1f} | {at_rounds(pts, 5) + other(pts, 5, 3):.0f}, {up + down:.0f}", flush=True)
sys.exit(bool(failed))
