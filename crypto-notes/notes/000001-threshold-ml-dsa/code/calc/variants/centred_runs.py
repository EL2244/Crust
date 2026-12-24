"""The figures of section 6 of proofs/glaze-centred.md (Tables 5 and 6, the files and the whole signatures), and of sections 5 and 6 of
specs/glaze-centred.md, from the reports in code/glaze/centred/runs. It also tests the constants of _centred.py against these runs.

Run: python3 centred_runs.py
The example measure of glaze-centred writes the reports. Passes on the grid are computed for each pick from independent normal noise. Files with a
number take step 5 of Make from the example, and files marked crate take it from the crate, on the same rows. Widths are read from the specification.
"""
import sys
from collections import defaultdict
from math import floor, hypot, log, sqrt
from pathlib import Path

import numpy as np
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri
from scipy.stats import t as student

import _capped_joint_glaze as GL
import _centred as CE
import _glaze_key_rows as keys

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name)
span = lambda x, f="{:,.0f}": (f + " to " + f).format(min(x), max(x))
cells = [[x.strip() for x in line.split("|")[1:-1]] for line in (Path(__file__).resolve().parents[3] / "specs/glaze-centred.md").read_text().splitlines()]
ROWS = {int(c[0]): (65 if int(c[0]) <= 21 else 87, *map(int, c[2].split(" of ")), *(int(x.replace(",", "")) for x in c[3:7])) for c in cells if len(c) == 12 and c[0].isdigit()}
NINE, POLYS, BETA, TAU = (7, 12, 20, 22, 23, 24, 25, 26, 28), {65: 5, 87: 7}, {65: 196, 87: 120}, {65: 49, 87: 60}
others = lambda fmt, dev1: float(1 - 2 * ndtr(-(2 ** 19 - BETA[fmt]) / dev1)) ** (256 * (POLYS[fmt] - 1))


def means(name):
    """By format, rule, offsets, dev2 and dev0: the means over the keys of all columns from the pass on, with the error of the mean pass."""
    found = defaultdict(dict)
    for x in CE.report(name):
        found[int(x[0]), x[1], int(x[2]), int(x[4]), int(x[5])][x[3]] = np.array(x[6:], float)
    return {k: np.concatenate([[np.mean([x[0] for x in v.values()]), sqrt(sum(x[1] ** 2 for x in v.values())) / len(v)], np.mean([x[2:] for x in v.values()], 0)])
            for k, v in found.items()}


GRID = means("grid.txt")
cell = lambda fmt, dev2, dev0: GRID.get((fmt, "centred", 4096, dev2, dev0) if dev0 else (fmt, "plain", 4096, dev2, dev2))
seconds = lambda fmt, rule: sorted({k[3] for k in GRID if k[:3] == (fmt, rule, 4096)})
def width(fmt, dev0, p):
    """The dev2 at which the hints pass with chance p, on a line between the probits of two neighbours. dev0 = 0 is the plain rule."""
    h = seconds(fmt, "centred" if dev0 else "plain")
    return float(np.interp(-ndtri(p), [-ndtri(cell(fmt, x, dev0)[0]) for x in h], h))
def read_off(fmt, dev1, dev2, dev0):
    """The format pass from the grid: hints and column 0 together, times the box on the other columns."""
    h, zero = seconds(fmt, "centred"), range(30000, 90001, 10000)
    z = RegularGridInterpolator((h, zero), ndtri([[cell(fmt, a, b)[2 + (dev1 - 100000) // 2500] for b in zero] for a in h]))
    return float(ndtr(z((dev2, dev0)))) * others(fmt, dev1)


print("1. Table 5: dev2 | 65: dev0 40,000; 60,000; plain | 87: the same")
shown = []
for dev2 in range(21000, 31001, 2000):
    line = [cell(f, dev2, d) for f in (65, 87) for d in (40000, 60000, 0)]
    shown += [x[1] for x in line if x is not None]
    print("{:,} | {}; {}; {} | {}; {}; {}".format(dev2, *("%.3f" % x[0] if x is not None else "none" for x in line)))
by_key = defaultdict(dict)
for x in CE.report("grid.txt"):
    by_key[tuple(x[:3] + x[4:6])][x[3]] = float(x[6])
over = max(np.std(list(v.values()), ddof=1) / sqrt(3) for k, v in by_key.items() if k[1:3] == ("centred", "4096") and k[4] in ("40000", "60000") and int(k[3]) % 2000 and int(k[3]) <= 31000)
print("largest error of these cells %.4f on these files, and %.4f from the spread of three keys; plain at 22,000 on 65 %.3f, at 21,000 on 87 %.3f" % (max(shown), over, cell(65, 22000, 0)[0], cell(87, 21000, 0)[0]))
print("width of the other rows over that of a plain row, at an equal pass of the hints: pass | 65: dev0 40,000; 50,000; 60,000 | 87")
for p in (0.95, 0.93, 0.9, 0.8, 0.7, 0.6):
    print("%.2f | %.3f; %.3f; %.3f | %.3f; %.3f; %.3f" % (p, *(width(f, d, p) / width(f, 0, p) for f in (65, 87) for d in (40000, 50000, 60000))))
gaps = [(cell(65, a, b)[0] - float(ndtr(GL.cen((a, b)))), a, b) for a in range(23000, 33001, 2000) for b in range(30000, 80001, 10000)]
print("the fitted profile of _capped_joint_glaze.py lies under the grid of 65 by at most %.3f (at %d; %d), and up to dev0 = 60,000, the widest row, by %.3f" % (*max(gaps), max(g for g in gaps if g[2] <= 60000)[0]))
made = means("grid-crate.txt")
off = [(made[k][0] - GRID[k][0], hypot(made[k][1], GRID[k][1])) for k in made if 30000 <= k[4] <= 70000]
print("the same draws on the crate's files for keys 1 to 3 move a cell by %+.4f to %+.4f, and by %+.4f in the mean" % (min(off)[0], max(off)[0], np.mean(off, 0)[0]))
check("no cell moves by more than 0.01", max(abs(a) for a, _ in off) < 0.01)

print("\n2. The files")
FILES = {x[0]: np.array(x[2:], float) for x in CE.report("files.txt")}
true = [v for k, v in FILES.items() if k.isdigit()]
col = lambda j, some=true: [x[j] for x in some]
print("%d files: potential %s; largest Mu %s; rows (q e_j, 0) %s; uniform places %s; largest length above index 191 %s q" %
      (len(true), span(col(0)), span(col(1)), span(col(2)), span(col(10)), span(col(3), "{:.4f}")))
print("largest g, a and sum of Centre: 2^%.1f, 2^%.1f, 2^%.1f; wraps %d in %d targets; sum of |g| over 2^14 %s" %
      (max(col(4)), max(col(5)), max(col(6)), sum(col(7)), 400 * len(true), span(col(8), "{:.2f}")))
for name, j in (("low parts after Centre", 9), ("the same off the uniform places", 11), ("the offset of Centre", 12), ("v0", 13)):
    print("root mean square of %s: %s, mean %s" % (name, span(col(j)), "{:,.0f}".format(np.mean(col(j)))))
other = (CE.RUNS / "files.txt").read_text().split("from g on:")[1].split()
print("control, file 1 under key 2: low parts {:,}, uniform places {}".format(int(other[5]), other[6]))
for name in ("1-three-stages", "1-two-stages", "1-size-reduced"):
    print("%s: potential %s, largest g 2^%.1f, wraps %d of 400, low parts %s" % (name, "{:,.0f}".format(FILES[name][0]), FILES[name][4], FILES[name][7], "{:,.0f}".format(FILES[name][9])))
aims = lambda x: (x[0] < 2206000, x[1] < 2 ** 15, x[4] < 11 and x[7] == 0)
check("(T1), (T2) and (T3) hold on all 15 files", len(true) == 15 and all(all(aims(x)) for x in true))
check("control: fewer stages miss (T1) alone, and size reduction misses (T3) alone",
      aims(FILES["1-three-stages"]) == aims(FILES["1-two-stages"]) == (False, True, True) and aims(FILES["1-size-reduced"]) == (True, True, False))
lines = [np.array(x[6:], float) for name in ("grid.txt", "spread.txt") for x in CE.report(name) if x[1:3] == ["centred", "4096"]]
SPREAD = means("spread.txt")
at_row = {no: SPREAD[r[0], "centred", 4096, r[5], r[6]] for no, r in ROWS.items() if no in NINE + (1, 17, 18)}
some = list(at_row.values())
print("under SteerC at the widths of %d rows, nine keys: low parts of row 0 %s; offset %s; hints on row 0 %s, and %s by the key" %
      (len(some), span(col(26, some)), span(col(24, some)), span(col(22, some), "{:.2f}"), span([float(x[28]) for x in CE.report("spread.txt")], "{:.2f}")))
drawn = {(name, x[0], x[3], x[25]): int(x[26]) for name in ("grid.txt", "spread.txt") for x in CE.report(name) if x[1:3] == ["centred", "4096"]}
print("largest entry of an offset {:,.0f}, on {:,} commitments (points with one key, format and T' share their draws)".format(max(col(25, lines)), sum(drawn.values())))
for fmt, a, b in ((65, 20000, 25000), (87, 19000, 24000)):
    print("hints on row 0 of a plain row on %d, dev2 from %d to %d: %s" % (fmt, a, b, span([cell(fmt, x, 0)[22] for x in range(a, b + 1, 1000)], "{:.1f}")))

print("\n3. Table 6: file | row 12 | row 26")
RATE = {(x[0], int(x[1])): list(map(int, x[2:])) for x in CE.report("rate.txt")}
kinds = {"files": [k for k in FILES if k.isdigit()], "files of the crate": [k for k in FILES if k.endswith("crate")]}
for kind, names in kinds.items():
    print("15 %s | %s | %s" % (kind, *(span([RATE[k, no][0] for k in names]) for no in (12, 26))))
for name in dict.fromkeys(k for k, _ in RATE if k not in sum(kinds.values(), [])):
    print("{} | {:,} | {:,}".format(name, RATE[name, 12][0], RATE[name, 26][0]))
for kind, names in kinds.items():
    missed = [(k, no, *RATE[k, no]) for k in names for no in ROWS if RATE[k, no][0] < RATE[k, no][1]]
    print("%s: %d of %d runs pass" % (kind, 28 * len(names) - len(missed), 28 * len(names)))
    for k, no, count, bar, *turns in missed:
        print("   file %s on row %d: %d for %d, and after one to four turns %s" % (k, no, count, bar, ", ".join(map(str, turns))))
check("control: each poorer or changed file but the shortest vector misses both bars",
      all((x[0] < x[1]) != (k == "1-shortest") for (k, _), x in RATE.items() if k not in sum(kinds.values(), [])))
kl = lambda a, b: a * log(a / b) + (1 - a) * log((1 - a) / (1 - b))
dev = lambda mean: sqrt(mean * (1 - mean / 4096))
print("row | bar | mean count of keys 1 to 9, and the bar under it in binomial deviations | the same by the computed pass | 15 files: mean, deviation, binomial deviation,"
      " chance of a miss on a normal fit | more attempts for a file found in 2^40 tries, %")
table = {}
for no, r in ROWS.items():
    bar, counts = RATE["1", no][1], np.array([RATE[k, no][0] for k in kinds["files"]])
    nine, mean, sd = np.mean([RATE[str(k), no][0] for k in range(1, 10)]), counts.mean(), counts.std(ddof=1)
    model = 4096 * at_row[no][2 + (r[4] - 100000) // 2500] if no in at_row else None
    least = brentq(lambda p: 4096 * kl(bar / 4096, p) - 50 * log(2), 0.3, bar / 4096 - 1e-9)
    table[no] = (nine - bar) / dev(nine), float(ndtr((bar - 0.5 - mean) / max(sd, dev(mean)))), 100 * (mean / 4096 / least - 1), [floor(x - 3 * dev(x)) - bar for x in (model or nine, mean)]
    print("%d | %d | %.0f, %.1f | %s | %.0f, %.1f, %.1f, %.3f | %.1f" % (no, bar, nine, table[no][0], "%.0f, %.1f" % (model, (model - bar) / dev(model)) if model else "none",
                                                                      mean, sd, dev(mean), *table[no][1:3]))
print("the bars lie %s deviations under the mean count; more attempts %s%%" % (span(col(0, table.values()), "{:.1f}"), span(col(2, table.values()), "{:.1f}")))
for kind, names in kinds.items():
    counts = {no: np.array([RATE[k, no][0] for k in names]) for no in ROWS}
    z = {no: (RATE["1", no][1] - 0.5 - x.mean()) / max(x.std(ddof=1), dev(x.mean())) for no, x in counts.items()}
    no = max(z, key=z.get)
    print("%s: the largest chance of a miss is %.3f by a normal fit (row %d), and %.3f by Student's t for a new file" % (kind, ndtr(z[no]), no, student.cdf(z[no] / sqrt(16 / 15), 14)))
check("each bar is the mean of keys 1 to 9 less three deviations, within one count: by the computed pass on twelve rows, by the counts on the others",
      all(abs(x[3][0]) <= 1 for x in table.values()))
check("control: the mean count of all 15 files gives other bars", sum(abs(x[3][1]) > 1 for x in table.values()) > 10)

print("\n4. Whole signatures: row | attempts | format pass, error | priced | gap in points | controls: plain rule; file of another key")
WHOLE = defaultdict(lambda: np.zeros(5))
for x in CE.report("whole.txt"):
    WHOLE[int(x[0]), x[2]] += np.array(x[3:], float)
share = lambda no, kind: WHOLE[no, kind][1] / WHOLE[no, kind][0]
gap = {}
for no, (fmt, t, n, signers, dev1, dev2, dev0) in ROWS.items():
    priced = round(at_row[no][2 + (dev1 - 100000) // 2500], 4) * others(fmt, dev1) if no in NINE else read_off(fmt, dev1, dev2, dev0)
    p, count = share(no, "own"), WHOLE[no, "own"][0]
    gap[no] = p - priced, sqrt(priced * (1 - priced) / count), priced
    print("%d | %d | %.3f, %.3f | %.3f | %+.1f | %s" % (no, count, p, gap[no][1], priced, 100 * gap[no][0],
                                                      "%.3f; %.3f" % (share(no, "plain"), share(no, "other"))))
print("largest gap in points: %.1f on the nine rows, %.1f on the others; controls %s and %s" % (*(100 * max(abs(gap[no][0]) for no in ROWS if (no in NINE) == nine) for nine in (True, False)),
                                                                                             *(span([share(no, kind) for no in ROWS], "{:.3f}") for kind in ("plain", "other"))))
total = sum(WHOLE.values())
print("%d signatures, %d accepted by all three verifiers; %d with a changed byte, %d accepted by a verifier" % tuple(total[1:]))
check("each row lies within three errors of its price", all(abs(a) < 3 * e for a, e, _ in gap.values()))
check("control: both controls lie far under it", all(share(no, kind) < gap[no][2] - 0.3 for no in ROWS for kind in ("plain", "other")))
check("all signatures verify, and no changed one does", total[1] == total[2] and total[3] > 0 and total[4] == 0)
def shift(no):
    """The shift c x by all rests, which the joint test takes off the centre of the response, over the deviation of the nonce, on the worse part."""
    fmt, t, n, signers, dev1, dev2, _ = ROWS[no]
    rest = keys.rest(t, n, *keys.read(keys.ROWS[t, n]), keys.recentred(t, n), signers) if n > t else 1
    wide = (7.2, 1.475) if fmt == 65 else (1, 1 if no <= 24 else 0.663)
    return sqrt(TAU[fmt] * signers * rest) * max(wide[0] / dev1, wide[1] / dev2)
print("the root mean square of the shift by the rests is %.2f%% of the deviation of the nonce on the worst row" % (100 * max(map(shift, ROWS))))

print("\n5. The constants of _centred.py")
box = lambda dev1, offset: CE.inside(hypot(dev1, offset)) ** 256
fits = [brentq(lambda s: box(100000 + 2500 * j, s) - cell(65, a, 50000)[2 + j] / cell(65, a, 50000)[0], 1e4, 9e4) for a in range(22000, 33001, 1000) for j in range(4, 17, 4)]
print("the deviation that returns the pass of the box on column 0, at dev1 from 110,000 to 140,000: %s, mean %s; OFFSET is %s" % (span(fits), "{:,.0f}".format(np.mean(fits)), "{:,}".format(CE.OFFSET)))
worst = lambda s: max(abs(box(100000 + 2500 * j, s) - cell(65, a, 50000)[2 + j] / cell(65, a, 50000)[0]) for a in range(22000, 33001, 1000) for j in range(17))
check("OFFSET returns this pass within 0.001 on the grid (%.4f)" % worst(CE.OFFSET), worst(CE.OFFSET) < 0.001)
check("control: the offset of Centre alone does not (%.4f)" % worst(np.mean(col(12))), worst(np.mean(col(12))) > 0.001)
print("dev0 | hints on row 0 at dev2 = 27,000 | spent")
for dev0 in range(30000, 70001, 10000):
    print("%d | %.2f | %.2f" % (dev0, cell(65, 27000, dev0)[22], CE.spent(dev0)))
print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
