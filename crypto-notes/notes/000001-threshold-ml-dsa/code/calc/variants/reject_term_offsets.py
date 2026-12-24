"""More offsets, and the least number of signs, in the least prices beside a term. All figures are estimates, and the searches leave 1 to 2%.

Run:  python3 reject_term_offsets.py              prints the tables and checks (about a minute)
      python3 reject_term_offsets.py --controls   takes 2^8 offsets wherever a count of offsets is read, and cuts shares at 67 in part 6; six checks must then fail
      python3 reject_term_offsets.py --search     finds the points again and rewrites _reject_term_offsets.json (about twenty core-minutes)
It serves the limits and the verdict on row 3 in ideas/test-split/joint-term.md and the captions of Tables 3 and 3b in proofs/lower-bounds/reject-term.md.
Parts 1 to 4 and 6 take the model and the search of reject_term_mixed.py, on one score, and part 5 those of reject_term_bytes.py. What changes is the number of
offsets in the rate of hints, the number of signs, the fit of a centred row or the range of shares. Parts 3, 4 and 6 price free terms by Theorem 1 on the best
of four directions, at points from the model rough(). Part 5 tries one direction, as Table 3 does, so its single cells scatter by up to 7%.
Ideal: the choice among offsets costs no bytes, and more offsets do not lengthen z.
Rough: the rate of hints is the model of _rime_capped.py. It is tested here against rates measured at 2^12 and 2^16 offsets, and it extrapolates at 2^20 and 2^24.
On a centred row it is fitted to Glaze's file (_centred.py), and lies under the rates in two stages of rime_levers_centred_toy.py, whose file is better. Part 4 fits
it to these, and three stages take the same fits. A star marks a point at the end of the range of shares, 67, where the smooth count errs low by about 2% (part 6).
The prices of Glaze on modules and of Frazil are read from glaze_modules.out and moulin_alone_costs.out, so Glaze keeps its 2^12 offsets.
"""
import json
import math
import re
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _centred as CE
from _rime_capped import hints

here = Path(__file__).resolve().parent
CONTROLS, SEARCH, STORE, seen = "--controls" in sys.argv, "--search" in sys.argv, here / "_reject_term_offsets.json", []
POINTS = {} if SEARCH else json.loads(STORE.read_text())
count = lambda bits: 2 ** (8 if CONTROLS else bits)
read = lambda name, pattern: re.search(pattern, (here / name).read_text(), re.M).group(1)
rates = lambda name, pattern: [tuple(map(float, x)) for x in re.findall(pattern, (here / name).read_text(), re.M)]
name_of = lambda job: "|".join(map(str, job))


def check(name, holds, control=False):
    seen.append((bool(holds), control))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


def head(name, stop):
    space = {"__file__": str(here / name), "__name__": "part"}
    exec((here / name).read_text().split(stop)[0].replace('"--controls" in sys.argv, "--search" in sys.argv', "False, False"), space)
    return space


M, B = head("reject_term_mixed.py", "\nFRESH, PART = "), head("reject_term_bytes.py", "\nCAPS, LEAST = ")
WIDTHS, GLAZE = dict(B["POINTS"]), CE.WIDER
TOY = rates("rime_levers_centred_toy.out", r"^  \d+, (\d+), (\d+), (\d+), (\d+), \d+ and \d+, (\d+) x 512: \d+, ([\d.]+),")
gaps = lambda wider, many=lambda j: j: [hints(wider * a, wider * b, n / 1280, math.log(many(512 * j)), 1280, CE.spent(row)) - x for a, b, row, n, j, x in TOY]
BETTER = min((1.0, 1.01, 1.02, 1.03, 1.04), key=lambda w: max(map(abs, gaps(w))))


def theorem(c, theta, x2):
    """Minus ln of the chance that one tester passes, by Theorem 1 on the best of the four directions that rough() ranks first."""
    e, best = c.directions(c.shares(theta), c.energy(c.shares(theta), x2)), []
    def along(i, f, *more):
        c.directions = lambda *_: e[:, [i]]
        return f(theta, x2, *more)
    for i in sorted(range(e.shape[1]), key=lambda i: -along(i, c.rough)):
        if len(best) < 4 and all(e[:, i] @ e[:, j] < 0.9995 for j in best):
            best.append(i)
    return -math.log(min(along(i, c.exact, 60) for i in best))


MODELS = dict(smooth=None, rough=lambda c, theta, x2: c.rough(theta, x2))


def mixed(*job):
    """The point; kB in eight rounds on the stored points of reject_term_mixed.py, kB in the setting of this job, and kB on the new point in the stored setting; the largest miss of the line."""
    name, cap, row, term, stages, bits, wider = job
    usual = dict(set=name, cap=cap, row=row, term="mixed", aim="one", price=26.0, counts=9, sessions=M["SESSIONS"], stages=stages, response=3.7)
    old = [M["DATA"]["points"][name_of(dict(usual, aim=aim).values())] for aim in ("one", "two")]
    other = dict(usual, term=term, offsets=count(bits))
    usual["offsets"] = count(12 if row == "centred" else 16)
    kb = lambda o, points: min(M["value"](o, np.array(y), True)[0] for y in points)
    CE.WIDER = wider
    new = M["search"](other) if SEARCH else POINTS[name_of(job)]
    there = kb(other, old + [new])
    CE.WIDER = GLAZE
    return new, kb(usual, old), there, kb(usual, [new]), max([abs(x - 44) for x in M["LINE"]], default=0)


def free(*job):
    """A free term on the line: the point, kB on the model that was searched and kB by Theorem 1; the largest miss of the line. 13 of 25 in eight rounds with the response, 17 of 25 commitments alone."""
    name, row, stages, bits, wider, model, top, _ = job
    whole, CE.WIDER = name == "13 of 25", wider
    o = dict(set=name, cap="line", row=row, term="free", aim="one", price=0.0, counts=1, sessions=M["SESSIONS"] if whole else 1.0, stages=stages, response=3.7 * whole, offsets=count(bits), count=MODELS[model], top=top)
    if SEARCH:
        near = [y for k, y in M["DATA"]["points"].items() if [k.split("|")[i] for i in (1, 2, 8)] == ["line", row, str(stages)] and k.split("|")[3] in ("mixed", "free")]
        new = M["search"](o, near + [y[:3] + [2.2, top] + y[5:] for y in near])
        POINTS[name_of(job)] = M["search"](o, [new])
    y = np.array(POINTS[name_of(job)])
    out = [M["value"](dict(o, count=x, top=4.2 if CONTROLS else top), y, True)[0] for x in (MODELS[model], theorem)]
    CE.WIDER = GLAZE
    return POINTS[name_of(job)], *out, max(abs(x - 44) for x in M["LINE"])


def table(*job):
    """The point in two stages; kB of commitments by Theorem 1 on the stored and the new point, at the usual offsets and at 2^20; the largest miss of the line."""
    name, cap, centred = job
    key, out = "least|%s|%s|%s|one|1" % job, []
    B["OFFSETS"][:], B["POINTS"] = [count(20)] * 2, {k: v for k, v in WIDTHS.items() if k != key}
    new = B["cheapest"](*job, "one", 1) if SEARCH else POINTS[name_of(job)]
    for bits in ((16, 12), (20, 20)):
        B["OFFSETS"][:] = map(count, bits)
        for y in (WIDTHS[key], new):
            B["POINTS"][key] = [y[0] if cap == "line" else round(cap - math.log2(B["accepts"](*y[2:6], centred)), 2)] + y[1:]
            out.append(B["least"](*job, "one")[0])
    return new, *out, max([abs(x - 44) for x in B["LINE"]], default=0)


def work(job):
    return {7: mixed, 8: free, 3: table}[len(job)](*job)


CAPS, PLAIN, CAPS3 = (20, 22, 24, 26, 30, "line"), (24, 26, 30, "line"), (24, 26, 28, 30, "line")
ROWS3 = (("13", 0), ("17", 0), ("14 of 20", 0), ("13 of 25", 0), ("13 of 25", 1), ("17 of 25", 0), ("17 of 25", 1))
FITS, FORMS, RANGES = [(c, s) for s in (2, 3) for c in (24, "line")], [(r, s) for r in ("plain", "centred") for s in (2, 3)], (("smooth", 4.2), ("smooth", 6), ("rough", 8))
few = lambda s, b, w: ("13 of 25", "centred", s, b, w, "rough", 8, "")
wide = lambda r, s, m, top: ("17 of 25", r, s, 12 if r == "centred" else 16, GLAZE, m, top, "")
JOBS = [("17 of 25", c, "centred", "mixed", s, 16, GLAZE) for s in (2, 3) for c in CAPS] + [("17 of 25", c, "plain", t, 2, b, GLAZE) for t, b in (("mixed", 20), ("mixed", 24), ("floor", 16)) for c in PLAIN]
JOBS += [("17 of 25", c, "centred", "mixed", s, b, BETTER) for c, s in FITS for b in (12, 16)] + [few(s, b, w) for s in (2, 3) for b in (12, 16) for w in (GLAZE, BETTER)]
JOBS += [wide(r, s, m, top) for r, s in FORMS for m, top in RANGES]
JOBS += [(n, c, cen) for n, cen in ROWS3 for c in CAPS3]
M["slopes"](), M["gamma_model"]()
with Pool() as pool:
    R = dict(zip(JOBS, pool.map(work, JOBS, 1)))
if SEARCH:
    STORE.write_text(json.dumps({name_of(k): v[0] for k, v in R.items()}, separators=(",", ":")).replace('],"', '],\n"') + "\n")

row_of = lambda label: dict(zip((20, 22, 24, 26, 28, 30, "line"), (tuple(float(y.split()[0]) for y in x.split("; ")[:2]) for x in read("glaze_modules.out", r"^17 of 25\n(?:.*\n)*? +%s: (.*)$" % label).split(" | "))))
glaze, picked = row_of("long"), row_of("on the hard pair that sends least")
frazil = [float(x) for x in re.findall(r"(\d+)/\d+", read("moulin_alone_costs.out", r"^   13 of 25 \| (.*?) \|"))]
star = lambda r: "*" * (max(r[0][3:5]) >= 4.2)
print("kB sent per signature in eight rounds, with the term and the response, on one score")
print("1. 17 of 25, centred, mixed signs, nine counts: at 2^12 offsets, at 2^16 (fall; over Glaze on modules at its own key widths, at 2^12 and at 2^16)")
print("   Glaze: " + " | ".join("%s: %.0f" % (c, glaze[c][1]) for c in CAPS) + "; on the key widths that send least: " + " | ".join("%.0f" % picked[c][1] for c in CAPS))
for s in (2, 3):
    print("   %d stages: " % s + " | ".join("%s: %.0f, %.0f%s (%.0f%%; %.2f, %.2f)" % (c, r[1], r[2], star(r), 100 * (1 - r[2] / r[1]), r[1] / glaze[c][1], r[2] / glaze[c][1]) for c in CAPS for r in [R["17 of 25", c, "centred", "mixed", s, 16, GLAZE]]))
print("2. 17 of 25, plain, two stages, nine counts (over Glaze on modules)")
print("   Glaze: " + " | ".join("%s: %.0f" % (c, glaze[c][0]) for c in PLAIN) + "; on the key widths that send least: " + " | ".join("%.0f" % picked[c][0] for c in PLAIN))
for label, i, job in (("mixed signs, 2^16 offsets", 1, ("mixed", 2, 20)), ("mixed signs, 2^20 offsets", 2, ("mixed", 2, 20)), ("mixed signs, 2^24 offsets", 2, ("mixed", 2, 24)), ("the least number of signs, 2^16 offsets", 2, ("floor", 2, 16))):
    print("   %s: " % label + " | ".join("%s: %.0f%s (%.2f)" % (c, r[i], star(r) * (i - 1), r[i] / glaze[c][0]) for c in PLAIN for r in [R[("17 of 25", c, "plain") + job + (GLAZE,)]]))
print("3. 13 of 25 on the line, centred, a free term, by Theorem 1: at 2^12 offsets, at 2^16. Frazil with few signers sends %.0f in 4.2 rounds and %.0f in six" % (frazil[0], frazil[-1]))
print("   " + " | ".join("%d stages: %.0f, %.0f" % (s, R[few(s, 12, GLAZE)][2], R[few(s, 16, GLAZE)][2]) for s in (2, 3)))
print("4. Centred rows with the factor on widths at %.2f, which fits the rates on the better file (%+.2f to %+.2f), in place of %.2f: at 2^12 offsets (fall), at 2^16" % (BETTER, min(gaps(BETTER)), max(gaps(BETTER)), GLAZE))
print("   17 of 25 as in part 1: " + " | ".join("%s, %d stages: %.0f (%.0f%%), %.0f" % (c, s, r[2], 100 * (1 - r[2] / r[1]), R["17 of 25", c, "centred", "mixed", s, 16, BETTER][2]) for c, s in FITS for r in [R["17 of 25", c, "centred", "mixed", s, 12, BETTER]]))
print("   13 of 25 as in part 3: " + " | ".join("%d stages: %.0f (%.0f%%), %.0f" % (s, x, 100 * (1 - x / R[few(s, 12, GLAZE)][2]), R[few(s, 16, BETTER)][2]) for s in (2, 3) for x in [R[few(s, 12, BETTER)][2]]))
print("5. kB of commitments beside a free term, by Theorem 1 on the better of two points, at 2^24, 2^26, 2^28, 2^30 and the line: at 2^16 offsets (2^12 centred), at 2^20 (fall)")
falls, stored = {0: [], 1: []}, []
for name, cen in ROWS3:
    row, cells = "%s, %s" % (name, "centred" if cen else "plain"), [(min(R[name, c, cen][1:3]), min(R[name, c, cen][3:5])) for c in CAPS3]
    stored += [R[name, c, cen][1] / float(x.split()[0]) for c, x in zip(CAPS3, read("reject_term_bytes.out", r"^  %s, one: (.*)$" % row).split(" | "))]
    falls[cen] += [1 - b / a for a, b in cells]
    print("   %s: " % row + " | ".join("%.4g, %.4g (%.0f%%)" % (float("%.3g" % a), float("%.3g" % b), 100 * (1 - b / a)) for a, b in cells))
print("   plain cells fall by %.0f to %.0f%% (median %.0f), centred cells by %.0f to %.0f%% (median %.0f)" % tuple(100 * f(falls[cen]) for cen in (0, 1) for f in (min, max, np.median)))
print("6. The range of shares. kB of commitments at 17 of 25 on the line beside a free term, on the model that is searched and by Theorem 1 (shares on z and on the finest places): the smooth count with shares up to 67 | up to 400 | rough() up to 2,980")
for r, s in FORMS:
    print("   %s, %d stages: " % (r, s) + " | ".join("%.0f, %.0f (%.0f, %.0f)" % (*x[1:3], *np.exp(np.minimum(x[0][3:5], top))) for m, top in RANGES for x in [R[wide(r, s, m, top)]]))

same = lambda j: count(round(math.log2(j)))
x = [hints(a, b, n / 1536, math.log(same(j))) - r for a, b, n, j, r in rates("rime_capped_rates.out", r"^  (\d+), (\d+), (\d+), \d+, (\d+): \d+, ([\d.]+),")]
check("on plain rows the model of hints lies within 0.05 of %d measured rates: %+.2f to %+.2f" % (len(x), min(x), max(x)), max(map(abs, x)) < 0.05, True)
x = gaps(GLAZE, same)
check("on centred rows in two stages it lies up to 0.07 under %d rates on the better file: %+.2f to %+.2f" % (len(x), min(x), max(x)), -0.07 < min(x) and max(x) < 0, True)
label = {("centred", 2): "centred, mixed, nine counts, eight rounds", ("centred", 3): "centred, the same, three stages", ("plain", 2): "plain, mixed, nine counts, eight rounds"}
cells = {(*j[1:3], j[4]): r[1] - float(read("reject_term_mixed.out", r"^  17 of 25, %s: .*?\b%s: (\d+);" % (label[j[2], j[4]], j[1]))) for j, r in R.items() if len(j) == 7}
check("the stored points return %d cells of reject_term_mixed.out, which rounds down" % len(cells), all(0 <= x < 10 for x in cells.values()), True)
check("and %d cells of reject_term_bytes.out, to three digits" % len(stored), all(abs(x - 1) < 0.005 for x in stored), True)
check("each cell of parts 1, 3 and 5 falls with more offsets", min(falls[0] + falls[1]) > 0 and all(r[2] < r[1] for j, r in R.items() if j[2] == "centred" and j[6] == GLAZE) and all(R[few(s, 16, GLAZE)][2] < R[few(s, 12, GLAZE)][2] for s in (2, 3)), True)
x = [max(1 - r[3] / r[1] for j, r in R.items() if len(j) == 7), max(1 - r[2] / r[1] for j, r in R.items() if len(j) == 3)]
check("read in the stored setting, the new points lower no cell by over 2%% in parts 1, 2 and 4, or 5%% in part 5: %.0f%% and %.0f%% at most" % tuple(100 * max(y, 0) for y in x), x[0] < 0.02 and x[1] < 0.05)
x = [[R[wide(r, s, m, top)] for m, top in RANGES] for r, s in FORMS]
check("in each form the wider range lowers the smooth count and leaves it further under Theorem 1: %s%%, against %s%% up to 67" % tuple(", ".join("%.0f" % (100 - 100 * y[i][1] / y[i][2]) for y in x) for i in (1, 0)), all(b[1] < a[1] and b[1] / b[2] < a[1] / a[2] for a, b, _ in x), True)
check("no wider point lowers Theorem 1's price by over 2%, and the search on rough() ends under the share 67", all(min(b[2], c[2]) > 0.98 * a[2] and max(c[0][3:5]) < 4.2 for a, b, c in x))
check("on the line Q times the count is 2^44 within 0.05 bit", max(r[-1] for r in R.values()) < 0.05)
good, total = sum(a for a, c in seen if c or not CONTROLS), sum(1 for a, c in seen if c or not CONTROLS)
print("\n%d of %d checks hold" % (good, total))
sys.exit(0 if good == (0 if CONTROLS else total) else 1)
