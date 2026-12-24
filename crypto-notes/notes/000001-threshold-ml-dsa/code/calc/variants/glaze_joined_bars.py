#!/usr/bin/env python3
"""The bars of the test of a file in Tables 5 and 7 of proofs/glaze-joined.md, against the expected count of passes among 1,024 trials.
Run: python3 glaze_joined_bars.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few seconds)

A trial passes if the hints and the box on polynomial 0 pass, and a deviation is that of a binomial count. The expected count is taken in two ways, both for normal noise.
The model of _glaze_joined.py fits the hints to three files and takes the offset on polynomial 0 as normal with a deviation of 41,400, fitted to a measured pass.
The crate's own rule on three other files gives the pass with no fit, on 6,000 picks a row, with the error of its hint pass (code/glaze/joined/runs/rows.txt).
Both are checked on counts of the crate's test on four more files for each format (runs/bars.txt), whose mean has a standard error of half a deviation.
Control: under the steering of the baseline (8 centrings, 6 moves) the expected count misses the three deviations, and the counts, on each row.
"""
from _glaze_joined import *

TRIALS = 1024
crate = {int(x[0]): (float(x[-1]), float(x[7])) for x in measured.report("rows.txt")}
counts = {}
for line in open(os.path.join(HERE, "..", "..", "glaze", "joined", "runs", "bars.txt")):
    if m := re.fullmatch(r"row (\d+), seed \d+: (\d+) against (\d+)\n", line):
        counts.setdefault(int(m[1]), []).append((int(m[2]), int(m[3])))

model = lambda r, rule=RULE: hints(r.fmt, rule, r.dev2, r.dev0) * boxes(r.fmt, r.dev1)[0]
dev = lambda p: sqrt(TRIALS * p * (1 - p))
room = lambda p, bar: (TRIALS * p - bar) / dev(p)

ok, rooms, squares = True, [], np.zeros(2)
print("row | bar | model: expected count, deviation, room in deviations | crate's rule: expected count and its error, room, chance to miss the bar"
      " | counts; their mean less each expected count, in standard errors | control: room; the same difference")
for r in ROWS + NARROWER:
    (own, err), fit, old, seen = crate[r.no], model(r), model(r, OLD_RULE), [x for x, _ in counts[r.no]]
    off = lambda p: (np.mean(seen) - TRIALS * p) / (dev(p) / sqrt(len(seen)))
    good = ({b for _, b in counts[r.no]} == {r.bar} and len(seen) == 4 and min(seen) >= r.bar and min(room(fit, r.bar), room(own - 3 * err, r.bar)) > 3 > room(old, r.bar)
            and max(abs(off(fit)), abs(off(own))) < 3 < off(old))
    ok, rooms, squares = ok and good, rooms + [(room(fit, r.bar), room(own, r.bar))], squares + np.square([off(fit), off(own)])
    print("%s %d %s | %d | %.1f, %.1f, %.2f | %.1f +- %.1f, %.2f, %.0e | %s; %+.1f, %+.1f | %.2f; %+.1f" % (
        "ok   " if good else "FAIL ", r.no, r.name, r.bar, TRIALS * fit, dev(fit), room(fit, r.bar), TRIALS * own, TRIALS * err, room(own, r.bar), stats.binom.cdf(r.bar - 1, TRIALS, own),
        ", ".join(map(str, seen)), off(fit), off(own), room(old, r.bar), off(old)))
for name, part in (("Table 5", rooms[:len(ROWS)]), ("Table 7", rooms[len(ROWS):])):
    print("%s: room of %.2f to %.2f deviations by the model, and %.2f to %.2f by the crate's rule" % (name, *np.percentile(part, (0, 100), 0).T.flat))
ok = ok and squares.max() < stats.chi2.isf(0.001, len(rooms))
print("the squared differences sum to %.1f and %.1f on %d rows" % (*squares, len(rooms)))
print("all conditions and controls hold" if ok else "A CONDITION OR A CONTROL FAILS")
sys.exit(0 if ok else 1)
