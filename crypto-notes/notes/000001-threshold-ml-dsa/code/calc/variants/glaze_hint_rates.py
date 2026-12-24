"""The curve of hints in Glaze's model of cost (_capped_joint_glaze.py, atlas/joint-test-majority.py) beside the two rules of steering, on ML-DSA-65.

Run: python3 glaze_hint_rates.py            reads _glaze_hint_rates.txt and repeats six keys on four of its rows (about two minutes)
     python3 glaze_hint_rates.py --write    runs 240 keys with 100 attempts each on 21 rows and writes this file (about 1.5 core-hours)

The model reads the chance that the hints fit from a curve, a parabola in the total width under the normal quantile. Its eleven nodes are constants of the
model, and only the curve through them is tested here. Rime's rule (eight challenges) is measured by rime/curves.py. Glaze's rule (64 challenges under a tighter
filter) runs here on the simulation of glaze_format.py, with its limits, for T signers of T and cells of 10 bits. Rows with the same signers share their seeds,
and errors are taken over keys. The last table reads the hint share on Glaze's own rows from glaze_format.out and glaze_format_65_finer.out, from the larger
run where a row has two.
"""
import json
import sys
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import _capped_joint_glaze as GL
import glaze_format as GF

HERE, KEYS, ATTEMPTS, checks = Path(__file__).resolve().parent, 240, 100, []
STORE = HERE / "_glaze_hint_rates.txt"
RUNS = [(12, w) for w in range(20000, 27001, 500)] + [(t, w) for t in (5, 17) for w in (20000, 23000, 26000)]
job = lambda t, width, key, steer=True: ((t, t, t, 122500, width, 1, 0, 7.2, 1.475), key, ATTEMPTS, steer, t)


def shares(jobs):
    with Pool() as pool:
        return np.array([x[1] for x in pool.map(GF.run, jobs, chunksize=1)])


def check(name, holds):
    checks.append(bool(holds))
    print("ok  " if holds else "FAIL", name)


def rows(name, table):
    """(label, width, hint share, its error) for the rows of a stored output of glaze_format.py."""
    found = {}
    for line in (HERE / name).read_text().splitlines()[2:len(table) + 3]:
        head, _, hint, _ = line.split(" | ")
        (label, keys, _), (mean, deviation) = head.rsplit(", ", 2), map(float, hint.split(", ")[:2])
        found[label] = mean, deviation / int(keys) ** .5
    return [(GF.name(r), r[4], *found[GF.name(r)]) for r in table]


if __name__ == "__main__":
    if "--write" in sys.argv:
        found = shares([job(t, w, k) for t, w in RUNS for k in range(KEYS)]).reshape(len(RUNS), KEYS)
        head = "# python3 glaze_hint_rates.py --write\n# signers, total width, then the hint share of each key over %d attempts\n" % ATTEMPTS
        STORE.write_text(head + "".join("%d %d %s\n" % (*run, " ".join("%.4f" % x for x in row)) for run, row in zip(RUNS, found)))
    glaze = {(int(r[0]), int(r[1])): np.array(r[2:], float) for r in map(str.split, STORE.read_text().splitlines()[2:])}
    rime = {w: (p, e) for s, w, p, e in json.loads((HERE.parent / "rime" / "_curves.json").read_text()) if s == 65}
    sys.path.insert(0, str(HERE.parent / "rime"))
    smooth = __import__("_fit").hint_curve(65)[0]
    print("signers, width | curve | Rime's rule, 2,000 attempts; its smooth fit | Glaze's rule, %d keys of %d attempts | less the curve, in points; over it" % (KEYS, ATTEMPTS))
    for t, w in RUNS:
        g, p = glaze[t, w], GL.p_hint(w)
        print("%d, %d | %.4f | %.4f +- %.4f; %.4f | %.4f +- %.4f | %+.2f; %+.1f%%" % (t, w, p, *rime[w], smooth(w), g.mean(), g.std(ddof=1) / KEYS ** .5, 100 * (g.mean() - p), 100 * (g.mean() / p - 1)))
    check("the atlas holds the same nodes", ", ".join(("%.4f" % x)[1:] for x in GL.RATE) in (HERE.parent / "atlas" / "joint-test-majority.py").read_text())
    to_rime, to_glaze = max(abs(smooth(w) - GL.p_hint(w)) for w in range(19000, 28001, 250)), [glaze[run].mean() - GL.p_hint(run[1]) for run in RUNS]
    check("from 19,000 to 28,000 the curve lies within %.4f of the fit to Rime's rule" % to_rime, to_rime < .002)
    check("Glaze's rule lies %+.4f to %+.4f from the curve" % (min(to_glaze), max(to_glaze)), min(to_glaze) > -.005 and max(to_glaze) < .025)
    print("row | width | curve | hint share | share over the curve")
    own = rows("glaze_format.out", GF.ROWS65) + rows("glaze_format_65_finer.out", GF.FINER65)
    for name, w, mean, error in own:
        print("%s | %d | %.3f | %.3f +- %.3f | %+.1f%%" % (name, w, GL.p_hint(w), mean, error, 100 * (mean / GL.p_hint(w) - 1)))
    over = [mean / GL.p_hint(w) - 1 for _, w, mean, _ in own]
    check("on these %d rows the share lies %+.1f%% to %+.1f%% from the curve" % (len(own), 100 * min(over), 100 * max(over)), max(map(abs, over)) < .02)
    some = ((12, 21000), (12, 26000), (5, 23000), (17, 20000))
    again = shares([job(*run, k) for run in some for k in range(6)])
    check("six keys on four rows return the stored shares", np.abs(again - np.concatenate([glaze[run][:6] for run in some])).max() < 1e-4)
    plain = shares([job(12, 23500, k, False) for k in range(4)]).mean()
    check("control: with no steering the share at 23,500 falls to %.2f" % plain, plain < GL.p_hint(23500) / 2)
    print("%d of %d checks hold" % (sum(checks), len(checks)))
    sys.exit(0 if all(checks) else 1)
