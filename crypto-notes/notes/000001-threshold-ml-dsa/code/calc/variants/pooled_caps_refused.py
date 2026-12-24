"""Shares of keys that the caps on a spectrum refuse, on the rows of the ranked rule and on the row of the mirrored pick.

Run: python3 pooled_caps_refused.py   (under a minute on four cores)
The model is that of pooled_pick_keys.py: normal coefficients, a union over all rests, the top read 165 steps and the deviation eight steps under their caps, and 3,000 draws for each proposal.
Deviations and v of part 1 are read from pooled_pick_costs.out, and the row of part 2 is that of pooled_rounds_rows.py.
Controls: the model returns the chances that pooled_pick_keys.out prints for 87; 17 of 25 and, with no margins under the caps, the share that pooled_rounds_rows.out prints; a deviation of 0.38, or 0.3% less v, refuses over one key in a thousand on the row 87, 17 of 25."""
import re
from math import log2
from multiprocessing import Pool
from pathlib import Path

from pooled_pick_keys import ALL, F87, ROWS, Design, exact, make, peak, under

here = Path(__file__).resolve().parent
NAMES = {"65, 7 of 10": 0, "65, 13 of 19": 2, "65, 17 of 17": 1, "65, 17 of 25": 7, "87, 17 of 25": 3, "87, 17 of 25, two blocks": 6, "87, 17 of 25, fours": 4, "87, 17 of 25, triples": 5}
PRICED = {x[0]: (int(x[1]), int(x[2]), float(x[3])) for x in re.findall(r"  (.*) \((\d+), (\d+)\): ([\d.]+), ", (here / "pooled_pick_costs.out").read_text())}
MIRROR = ("87 narrower; 17 of 25", F87, (700, 450), 17, 25, 105000, 23000, None, 0.0435, ALL)


def ranked(name, scale=1):
    r = ROWS[NAMES[name]]
    return (*r[:5], *PRICED[name][:2], r[7], scale * PRICED[name][2], r[9])


def job(x):
    """Steps, the mean over its expectation, and the chances that one rest fails the sum, the deviation (with its error), the top and the sizes."""
    r, dev, top, floor, margins = x
    d = make(r)
    y = d.weighed(under(d, dev) if margins else dev, 1, 3000)
    return d.steps, d.phi, d.mean_fails(max(floor, d.floor)), *y, peak(d, top) if margins else d.top_fails(top), 2 ** d.sizes_fail()


if __name__ == "__main__":
    jobs = [(ranked(x), 0.4, 5.4, 0, True) for x in NAMES] + [(MIRROR, 0.385, 4.7, 0.501, m) for m in (False, True)] + [(ROWS[3], 0.4, 5.4, 0, True), (ranked("87, 17 of 25"), 0.38, 5.4, 0, True), (ranked("87, 17 of 25", 0.997), 0.4, 5.4, 0, True)]
    with Pool(4) as pool:
        out = pool.map(job, jobs, 1)
    caps = lambda r, y: r[9] * (y[3] + y[5])
    print("1. Row; deviations; v | mbar in steps, over the mean | keys that the sum refuses, % | one rest fails, log2: deviation 0.4 (standard error), top 5.4 | keys that these two caps refuse, %")
    for name, (r, *_), y in zip(NAMES, jobs, out):
        print("  %s; %d, %d; %.3f | %d, %.3f | %.2f | %.1f (%.0f%%), %.1f | %.4f" % (name, *r[5:7], r[8], *y[:2], 100 * r[9] * y[2], log2(y[3]), 100 * y[4] / y[3], log2(y[5]), 100 * caps(r, y)))
    large = [r[9] * (y[3] + 3 * y[4] + y[5]) for (r, *_), y in zip(jobs[:8], out) if r[3:5] == (17, 25)]
    print("   mbar is %.2f to %.2f times the mean; at 17 of 25 the two caps refuse at most %.3f%% of the keys, at three standard errors over the sample" % (min(y[1] for y in out[:8]), max(y[1] for y in out[:8]), 100 * max(large)))
    share = [ALL * (y[2] + y[3] + y[5] + y[6]) for y in out[8:10]]
    most = share[1] + 3 * ALL * out[9][4]
    print("2. The mirrored row, caps (0.385, 4.7, 0.5): keys refused %.2f%% with no margins and %.2f%% with them (standard error %.2f), %.2f points more; log2 R' %.3f, and %.3f at three standard errors"
          % (100 * share[0], 100 * share[1], 100 * ALL * out[9][4], 100 * (share[1] - share[0]), -log2(1 - share[1]), -log2(1 - most)))
    was = re.search(r"87; 17 of 25: .*? \| -[\d.]+, (-[\d.]+) \(\d+%\), (-[\d.]+)", (here / "pooled_pick_keys.out").read_text()).groups()
    printed = float(re.search(r"87 narrower.*\| ([\d.]+)%", (here / "pooled_rounds_rows.out").read_text())[1])
    seen, tight, lower = ("%.1f" % log2(out[10][3]), "%.1f" % log2(out[10][5])), caps(jobs[11][0], out[11]), caps(jobs[12][0], out[12])
    print("controls: 87; 17 of 25 of the plain rule gives %s and %s, as stored: %s; the share with no margins is as stored: %s; on 87, 17 of 25 a deviation of 0.38 refuses %.2f%%, and 0.3%% less v %.3f%%" % (*seen, seen == was, "%.2f" % (100 * share[0]) == "%.2f" % printed, 100 * tight, 100 * lower))
    ok = seen == was and abs(100 * share[0] - printed) < 0.006 and max(large) < 0.001 < min(tight, lower) and -log2(1 - most) < 0.07
    print("ok" if ok else "FAIL")
    raise SystemExit(0 if ok else 1)
