"""The measured pass of a centred row (_centred.py) on the rows of specs/glaze-centred.md and beside two other models.

Run: python3 centred_pass.py
These two models draw the residuals of nearest plane from an assumed profile (steered_hints.py). One has three widths, an offset of 34,000 and a first polynomial
narrower by 3% (_capped_joint_glaze.py). The other has a row of 50,000 and charges no offset.
"""
import sys
from math import hypot, log, sqrt
from pathlib import Path

from scipy.special import ndtr

import _capped_joint_glaze as GL
import _centred as CE
from capped_joint import logit_fit

ROOT, checks = Path(__file__).resolve().parents[3], []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name)
cells = lambda name: [[x.strip() for x in line.split("|")[1:-1]] for line in (ROOT / name).read_text().splitlines()]
ROWS = {int(c[0]): [int(x.replace(",", "")) for x in c[3:9]] for c in cells("specs/glaze-centred.md") if len(c) == 12 and c[0].isdigit() and int(c[0]) <= 21}
measured = lambda d1, d2, d0: float(CE.hints(d2, d0) * CE.box(d1))
fitted = lambda d1, d2, d0: float(ndtr(GL.cen((d2, d0)))) * CE.inside(d1) ** 1024 * CE.inside(hypot(.97 * d1, 34000)) ** 256
other = logit_fit([(23000, .9918), (25000, .9648), (27000, .8930), (29000, .7554), (31000, .5659), (33000, .3663), (35000, .2023), (37000, .0938)])
def pad(no, cap):
    t, d1, d2, d0 = ROWS[no][:4]; cell, wide = (8380417 / 2 ** 11) ** 2 / 12, 1 + .0315 * (.28 / log(2) - .3)
    v, v0 = d2 * d2 / t - cell, d0 * d0 / t - cell; one, two = 1280 * t * (7.2 * wide / d1) ** 2, 256 * (1.475 * wide) ** 2 * (5 / v + 1 / v0)
    squared = 49 * (one + two) * cap(GL.cap(t), one / (one + two), v / v0)
    return sqrt(max(squared * GL.ETA / (1 - max(1200 ** 2 / v, 32 * 1183 ** 2 * t / d1 ** 2)), squared + .016 ** 2))

print("row | deviations | the format passes: measured; assumed profile")
for no, r in ROWS.items(): print("%d | %d; %d; %d | %.3f; %.3f" % (no, *r[1:4], measured(*r[1:4]), fitted(*r[1:4])))
off = lambda cap: [1e4 * pad(no, cap) / ROWS[no][4] - 1 for no in range(17, 22)]
print("B of rows 17 to 21 against the table, with the raised cap and with the cap at two widths:", *("; ".join("%+.2f%%" % (100 * x) for x in off(cap)) + " |" for cap in (CE.raised, lambda cap, load, wide: cap)))
check("the raised cap returns B of rows 17 to 21 within 0.2%", max(map(abs, off(CE.raised))) < .002)
check("control: the cap at two widths falls short of each by more", max(off(lambda cap, load, wide: cap)) < -.002)
print("\nat a row of 50,000: deviations of the first part and of five rows | measured; assumed profile; the model with no offset")
for d1, d2 in ((115000, 24000), (120000, 26000), (125000, 27000), (130000, 28000), (132500, 29000), (135000, 30000), (137500, 31000)):
    print("%d; %d | %.3f; %.3f; %.3f" % (d1, d2, measured(d1, d2, 50000), fitted(d1, d2, 50000), other(d2) * CE.inside(d1) ** 1280))
gaps = {(d2, d0): 100 * float(CE.hints(d2, d0) - ndtr(GL.cen((d2, d0)))[()]) for d2 in GL.h5[:6] for d0 in GL.h0[:5]}
print("\nthe hints pass more often as measured than on the assumed profile: by %.1f to %.1f points at the 30 points that both grids hold" % (min(gaps.values()), max(gaps.values())))
print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
