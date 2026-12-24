"""Two rules for choosing the widths of a Gaussian key in ML-DSA-65's shape, beside the prices.

Run: python3 level_rule.py

1. The broken line of variants/_rime_capped.py, widened by 3.15% for each bit lost beyond 0.6, against the stored prices in gates.
2. The pairs of widths for wrapped and staged nonces, which are to be as hard as (7.2, 1.475) in core-SVP.
"""
import os
from math import exp, log, log2

import numpy as np
from scipy.optimize import brentq

import _coresvp as coresvp
import _margins as margins
import _model as model

LINE = ((1.40, 7.9), (1.45, 7.43), (1.475, 7.2), (1.70, 5.13), (2.65, 2.65))  # second width, first width
SLOPE, FREE = 0.0315, 0.6
RAYS = (((7.2, 1.475), (7.5199, 1.5399)), ((7.2, 1.475), (8.2, 1.6821)), ((5.14, 1.7), (5.44, 1.8)), ((2.65, 2.65), (2.8, 2.8)))
EQUAL = ((38.61, .6), (27.48, .7), (20.9, .8), (16.63, .9), (13.69, 1.), (11.55, 1.1), (9.93, 1.2), (8.68, 1.3), (7.2, 1.475), (5.66, 1.7), (4.43, 2.), (3.62, 2.3), (3.07, 2.582))

STOCK = model.STANDARD["ML-DSA-65"]["mlwe"]
gates = margins.models()["gates"]
price = lambda a, b: gates.price(dict(STOCK, secret={"type": "gaussian", "sigma": a}, error={"type": "gaussian", "sigma": b}))
line = lambda b: exp(np.interp(log(b), [log(x) for x, _ in LINE], [log(y) for _, y in LINE]))
factor = lambda a, b: brentq(lambda f: a / f - line(b / f), 0.1, 99)
over = lambda a, b, slope=SLOPE: price(a, b) - (FREE + (factor(a, b) - 1) / slope) - gates.price(STOCK)

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_data")
NAMES = ("short-keys", "rime-gyre", "hidden", "explored", "further", "widths", "quoted/narrow-keys")
keys = [i for i in margins.load([os.path.join(DATA, f + ".json") for f in NAMES])[0].values()
        if all(i.get(x) == STOCK[x] for x in ("kind", "n", "k", "l", "q")) and i["secret"]["type"] == i["error"]["type"] == "gaussian" and model.key(i) in gates.table]
lost = lambda a, b: FREE + (factor(a, b) - 1) / SLOPE
pairs = sorted({(i["secret"]["sigma"], i["error"]["sigma"]) for i in keys}, key=lambda p: p[::-1])
near = [(a, b) for a, b in pairs if 1.395 < b / factor(a, b) < 2.655 and -0.1 < lost(a, b) < 5.5]  # all priced pairs over the line's span
used = [p for p in near if 0.5 < lost(*p) < 3]

print("1. pair | factor over the line | bits that the rule lets it lose | price in gates | price less these bits, over ML-DSA-65's instance")
for a, b in near:
    print("(%.4g, %.4g) | %.4f | %.2f | %.2f | %+.2f" % (a, b, factor(a, b), lost(a, b), price(a, b), over(a, b)))
for name, ps in (("with 0.5 to 3 bits lost", used), ("in all", near)):
    print("%d pairs %s lie from %+.2f to %+.2f" % (len(ps), name, min(over(*p) for p in ps), max(over(*p) for p in ps)))
print("widening for one bit, between priced pairs on one ray: " + ", ".join("%.1f%%" % (100 * (factor(*y) / factor(*x) - 1) / (price(*y) - price(*x))) for x, y in RAYS))
print("control: at half the slope the lowest pair lies at %+.2f" % min(over(*p, SLOPE / 2) for p in used))
print("2. pair | core-SVP: primal (block size), dual")
core = lambda a, b: coresvp.lwe(1280, log2(model.Q), [(a, 1280), (b, 1536)], "classical")
for a, b in EQUAL:
    r = core(a, b)
    print("(%g, %g) | %.1f (%d), %.1f" % (a, b, r["primal"]["bits"], r["primal"]["beta"], r["dual"]["bits"]))
print("control: (10.4, 1.1), a tenth narrower in the first part, has %.1f" % core(10.4, 1.1)["dual"]["bits"])
