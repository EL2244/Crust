"""The close-estimate curve and an overspent budget, from the stored prices of _data/quoted/leak-levels.json.

Run: python3 curve.py
"""
import json
import os

import _margins as margins
import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))
blocks = json.load(open(os.path.join(HERE, "_data", "prices.json")))["blocks"]["rough"]
quoted = json.load(open(os.path.join(HERE, "_data", "quoted", "leak-levels.json")))["instances"]
models, stock = margins.models(), model.STANDARD["ML-DSA-65"]["mlwe"]

print("point: the estimator's primal block size; Rough and Gates, each with its distance from a stock key")
for name, i in quoted.items():
    if name.startswith("curve"):
        primal = min(b for a, b in blocks[model.key(i)].items() if a.startswith("usvp"))
        print(" ", i["label"], primal, *("%.1f (%+.1f)" % (models[m].price(i), models[m].price(i) - models[m].price(stock)) for m in ("rough", "gates")))
print("Whiteout, set Narrow: bits lost from 1 to 2, 2 to 4 and 4 to 8 times the budget")
for m in ("core", "rough", "gates"):
    p = [models[m].price(quoted["whiteout-narrow-%d" % k]) for k in (1, 2, 4, 8)]
    print(" ", m, *("%.1f" % (a - b) for a, b in zip(p, p[1:])))
