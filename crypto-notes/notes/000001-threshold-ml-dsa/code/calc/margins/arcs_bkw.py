"""Coded BKW on the generator on wide arcs, beside its lattice prices.

Run: python3 arcs_bkw.py
"""
import json
import os

import _bkw as bkw
import _model as model

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_data")
read = lambda *path: json.load(open(os.path.join(DATA, *path)))
prices, arcs = read("prices.json"), read("quoted", "rings-arcs.json")["instances"]["arcs-generator"]

for setting in ("default", "default-q"):
    row = prices["estimator-" + setting][model.key(arcs)]
    print("lattice attacks, %s: %.1f (%s)" % (setting, min(row.values()), min(row, key=row.get)))
print("idealized count of _bkw.py, with a code as the last step: %.1f (m %.1f, t %d, p %d, k %d)" % bkw.price(arcs, "code"))
