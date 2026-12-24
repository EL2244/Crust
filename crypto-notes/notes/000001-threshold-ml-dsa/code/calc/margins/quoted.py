"""The stored prices of the instances in _data/quoted/: those that the text quotes beside the tables of security/margins.md.

Run: python3 quoted.py

A dagger marks a price for which some attack gave no result.
"""
import glob
import json
import os
from math import log2

import _margins as margins
import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))
PRICES = json.load(open(os.path.join(HERE, "_data", "prices.json")))
models = margins.models()


def shape(i):
    if i["kind"] in ("MSIS", "SIS"):
        rows, cols, _, bound, norm = model.as_sis(i)
        return "SIS %d x %d, %s norm %.0f" % (rows, cols, norm, bound)
    n, m, _, secret, error = model.as_lwe(i)
    widths = lambda parts: "/".join("%.3g" % model.variance(d) ** 0.5 for d, _ in parts)
    return "LWE %d, 2^%.1f samples, widths %s; %s" % (n, log2(m), widths(secret), widths(error))


def least(section, key, setting=None):
    row = section.get(key)
    if not row:
        return "-"
    attack = min(row, key=row.get)
    partial = "\u2020" if key in PRICES.get("partial", {}).get(setting, {}) else ""
    return "over 500" if row[attack] >= 9999 else "%.2f %s%s" % (row[attack], attack.replace("estimator ", ""), partial)


for path in sorted(glob.glob(os.path.join(HERE, "_data", "quoted", "*.json"))):
    print("## " + os.path.basename(path)[:-5])
    print("| Instance | Shape | log2 q | Core | Core, quantum | Rough | Gates | Quantum sieve | Block |")
    print("|-|-|-|-|-|-|-|-|-|")
    for name, i in json.load(open(path))["instances"].items():
        if i["kind"] in ("STD", "SYM"):
            continue
        k = model.key(i)
        print("| %s | %s | %.1f | %s | %s | %s | %s | %s | %s |" % (
            i["label"], shape(i), model.log_q(i), least(models["core"].table, k), least(PRICES["core-quantum"], k),
            least(models["rough"].table, k, "rough"), least(models["gates"].table, k, "default"),
            least(models["q40"].table, k, "default-q"), PRICES["block-size"].get(k) or "-"))
    print()
