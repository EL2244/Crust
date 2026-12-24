"""Levels and gaps that the texts quote beside the tables of security/margins.md, from the entries of _data and the stored prices.

Run: python3 quoted_levels.py
Part 1 serves ideas/test-split/rime-shorter.md and part 2 section 6 of proofs/gyre-links.md.
All figures are estimates by the method of security/margins.md. No price is computed here. As in Table 14 there, a dagger marks an instance on which one attack of
the estimator gave no result.
"""
import os
from math import log2

import _margins as margins
import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")
instances, designs = margins.load([os.path.join(HERE, "_data", n + ".json") for n in NAMES])
models = margins.models()
pricers = {name: margins.Pricer(instances, designs, m) for name, m in models.items()}
named = lambda name: instances[name]["label"] + "\u2020" * any(p.is_partial(name) for p in pricers.values())

print("1. Rime's narrow pieces in ML-DSA-87's format: bits over ML-DSA-65's MLWE and under ML-DSA-87's, in Core, Rough, Gates and with a quantum sieve")
over, below = [], []
for name in ("mlwe-grid87", "mlwe-gauss87-3of5"):
    i = instances[name]
    pair = [[models[m].price(a) - models[m].price(b) for m in ("core", "rough", "gates", "q40")] for a, b in ((i, instances["mlwe-65"]), (instances["mlwe-87"], i))]
    over, below = over + pair[0], below + pair[1]
    print("   %s, widths %s and %s, %.1f in Core: %s | %s" % (named(name), i["secret"]["sigma"], i["error"]["sigma"], models["core"].price(i), *(", ".join("%.1f" % x for x in g) for g in pair)))
print("   in all: %.1f to %.1f over, %.1f to %.1f under" % (min(over), max(over), min(below), max(below)))

print("2. Gyre with many records, at 2^128 calls, 2^40 link seeds and 2^20 parties: log2 of the count of terms | of their sum by a search over 32 bytes | at the price of MLWE in Gates | in Core | in Rough")
for label, count, name in (("two terms for each link seed and each of 25 places", log2(2 * 25) + 40, "ML-KEM-1024"), ("the same at 128 places", log2(2 * 128) + 40, "ML-KEM-1024"), ("identity keys", 20, "ML-DSA-87")):
    print("   %s, %s: %.1f | %.1f | %.1f | %.1f | %.1f" % (name, label, count, count + 128 - 256, *(count + 128 + models[m].hash_cost - models[m].price(model.STANDARD[name]["mlwe"]) for m in ("gates", "core", "rough"))))
