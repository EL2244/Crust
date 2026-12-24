"""Table 3 of proofs/glaze-narrower-key.md: the stored prices of narrow keys in ML-DSA-87's shape, attack by attack.

Run: python3 narrow_keys.py
"""
import json
import os
from math import exp, sqrt

import _margins as margins
import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))
KEYS = json.load(open(os.path.join(HERE, "_data", "quoted", "narrow-keys.json")))["instances"]
KEYS["first"] = dict(KEYS["narrow-066"], secret={"type": "gaussian", "sigma": 0.9995}, error={"type": "gaussian", "sigma": 0.6623})  # a line of Table 14 of security/margins.md
LINES = (("first", 1.0, 0.663), ("narrow-half", 0.7, 0.5), ("narrow-045", 0.7, 0.45), ("narrow-ends", 0.6986, 0.4478), ("narrow-043", 0.7, 0.43), ("narrow-042", 0.6, 0.42))
COLUMNS = ("core", "rough", "gates", "q40")
models = margins.models()
prices = lambda i: [models[m].price(i) for m in COLUMNS]
binds = lambda i, m: min(models[m].table[model.key(i)].items(), key=lambda x: x[1])[0]
second = lambda i, m: min(v for a, v in models[m].table[model.key(i)].items() if a.startswith("bdd_mitm_hybrid"))


def at_zero(width):
    """A discrete Gaussian at the centre 0: the chance of a nonzero value, of a size above 1, and the variance."""
    w = {k: exp(-k * k / (2 * width * width)) for k in range(-40, 41)}
    total = sum(w.values())
    return 1 - 1 / total, sum(x for k, x in w.items() if abs(k) > 1) / total, sum(k * k * x for k, x in w.items()) / total


stock, wider = prices(model.STANDARD["ML-DSA-65"]["mlwe"]), prices(model.STANDARD["ML-DSA-87"]["mlwe"])
print("1. widths | Core, Rough, gates, quantum sieve | over ML-DSA-65's instance | what binds in gates | second hybrid: gates (over the price), quantum sieve (over the price)")
for name, a, b in LINES:
    i, p = KEYS[name], prices(KEYS[name])
    print("(%g, %g) | %s | %s | %s | %.2f (%.1f), %.2f (%.1f)" % (a, b, ", ".join("%.2f" % x for x in p), ", ".join("%+.1f" % (x - y) for x, y in zip(p, stock)), binds(i, "gates"),
                                                               second(i, "gates"), second(i, "gates") - p[2], second(i, "q40"), second(i, "q40") - p[3]))
print("(0.7, 0.45) lies %.1f bits under ML-DSA-87's instance in gates" % (wider[2] - prices(KEYS["narrow-045"])[2]))
print("2. at the centre 0: widths | deviation of the first part, as priced | second part: nonzero, variance, density as priced, deviation, sizes above 1")
for name, a, b in LINES[1:]:
    nonzero, large, var = at_zero(b)
    print("(%g, %g) | %.4f, %.4f | %.4f, %.4f, %.4f, %.3f, %.1e" % (a, b, sqrt(at_zero(a)[2]), KEYS[name]["secret"]["sigma"], nonzero, var, KEYS[name]["error"]["p_nonzero"], sqrt(var), large))
print("(0.7, 0.5) at the share of nonzero errors: " + ", ".join("%.2f" % x for x in prices(KEYS["narrow-half-end"])))
print("control: at width 3 the variance is %.4f" % at_zero(3)[2])
