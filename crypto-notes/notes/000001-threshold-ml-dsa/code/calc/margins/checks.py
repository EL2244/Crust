"""Calibration of the core-SVP program, a fresh computation of all stored core-SVP prices, and controls that must fail.

Run: python3 checks.py
"""
import json
import multiprocessing
import os

import _algebraic as algebraic
import _margins as margins
import _model as model
import _price_spec as price_spec

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = [os.path.join(HERE, "_data", f) for f in ("yardstick.json", "short-keys.json", "rime-gyre.json", "hidden.json", "aggregates-seeds.json", "explored.json", "further.json")]
PRINTED = {"ML-DSA-44": (423, 423, 417), "ML-DSA-65": (624, 638, 602), "ML-DSA-87": (863, 909, 868),
           "ML-KEM-512": (406,), "ML-KEM-768": (626,), "ML-KEM-1024": (878,)}


def block(inst):
    r = price_spec.price(inst)["classical"]
    return (r.get("primal") or r["lattice"])["beta"]


print("block sizes against the round-3 specifications")
for name, parts in model.STANDARD.items():
    print(" ", name, "computed", tuple(block(i) for i in parts.values()), "printed", PRINTED[name])
narrow = dict(model.STANDARD["ML-DSA-65"]["mlwe"], secret={"type": "uniform", "eta": 2}, error={"type": "uniform", "eta": 2})
print("control: ML-DSA-65 with eta = 2 misses 624:", block(narrow))
print("Arora-Ge, 64 unknowns, 7 error values (the estimator's example gives 60.6): %.1f" % algebraic.arora_ge(64, 2 ** 40, 7)["bits"])

instances, designs = margins.load(FILES)
stored = json.load(open(os.path.join(HERE, "_data", "prices.json")))
lattice = model.lattice_instances(instances)
with multiprocessing.get_context("fork").Pool() as pool:
    fresh = dict(zip(lattice, pool.map(price_spec.price, lattice.values(), 1)))
differ = [n for n, i in lattice.items() for m in ("classical", "quantum")
          if {a: round(v["bits"], 2) for a, v in fresh[n][m].items()} != stored["core-" + m][model.key(i)]]
print("stored core-SVP prices that differ from a fresh run:", differ, "of", len(lattice))

models = margins.models()
p = margins.Pricer({**instances, "aes": {"kind": "STD", "name": "AES-192"}}, designs, models["gates"])
entry = lambda counts={}, hashes=[], **k: {"counts": counts, "hash": hashes, "terms": [dict(instance="mlwe-65", role="core", **k)]}
price = p.m.price(instances["mlwe-65"])
print("one term has the level of its price: %.2f" % (p.level(entry())[0] - price))
print("control: a loss of 10 bits shows: %.2f" % (p.level(entry(loss={"guess": "10"}))[0] - price))
print("control: a power of 1/2 halves the level, counted from one call: %.2f" % (p.level(entry(power=0.5))[0] - (price + 18) / 2))
print("control: the same with a cap of 2^64 signatures that no term names: %.2f" % (p.level(entry({"Qs": 64}, power=0.5))[0] - (price + 18) / 2))
print("control: its bound still reaches 1 at the price: %.1f" % (p.level(entry(power=0.5))[3] - price))
print("control: a hybrid over 2^64 signatures costs 64 bits: %.2f" % (p.level(entry({"Qs": 64}, loss={"hybrid": "Qs"}))[0] - price))
print("control: under a root, a hybrid over 2^40 is worst at 2^40 calls: %.2f" % (p.level(entry({"Qs": 40}, loss={"hybrid": "Qs"}, power=0.5))[0] - ((price + 58) / 2 - 40)))
print("collisions on 256 bits against NIST's 146: %.1f" % p.level({"terms": [], "hash": [{"log2": "2*Qh - 257"}]})[0])
print("key search on AES-192 against NIST's 207, 181 and 157:",
      ["%.1f" % margins.Pricer(p.instances, designs, models[m]).price("aes") for m in ("gates", "q40", "q64")])
unpriced = [n for n, i in lattice.items() if any(model.key(i) not in m.table for m in models.values())]
print("instances with no stored price:", unpriced)
