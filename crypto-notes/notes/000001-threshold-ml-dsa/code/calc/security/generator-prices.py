"""Table 1 of security/generator.md, and the margins of the generator's instance.

Run: python3 generator-prices.py
The lattice and BKW columns are stored runs of the lattice estimator (_generator_estimator.py).
"""
import importlib
import json
import os
import sys
from math import log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
algebraic, ideal_bkw, coresvp, model = map(importlib.import_module, ("_algebraic", "_bkw", "_coresvp", "_model"))
RUNS = json.load(open(os.path.join(HERE, "_generator_runs.json")))
PRICES = json.load(open(os.path.join(HERE, "..", "margins", "_data", "prices.json")))
CAP, HYBRID = 75, log2(60)


def lattice(run):
    return min(v for a, v in run.items() if a not in ("bkw", "arora-gb"))


def instance(name):
    """The instance, and the number of values of its noise."""
    n, q, noise = name.split()
    w = 16 if noise == "ramp" else int(noise)
    error = {"type": "pmf", "values": list(range(w)), "probs": list(range(w, 0, -1))} if noise == "ramp" else {"type": "uniform", "lo": 0, "hi": w - 1}
    return {"kind": "LWE", "n": int(n), "log2_m": CAP, "q": int(q), "error": error}, w


def ideal(inst):
    return [ideal_bkw.price(inst, last)[0] for last in ("free", "code")]


print("| n, q, noise | Core-SVP (0.265 per unit of its block) | Gates | Groebner | BKW (idealized count) | Linearization: samples; cost |")
blocks = []
for name, run in RUNS.items():
    (core, block), gates = lattice(run["rough"]), lattice(run["default"])[0]
    if name.startswith("ML-"):
        print("| %s | %.1f (%.1f) | %.1f | | %.1f | |" % (name, core, 0.265 * block, gates, run["default"]["bkw"][0]))
        continue
    inst, w = instance(name)
    n, q, variance = inst["n"], inst["q"], model.variance(inst["error"])
    groebner = "%.1f" % algebraic.arora_ge(n, 2 ** CAP, w, w)["bits"] if w <= 32 else ""
    monomials = algebraic.log2_binom(n + w, w)
    print("| %s | %.1f (%.1f) | %.1f | %s | %s (%.1f to %.1f) | %.1f; %.1f |" % (
        name, core, 0.265 * block, gates, groebner, run["default"].get("bkw", ["none"])[0], *ideal(inst), monomials, 2 * monomials))
    blocks.append(abs(block - coresvp.primal(n, log2(q), [(variance ** 0.5, 8 * n)])[0]))

stock = lattice(RUNS["ML-DSA-65"]["default"])[0]
inst = json.load(open(os.path.join(HERE, "..", "margins", "_data", "quoted", "generator-table.json")))["instances"]["table-graupel-generator"]
key = model.key(inst)
least = lambda section: min(PRICES[section][key].values())
print("\nn = 767, ramp: Core %.1f; estimator in gates %.1f, with a quantum sieve %.1f" % (least("core-classical"), least("estimator-default"), least("estimator-default-q")))
print("idealized BKW %.1f to %.1f" % tuple(ideal(inst)))
print("over ML-DSA-65's MLWE in gates (%.1f), after the hybrid of %.1f bits: %.1f at the gates of the row n = 768, %.1f to %.1f by idealized BKW"
      % (stock, HYBRID, *(x - stock - HYBRID for x in (lattice(RUNS["768 769 ramp"]["default"])[0], *ideal(inst)))))
for n in (480, 512):
    print("margin for q = 769^2, n = %d: %.1f" % (n, lattice(RUNS["%d 591361 769" % n]["default"])[0] - stock - HYBRID))
monomials = algebraic.log2_binom(767 + 16, 16)
print("linearization: 2^%.1f samples, %.1f bits over the cap, 2^%.1f operations" % (monomials, monomials - CAP, 2 * monomials))
print("monomials of degree up to 768 in 768 inputs: 2^%.1f" % algebraic.log2_binom(768 + 768, 768))

check = lambda text, ok: print(text + (": ok" if ok else ": FAIL"))
print()
check("the primal formula of the round-3 method meets the stored block sizes within 3", max(blocks) <= 3)
check("the Groebner column meets the estimator's rough runs", all(
    abs(algebraic.arora_ge(int(k.split()[0]), 2 ** CAP, 16, 16)["bits"] - r["rough"]["arora-gb"][0]) < 0.1 for k, r in RUNS.items() if k.endswith(" 16")))
