"""How far the masks of the stateless signer for four parties lie above ML-DSA-65's own MLWE, and how many messages this covers
(proofs/stateless-four.md, section 5, Rung and margin; ideas/test-opened/stateless.md, Limits).

Run: python3 stateless_masks.py
Prices are read from _data/prices.json, each the least over the attacks of its model, and none is computed here. The bits that one
message costs are read from the theorem's entry in _data: four terms for an attempt, 128 attempts in reach, and a factor 4 for a guess
of the corrupt party. A count of messages is the largest power of two at which these terms stay under the MLWE term of one stock key,
if advantage grows in proportion to work.
Keys are dealt. Rough: the 128 is a count for a random hash.
"""
import json
import os
import sys
from math import floor

import _margins as mg
import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))
PRICES = json.load(open(os.path.join(HERE, "_data", "prices.json")))
instances, designs = mg.load([os.path.join(HERE, "_data", "rime-gyre.json")])
SETTINGS = (("core-classical", "core-SVP"), ("core-quantum", "core-SVP, quantum"), ("estimator-default", "gates"), ("estimator-default-q", "gates, quantum sieve"))
ENTRY, NAME = "stateless-four-masks", "mlwe-stateless-mask"
MASK, KEY = instances[NAME], model.STANDARD["ML-DSA-65"]["mlwe"]
ok = []


def check(name, holds):
    ok.append(bool(holds))
    print("ok  " if holds else "FAIL", name)


def least(setting, inst):
    return min(PRICES[setting][model.key(inst)].values())


def bits(adaptive, oracle="ROM"):
    """The loss on the masks at one message, on dealt keys."""
    d = next(d for d in designs if d["id"] == ENTRY and d["model"] == oracle and not mg.is_strong(d))
    env = {**d["counts"], "Qs": 0, "Ad": adaptive}
    env.update({k: mg.ev(d["let"][k], env) for k in ("Qa", "Gk", "gs")})
    return mg.total(next(t for t in d["terms"] if t["instance"] == NAME)["loss"], env)


def printed(start, columns):
    """Cells of the row of tables.out that begins with these words."""
    row = next(x for x in open(os.path.join(HERE, "tables.out"), encoding="utf-8") if x.startswith("| " + start))
    return [row.split("|")[c].strip() for c in columns]


values = lambda d: d["hi"] - d["lo"] + 1
static, adaptive = bits(0), bits(1)
print("Masks on %d and %d values, %.0f bits for a message, %.0f under adaptive corruption" % (values(MASK["secret"]), values(MASK["error"]), static, adaptive))
print("model: masks; key; gap; log2 of the messages covered, static and adaptive")
gap = {}
for setting, title in SETTINGS:
    a, b = least(setting, MASK), least(setting, KEY)
    gap[setting] = a - b
    print("  %s: %.1f; %.1f; %.1f; %d and %d" % (title, a, b, a - b, floor(a - b - static), floor(a - b - adaptive)))
print("Bits fewer in gates than in core-SVP, classical and quantum: %.1f and %.1f" % (gap["core-classical"] - gap["estimator-default"], gap["core-quantum"] - gap["estimator-default-q"]))
masks = ["%.1f" % least(s, MASK) for s in ("core-classical", "estimator-default", "estimator-default-q")]
key = ["%.1f" % least(s, KEY) for s, _ in SETTINGS]
check("the prices of the masks meet their row among the instances of tables.out", masks == printed(MASK["label"] + " | 1,280 unknowns", (4, 6, 7)))
check("control: they do not meet the row of Nunatak's masks", masks != printed("Nunatak's masks | 1,280 unknowns", (4, 6, 7)))
check("the prices of the key meet its row among the standards", key == printed("ML-DSA-65, MLWE |", (4, 5, 7, 8)))
check("control: they do not meet the row of ML-KEM-768", key != printed("ML-KEM-768, MLWE |", (4, 5, 7, 8)))
check("the bound against quantum queries has the same bits on the masks", (bits(0, "QROM"), bits(1, "QROM")) == (static, adaptive))
ratio = lambda a, b, i: least(a, i) / least(b, i)
check("quantum prices in core-SVP are the classical ones times 0.265/0.292", all(abs(ratio("core-quantum", "core-classical", i) - 0.265 / 0.292) < 1e-4 for i in (MASK, KEY)))
check("control: prices with a quantum sieve in gates are not", all(abs(ratio("estimator-default-q", "estimator-default", i) - 0.265 / 0.292) > 1e-2 for i in (MASK, KEY)))
print("%d of %d checks hold" % (sum(ok), len(ok)))
sys.exit(0 if all(ok) else 1)
