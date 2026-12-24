"""Levels of Glaze on a lasting engine key under a guess of the corrupt set, from the entries of _data and the stored prices.

Run: python3 lasting_levels.py
It serves proofs/glaze-lasting-adaptive.md and proofs/glaze-lasting-samples-adaptive.md. All figures are bits in gates beside one ML-DSA-65 key,
estimated by the method of security/margins.md, for classical queries. No price is computed here. A dealt key pays 0.03 bit for deals that fail the key check,
and a generated key is read after one run of key generation. A row is read on the cell of its class, whose constants cover all rows that a key of the class may list.
Where a hash term counts, the level is found to within 0.02 bit. A dagger marks an instance on which one attack of the estimator gave no result.
"""
import os
import re
import sys
from math import comb, log2, sqrt

import _margins as margins

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")
instances, designs = margins.load([os.path.join(HERE, "_data", n + ".json") for n in NAMES])
gates = margins.Pricer(instances, designs, margins.models()["gates"])
stock, good = margins.yardstick(gates, False), []
POOL, SAMPLES = "glaze-lasting-pool", "glaze-lasting-samples"
CELLS = {142: dict(T=17, h=4, w2=.45), 149: dict(T=17, h=4, w2=.663), 203: dict(T=17, N=25, h=0, w2=.663),
         147: dict(T=13, h=3, w2=.45), 211: dict(T=7, h=0, w2=1.475)}
FALLS, CAP = dict(fall=1, rk=1), dict(Rs=10, ns=10)  # the guess, at ranks 35 and 42; 2^10 set-ups and stores
MERGED = 194.9  # a false tossed proof on merged blocks, by row a of Table 2 there; the entry holds the figure for key blocks


def cell(name, row):
    hit, = [d for d in designs if d["id"] == name and d["model"] == "ROM" and all(d["setting"].get(k) == v for k, v in CELLS[row].items())]
    return hit


margin = lambda d, over, only=None: gates.level(d, over, only)[0] - stock
named = lambda x: x[6:] if x.startswith("hash: ") else instances[x]["label"] + "\u2020" * gates.is_partial(x)
binds = lambda d, over: gates.level(d, over)[2]
keys = lambda d, over, only=None: "%+.3f; %s" % (margin(d, dict(over, dealt=1), only), "%+.3f" % margin(d, over, only) if d["setting"]["h"] else "none")


def check(text, holds):
    good.append(holds)
    print(("ok   " if holds else "FAIL ") + text)


def three_terms(e):
    """The level of 2 Q^2 2^-384 + Q 2^-e + Q C(25, 16) 2^-215 alone: the work at which it reaches 1."""
    c = 2 ** (191.5 - e) + comb(25, 16) * 2 ** (191.5 - 215)
    return 191.5 + log2((sqrt(c * c + 4) - c) / 2) + gates.m.hash_cost - stock


print("One stock key: %.3f bits. Each pair is for a dealt key; a generated one" % stock)
print("1. The whole bound on row 149, the wider key, under the guess. proof | one set-up, with the term that binds | 2^10 set-ups and stores")
pool, toss = cell(POOL, 149), dict(FALLS, toss=1)
merged = dict(pool, let=dict(pool["let"], eL=MERGED))
FORMS = (("plain", pool, FALLS), ("tossed, with key blocks", pool, toss), ("tossed, on merged blocks", merged, toss), ("samples", cell(SAMPLES, 149), FALLS))
for name, d, over in FORMS:
    print("   %s | %s" % (name, " | ".join("%s (%s)" % (keys(d, x), named(binds(d, x))) for x in (over, {**over, **CAP}))))
errors = [gates.env(d, None, over)["eL"] for _, d, over in FORMS[:3]]
check("collisions on 48 bytes, rows of honest pairs under the guess and false proofs at 2^-%.1f, 2^-%.1f and 2^-%.1f a call give %+.2f, %+.2f and %+.2f by themselves"
      % (*errors, *map(three_terms, errors)), all(abs(three_terms(e) - margin(d, over)) < .02 for e, (_, d, over) in zip(errors, FORMS)))
check("control: at ranks 32 and 39 the engine key binds, at %s on the pool and %s on samples" % tuple(keys(d, dict(fall=1)) for d in (pool, FORMS[3][1])),
      all(binds(d, dict(fall=1)) == "mlwe-glaze-lasting-late" and margin(d, dict(fall=1)) < 0 for d in (pool, FORMS[3][1])))

print("2. The terms of the core alone, after one set-up. row, T of N, instance | static | under the guess, on the pool | on samples | on the pool with g = T - 2")
for r in CELLS:
    d, s = cell(POOL, r), cell(POOL, r)["setting"]
    print("   %d, %d of %d, %s | %s" % (r, s["T"], s["N"], named(s["inst"]), " | ".join(keys(e, over, "core") for e, over in ((d, {}), (d, FALLS), (cell(SAMPLES, r), FALLS), (d, dict(FALLS, gf=1))))))
print("   row 142 at 2^10 set-ups and stores: %s" % keys(cell(POOL, 142), {**FALLS, **CAP}, "core"))
check("on each row and in both forms the guess takes log2 C(N, T - 1) bits from the core",
      all(abs(margin(d, {}, "core") - margin(d, FALLS, "core") - log2(comb(d["setting"]["N"], d["setting"]["T"] - 1))) < .01 for d in (cell(e, r) for e in (POOL, SAMPLES) for r in CELLS)))
table = open(os.path.join(HERE, "tables.out")).read()
for entry, name, fall in ((POOL, "late check", dict(fall=1)), (SAMPLES, "by one sample", dict(fall=1))):  # both lines read the specified ranks
    line = re.search(name + r" \| corruption is static .*\| ([\d.]+) to ([\d.]+) \|", table).groups()
    check("row 142 meets the line of tables.out on the form '%s', %s to %s" % (name, *line), line == tuple("%.1f" % (stock + margin(cell(entry, 142), over)) for over in ({}, fall)))
sys.exit(0 if all(good) else 1)
