"""Glaze's lasting instances at 2^180 samples of one ring element: their room over ML-DSA-65, and the attack of Arora and Ge.

Run: python3 many_samples.py

An error among d values gives an equation of degree d, and degree D costs binom(n + D, D)^2 (_algebraic.py). The degree is
sought for each d, on as many samples as keep all errors inside with chance 1/2. The floor also covers tries that are
repeated at a lower chance: D is at least d, and more than n samples must lie inside, since n or fewer give no degree in range.
A guess of a coordinate costs a bit or more and takes under 0.02 bit off the floor on narrow errors. Floors are rounded down.
"""
from math import exp, log, log1p

import _algebraic as algebraic
import _margins as margins
import _model as model

SIGNS, NARROW, WIDE = {"type": "cbd", "eta": 1}, {"type": "gaussian", "sigma": 3.2}, {"type": "gaussian", "sigma": 185000}
ROWS = [("engine key, late check", 1024, 8, 132, SIGNS, NARROW), ("engine key, late check", 256, 35, 132, SIGNS, NARROW),
        ("engine key, late check", 1024, 9, 132, SIGNS, NARROW), ("engine key, main form", 1024, 10, 160, SIGNS, NARROW),
        ("engine key, main form", 1024, 11, 160, SIGNS, NARROW), ("engine key, set up on modules", 256, 32, 132, NARROW, NARROW),
        ("engine key, set up on modules", 256, 35, 132, NARROW, NARROW), ("one instance", 256, 43, 175.906, NARROW, NARROW),
        ("one instance", 256, 44, 175.906, NARROW, NARROW), ("own secret", 256, 39, 175.906, NARROW, WIDE),
        ("own secret", 256, 42, 175.906, NARROW, WIDE), ("own secret", 256, 43, 175.906, NARROW, WIDE)]
instance = lambda degree, rank, lq, s, e: {"kind": "MLWE", "n": degree, "l": rank, "log2_k": 180, "q": {"log2": lq}, "secret": s, "error": e}
cost = lambda n, d: algebraic.OMEGA * algebraic.log2_binom(n + d, d)


def outside(sigma):
    """[(d, chance of a value outside the d most likely ones)], up to the largest degree or to 18 deviations (2^-230)."""
    top = min(int(18 * sigma), algebraic.MAX_DEGREE // 2)
    weight = lambda v: exp(-v * v / (2 * sigma * sigma))
    beyond = 2 * sum(weight(v) for v in range(int(20 * sigma), top, -1))
    weights = sorted(weight(v) for v in range(-top, top + 1))
    total = beyond + sum(weights)
    return [(d, (beyond + sum(weights[:len(weights) - d])) / total) for d in range(2, min(len(weights), algebraic.MAX_DEGREE) + 1)]


models = margins.models()
stock = {m: models[m].price(model.STANDARD["ML-DSA-65"]["mlwe"]) for m in ("gates", "core", "rough")}
tails = {s: outside(s) for s in (3.2, 185000)}
print("1. instance, degree, rank | bits over ML-DSA-65's MLWE in Gates; Core; Rough | degree found | cost at degree 401 | floor (values d)")
for name, degree, rank, lq, s, e in ROWS:
    inst = instance(degree, rank, lq, s, e)
    n, m = model.as_lwe(inst)[:2]
    tail = tails[e["sigma"]]
    secret = 3 if s is SIGNS else next(d for d, out in tails[3.2] if n * out < log(2))  # the secret's own range adds n equations
    found = algebraic.best_arora_ge(n, m, tail, secret)["degree"]
    floor = min([(cost(n, d) - n * log1p(-out) / log(2), d) for d, out in tail] + [(cost(n, len(tail) + 2), len(tail) + 2)])
    print("%s, %d, %d | %s | %s | %d | %d (%d)" % (name, degree, rank, "; ".join("%+.1f" % (models[x].price(inst) - stock[x]) for x in stock),
                                                   found or "none up to %d" % algebraic.MAX_DEGREE, cost(n, algebraic.MAX_DEGREE + 1), *floor))
print("   n = 8192 samples of degree 2 beside the range of signs, degree found:", algebraic.arora_ge(8192, 8192, 2, 3)["degree"] or "none up to %d" % algebraic.MAX_DEGREE)
print("2. At 2^10 stores, with 0.17 and 1.43 bits for the factor of the set-ups (variants/lasting_setup_costs.py), in Gates; Core; Rough")
for (name, *row), factor in ((ROWS[0], 0.17), (ROWS[3], 1.43)):
    print("%s | %s" % (name, "; ".join("%+.1f" % (models[x].price(instance(*row)) - stock[x] - 10 - factor) for x in stock)))
print("3. Controls, bounded errors at the ranks 30, 32, 35 and 43 of degree 256: values | log2 equations | degree found, cost")
for d in (5, 9, 11, 13):
    runs = [algebraic.arora_ge(256 * r, 2 ** 188, d) for r in (30, 32, 35, 43)]
    print("%d | %s | %s" % (d, ", ".join("%.1f" % algebraic.log2_binom(256 * r + d, d) for r in (30, 32, 35, 43)),
                            ", ".join("%d, %.1f" % (x["degree"], x["bits"]) for x in runs)))
