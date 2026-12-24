"""The yardsticks and Table 1 of security/generator-rings.md, and the charge for odd conductors on other rings.

Run: python3 rings.py
All prices are for the primal attack. Block sizes come from _coresvp.py, the gates are the estimator's stored
prices of this attack, and _modules.py holds the prediction for module-lattice reduction.
"""
import json
import os
from itertools import product
from math import exp, log, log2, prod, sqrt

from scipy.optimize import minimize_scalar

import _coresvp as coresvp
import _model as model
import _modules as modules

HERE = os.path.dirname(os.path.abspath(__file__))
load = lambda name: json.load(open(os.path.join(HERE, "_data", name)))
PRICES = load("prices.json")
RINGS = load("quoted/rings-arcs.json")["instances"]
LARGE, SMALL, N, C = 197120, 197120 // 5, 61440, coresvp.EXPONENT["classical"]


def primal(inst, lq=None):
    n, _, own, secret, error = model.as_lwe(inst)
    return coresvp.primal(n, lq or own, model.widths(secret, error))


def block(inst, lq=None):
    return primal(inst, lq)[0]


def gates(inst):
    return PRICES["estimator-default"][model.key(inst)]["usvp"]


def largest(inst, enough):
    """The largest modulus, to a tenth of a bit, at which the block size is enough."""
    lo, hi = 8000, 12000
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if enough(block(inst, mid / 10)) else (lo, mid)
    return lo / 10


print("## controls on the paper's figures")
print("conductor 16 at block size 400 (printed +11.2 to +12.6): %+.1f to %+.1f" % tuple(b - 400 for b in modules.matching(400, 16)))
twice = [modules.brentq(lambda b: modules.slope(b, 16, low) + 2 * log(2) / b / (b - 8) - 2 * modules.lgh(400) / 399, 400, 500) - 400 for low in (True, False)]
print("the same with 32 roots of unity counted for 16: %+.1f to %+.1f" % tuple(twice))
print("conductor 3 at block size 380 (printed: a gain of 20): %+.1f to %+.1f" % tuple(b - 380 for b in modules.matching(380, 3)))

print("## control: block sizes against the estimator's stored runs of the primal attack")
for name, i in RINGS.items():
    if name.startswith("ring-"):
        stored = PRICES["blocks"]["default"][model.key(i)]["usvp"]
        print("%s: block %d, stored %d; core %.1f; gates %.2f" % (i["label"], block(i), stored, C * block(i), gates(i)))
        assert abs(block(i) - stored) <= 1

print("## yardsticks at degree 61,440")
scaled, stock = 1199 * N / 65536, block(model.STANDARD["ML-DSA-65"]["mlwe"])
print("1,199 bits at degree 65,536: block %d, %.1f bits" % (block(RINGS["ring-guidelines"]), C * block(RINGS["ring-guidelines"])))
print("scaled: %.1f bits of modulus, block %d, %.1f bits" % (scaled, block(RINGS["ring-uniform"], scaled), C * block(RINGS["ring-uniform"], scaled)))
for name in ("ring-uniform", "ring-sk"):
    plain = largest(RINGS[name], lambda b: b >= stock)
    ends = [largest(RINGS[name], lambda b: modules.best(b, LARGE)[end] >= stock) for end in (0, 1)]
    print("%s: block size %d up to %.1f bits, and up to %.1f to %.1f after the prediction" % (RINGS[name]["label"], stock, plain, *ends))
print("subfields at block size 715:", ", ".join("%d: %.0f to %.0f" % (c, *modules.matching(715, c)) for c in (5, 7, 11, 20, 28, 35, 55, 77, 140)))

print("## Table 1: bits of modulus | block | core | gates | subfield, its block sizes | core for modules")
for name, i in RINGS.items():
    if name.startswith("ring-") and name != "ring-guidelines":
        b = block(i)
        low, high, c = modules.best(b, LARGE if i["n"] == N else SMALL)
        print("%s | %.1f | %d | %.1f | %.2f | %d, %.0f to %.0f | %.1f to %.1f" % (i["label"], model.log_q(i), b, C * b, gates(i), c, low, high, C * low, C * high))

print("## errors by the standard's method, in the tensor basis")
# The covariance is the product of I + J over the primes 5, 7, 11, with eigenvalues p (once) and 1 (p - 2 times).
spectrum = [(prod(v for v, _ in t), 256 * prod(k for _, k in t)) for t in product(*[[(p, 1), (1, p - 2)] for p in (5, 7, 11)])]
mean = sqrt(sum(v * k for v, k in spectrum) / N)
width = 2 ** (sum(log2(v) * k for v, k in spectrum) / N / 2)
print("geometric mean of the widths %.2f and %.0f; control, by the discriminant: %.2f" % (3.2 * width, 3.2 * width * sqrt(LARGE), 3.2 * sqrt(LARGE / 2 / N) * exp(-modules.gap(LARGE))))
print("norms grow %.2f and %.0f times" % (mean, mean * sqrt(LARGE)))


def edge(spec, rows=512):
    """Operator norm of a projection with entries of variance 1/2 on this covariance, at the Marchenko-Pastur edge."""
    top = rows * max(v for v, _ in spec)
    z = lambda x: top / x + sum(k * v / (1 - rows * v * x / top) for v, k in spec)
    return sqrt(minimize_scalar(z, bounds=(1e-6, 1 - 1e-6), method="bounded", options={"xatol": 1e-10}).fun / 2)


flat = edge([(1, N)])
print("the projection's norm grows from %.0f to %.0f, %.2f times; control, closed form: %.0f" % (flat, edge(spectrum), edge(spectrum) / flat, (sqrt(N) + sqrt(512)) / sqrt(2)))

print("## other rings: block | core | subfield | bits taken off")
sparse = lambda n, lq, p: dict(RINGS["ring-sk"], n=n, q={"log2": lq}, secret={"type": "ternary", "p_nonzero": p})
for label, i, conductor in (
    ("Second FHE key on arcs", sparse(N, 921, 1 / 16), LARGE),
    ("First FHE key on arcs", sparse(2 * N, 1680, 1 / 32), 3 * LARGE),
    ("FHE key for opened powers", sparse(40960, 610.14, 1 / 16), 33 * 2 ** 12),
    ("Chain key on power classes", sparse(110592, 1600, 1 / 16), 419328),
):
    b = block(i)
    low, high, c = modules.best(b, conductor)
    print("%s | %d | %.1f | %d | %.1f to %.1f" % (label, b, C * b, c, C * (b - high), C * (b - low)))
