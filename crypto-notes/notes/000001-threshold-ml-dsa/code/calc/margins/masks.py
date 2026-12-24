"""How far the masks of the signers with wrapped responses lie above the key's instance, and how many terms this gap covers.

Run: python3 masks.py
A gap is the price of MLWE at the masks' widths less the price of ML-DSA-65's MLWE, in bits and from the stored prices.
A hybrid over 2^x terms costs x bits, so a gap g covers 2^g terms. Counts are rounded down to a tenth of a bit.
The column rough takes the least of core-SVP and the estimator's rough setting, as the tables do.
"""
import json
import os
from math import ceil, comb, floor, log2, sqrt

import _margins as margins
import _model as model

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = [os.path.join(HERE, "_data", f + ".json") for f in ("yardstick", "rime-gyre", "explored", "further", "widths", "quoted/mask-prices")]
instances = margins.load(FILES)[0]
models = margins.models()
TABLES = {"core": models["core"].table, "core, quantum": json.load(open(os.path.join(HERE, "_data", "prices.json")))["core-quantum"],
          "rough": models["rough"].table, "gates": models["gates"].table, "quantum sieve": models["q40"].table}


def gap(name, column):
    price = lambda n: min(TABLES[column].get(model.key(instances[n]), {0: None}).values())
    return None if price(name) is None else price(name) - price("mlwe-65")


def values(name):
    """The numbers of values of the two masks, for uniform masks."""
    return tuple(round(sqrt(12 * model.variance(instances[name][part]) + 1)) for part in ("secret", "error"))


def show(text, name, terms=None, columns=tuple(TABLES)):
    gaps = [(c, gap(name, c)) for c in columns if gap(name, c) is not None]
    line = "  %s: " % text + ", ".join("%s %.2f" % x for x in gaps)
    if terms:
        line += "; at %d terms each, 2^" % terms + ", ".join("%.1f" % (floor(10 * (g - log2(terms))) / 10) for _, g in gaps)
    print(line)


print("1. Stateless signer on fixed groups: messages at 4 * 128 terms a message")
for parties, cells, step, names in ((7, 16, 54, ("mlwe-groups-mask", "mlwe-groups-mask-wide")), (10, 8, 22, ("mlwe-groups-mask-ten", "mlwe-groups-mask-ten-wide"))):
    deviation = sqrt(80 / 12 + 81 * (cells ** 2 - 1) / 12 + step ** 2 / 4)  # U[-4, 4] + 9 U_cells + step times a bit
    for name in names:
        assert abs(instances[name]["secret"]["sigma"] - deviation) < 0.01
        show("N = %d, deviation %.2f and %d values" % (parties, deviation, values(name)[1]), name, 512, ("core", "core, quantum", "gates", "quantum sieve"))
reach = lambda low, psi: (1 / psi + 3) * (1 / low + 15)  # the mean count of proofs/stateless-four.md, section 5
print("  attempts in reach: %.1f at four parties; %.1f, %.1f, %.1f, %.1f in the four rows; adaptive corruption: %.1f and %.1f bits"
      % (*[reach(*p) for p in ((.254, .60), (.24, .59), (.21, .59), (.18, .57), (.14, .57))], log2(comb(7, 2)), log2(comb(10, 3))))
show("all 21 pieces at N = 7, %d and %d values" % values("mlwe-ot-stock-17"), "mlwe-ot-stock-17", columns=("core",))

print("2. Stateless signer on the Gyre circuit")
for parties, name in ((7, "mlwe-stateless-short"), (10, "mlwe-stateless-ten")):
    show("N = %d, %d and %d values" % (parties, *values(name)), name, columns=("core", "core, quantum", "gates"))

print("3. Nunatak on cores")
show("cells at r = 11", "mlwe-cores-mask", 3)
for name in ("mlwe-adders-mask", "mlwe-plain-cores-180", "mlwe-leaders-mask"):
    show("hash left alone, %d and %d values" % values(name), name, 3)

print("4. Nunatak on oblivious transfer: attempts at 2 min(T, N - T + 1) + 1 terms an attempt")


def stock(T, B):
    F = (T - 1) * (ceil(model.Q / 2 ** B) + 4) + 2
    return 9 * ((512 + F // 16 - 4 * T) // T * 2 // 9), 18 if T <= 5 else 9


def programmed(T):
    return 9 * floor(sqrt(104857600 / (54756 * T))), 18


for form, rows in (("stock", ((2, 17, "mlwe-nunatak-two-mask"), (3, 17, "mlwe-nunatak-ot-mask"), (5, 18, "mlwe-ot-stock-5"), (7, 19, "mlwe-ot-stock-7"), (17, 20, "mlwe-ot-stock-17"))),
                   ("programmed", [(T, None, "mlwe-ot-programmed-%d" % T) for T in (2, 3, 5, 7, 17)])):
    for T, B, name in rows:
        assert values(name) == (stock(T, B) if B else programmed(T))  # the widths of specs/nunatak-ot.md, section 2
        honest = 9 if T == 17 else T  # 17 of 25, and else the most that any N gives
        show("%s form, T = %d, %d and %d values" % (form, T, *values(name)), name, 2 * honest + 1, ("core", "gates"))

print("5. Nunatak for many")
for name in ("own-207", "own-108", "own-54", "own-27", "18-9", "joint-216", "108-18", "54-18"):
    show("%d and %d values" % values("mlwe-many-" + name), "mlwe-many-" + name, columns=("core", "gates"))
show("%d and %d values" % values("mlwe-adders-mask"), "mlwe-adders-mask", columns=("core", "gates"))

print("6. Beside a wrapped nonce")
show("%d and %d values" % values("mlwe-wrapped-mask"), "mlwe-wrapped-mask", columns=("core", "gates"))
print("  terms at 13 of 25, 2^64 sessions of 2^14 attempts: 2^%.1f" % (64 + 14 + log2(2 * 13 + 1)))

print("control: the key's own widths leave no gap:", all(gap("mlwe-65", c) == 0 for c in TABLES))
print("control: a narrower mask lies lower in each column:", all(gap("mlwe-ot-stock-17", c) < gap("mlwe-many-own-54", c) for c in TABLES))
