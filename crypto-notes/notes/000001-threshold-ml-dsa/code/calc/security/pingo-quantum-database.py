# Margins for proofs/pingo-quantum-database.md, by the programs and stored prices of calc/margins.
# Command, from code/: python3 calc/security/pingo-quantum-database.py
# The factors X and weights w are those that calc/variants/pingo_quantum_cut.py prints. Rewinding and memory are priced as in rime-wider-quantum.py.
import importlib
import os
import sys
from math import log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
sys.path.insert(0, os.path.join(HERE, "..", "methods"))
margins = importlib.import_module("_margins")
circuit = importlib.import_module("_database_costs")  # the circuit of proofs/quantum-database.md
files = [os.path.join(margins.HERE, "_data", x + ".json") for x in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")]
instances, designs = margins.load(files)
printed = open(os.path.join(HERE, "..", "variants", "pingo_quantum_cut.out")).read()
assert "ramp 17 25 17 | 0.28 | (0.04, 0.37); (0.51, 1.04) | (2.44, 2.75)" in printed and "ramp 17 25 17 | 2.45 | 6.05; 1.46; 0.7 |" in printed
assert "stock 5 5 3 | 0.32 | (2.23, 5.28); (11.1, 14.44) | (18.14, 18.77)" in printed
WIDER, KEPT, RATE, WHOLE, HOUR = 1.3, 5.9, 27.51, 27.8, {"q40": log2(365.25 * 24), "q64": log2(3652.5 * 24)}
SIEVE = (0.2653 - 0.2563) * 638  # the published exponents of quantum sieves, at the block size of ST
CORE = ("mlwe-cont-glaze", "mlwe-65", "stmsis-65")


class Priced(margins.Pricer):
    x, h, st = None, None, ("plain",)

    def target(self, w, price, q, d):
        """The solver for ST in the branch with no heavy draw."""
        search = 2 + q + d - 225.35
        if self.st[0] == "plain":
            return margins.Pricer.adv(self, "stmsis-65", w)
        if self.st[0] == "gates":
            return min(0.0, margins.lsum([w + max(0, self.st[1](d)) - price, search]))
        best, acc, calls = 0.0, [], (2 + w - 18 - 225.35) / 2  # kept classical calls of one pass, at 2^18 gates each
        for l in range(120):
            k = (l + 1) * log2(3)
            root = margins.lsum([search / 2, calls]) + k if self.st[1] is None else margins.lsum([search / 2, k + (2 + q + min(q, self.m.depth - self.st[1]) - 225.35) / 2, k + calls])
            acc.append(log2(4 / 3) - l * log2(3) + (log2(1.07) + min(0.0, margins.lsum([w + k - price + WIDER, 2 * root]))) / 2)
            best = min(best, 2 * margins.lsum(acc + [-k]))
        return best

    def adv(self, name, w):
        if self.x is None or name not in CORE:
            return super().adv(name, w)
        price, q = self.m.price(self.instances[name]), w - self.m.hash_cost
        d = min(q, self.m.depth)
        parts = [self.target(w, price, q, d) if name == "stmsis-65" else super().adv(name, w)]
        if self.h is not None:  # the branch with a heavy draw, at the rate of the margins, on both prices
            parts.append(-self.h + super().adv(name, w + max(0, RATE + d - 22.7)))
        return min(0.0, self.x + margins.lsum(parts))


models = margins.models()


def pair(ident, t, x, h, st, db=0, own=True):
    dsg = next(y for y in designs if y["id"] == ident and y["model"] == "QROM" and not margins.is_strong(y) and y["setting"]["T"] == t)
    out = []
    for i, m in enumerate(("q40", "q64")):
        p = Priced(instances, designs, models[m])
        base = margins.yardstick(p, False)
        p.x, p.h, p.st = (x[i] if x else None), (h[i] if h else None), st(m)
        out.append(p.level(dsg, {"db": db, **({"z": 0} if x and own else {})})[0] - base)
    return out


plain, RARE = (lambda m: ("plain",)), (39, 63)
show = lambda name, v: print(f"{name}: {v[0]:+.1f}; {v[1]:+.1f}")
least = [circuit.rate(cap, 8 * 8098, 512) + 1.7 for cap in (30, 54, 24, 48)]  # the longest entry, a bare commitment of 8,098 bytes with a value of 64
print("The circuit needs C = %.2f, %.2f with kept states and %.2f, %.2f for whole inputs, at the depths 2^40 and 2^64; we take %s, and %s for the third" % (*least, RATE, WHOLE))
assert max(least[0], least[1], least[3]) <= RATE < least[2] <= WHOLE
print("Controls: the margins with the database free and as a circuit (Table 1 of proofs/pingo-quantum-database.md)")
for ident, t, want in (("pingo", 17, (1.0, -0.2, -33.8, -59.0)), ("pingo-stock", 5, (-0.4, -0.4, -35.2, -59.2)), ("pingo-late", 17, (0.8, -0.4, -33.9, -59.1))):
    got = pair(ident, t, None, None, plain) + pair(ident, t, None, None, plain, 1)
    print(f"   {ident}:", [round(v, 1) for v in got])
    assert all(abs(a - b) < 0.11 for a, b in zip(got, want))
same, whole = pair("pingo", 17, (0.283, 0.283), None, plain), pair("pingo", 17, (0.283, 0.283), (0, 0), plain)
print("   X at the tilt's own value gives the first pair, and w = 1 the second:", [round(v, 1) for v in same + whole])
assert abs(same[0] - 1.0) < 0.11 and abs(whole[1] + 59.0) < 0.2
ramp = [pair("rime-majority", 17, (0, 0), None, st, own=False) for st in (lambda m: ("rewind", None), lambda m: ("rewind", HOUR[m]), lambda m: ("gates", lambda d: KEPT),
                                                                          lambda m: ("gates", lambda d: RATE + d - 22.7))]
print("   the same prices on Rime's ramp give Table 2 of proofs/rime-wider-quantum.md:", [round(v, 1) for x in ramp for v in x])
assert all(abs(a - b) < 0.11 for a, b in zip([v for x in ramp for v in x], (-2.8, -16.8, -2.6, -5.5, -2.3, -3.0, -30.6, -52.5)))
print("Ramp, 17 of 25, static; margins at the depths 2^40 and 2^64")
for name, x, h in (("rare database", (0.37, 1.04), RARE), ("no database for leaves", (2.75, 2.75), None)):
    for what, st in (("as specified", plain), ("bare commitment, database in a circuit, kept states", lambda m: ("gates", lambda d: RATE + d - 22.7)),
                     ("the same, whole inputs", lambda m: ("gates", lambda d: (WHOLE if d <= 30 else RATE) + d - 22.7 - 2 * log2(61))),
                     ("bare commitment, quantum addresses and kept states", lambda m: ("gates", lambda d: KEPT)),
                     ("the same, with ST alone at the lower exponent", lambda m: ("gates", lambda d: KEPT + SIEVE)),
                     ("bare commitment, rewinding, all queries priced", lambda m: ("rewind", None)), ("bare commitment, rewinding, a window of one hour", lambda m: ("rewind", HOUR[m]))):
        show(f"   {name}; {what}", pair("pingo", 17, x, h, st))
show("   as specified, level 2.17, no database", pair("pingo", 17, (1, 1), None, plain))
print("Stock pieces, 5 of 5, static, open images")
for name, x, h in (("rare database", (5.28, 14.44), RARE), ("no database", (18.77, 18.77), None), ("level 2.38, no database", (1, 1), None)):
    show("   " + name, pair("pingo-stock", 5, x, h, plain))
print("Late-binding form, 17 of 25, no database")
for name, x in (("printed level", 6.05), ("0.1 higher", 1.46), ("level 2.18", 1), ("0.2 higher", 0.7)):
    show("   " + name, pair("pingo-late", 17, (x, x), None, plain))
