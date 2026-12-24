"""Single terms of a bound beside one stock ML-DSA-65 key: the stored price of an instance, less the loss of its reduction.

Run: python3 single_terms.py
Part 1 serves the paragraphs on numbers in proofs/pingo.md and glaze-helpers-whole.md, and ideas/test-hidden/pingo.md, ideas/test-hidden/pingo-wider-check.md
and ideas/across/margins.md. It reads the losses from the outputs of scripts such as ../variants/pingo_terms.py, which take them at an advantage
of 2^-192 and print two decimals. Part 2 serves ideas/published/published-own-verifier.md.
All figures are estimates on the prices of _data/prices.json, for one key generation.
"""
import json

from _entries import *

EXPLORE = os.path.join(HERE, "..", "variants")
read = lambda name: open(os.path.join(EXPLORE, name)).read()
gates = pricers["gates"]
stock = mg.yardstick(gates, False)
core = lambda inst: gates.level({"terms": [{"instance": x, "role": "core"} for x in (inst, "stmsis-65")]})[0] - stock
ramp, pieces = core("mlwe-cont-glaze"), core("mlwe-65")


def span(label, base, losses):
    print("   %s | %.2f to %.2f | %+.2f to %+.2f" % (label, min(losses), max(losses), base - max(losses), base - min(losses)))


print("1. Pingo's core in gates. With no loss, MLWE and SelfTargetMSIS together stand at %+.2f on a ramp key (MLWE at %.2f against %.2f) and at %+.2f on stock pieces"
      % (ramp, gates.price("mlwe-cont-glaze"), gates.price("mlwe-65"), pieces))
print("   form | bits lost | the core beside one stock key")
base = {m[1]: float(m[2]) for m in re.finditer(r"^   (\w+ \d+ \d+ \d+) \| -.*; (\d+\.\d\d) \| ", read("pingo_terms.out"), re.M)}
span("Pingo, ramp keys", ramp, [x for k, x in base.items() if k.startswith("ramp")])
span("Pingo, stock pieces", pieces, [x for k, x in base.items() if not k.startswith("ramp")])
for m in re.finditer(r"(Gaussian|stock) keys, forms (\w+): the loss runs from (\S+) to (\S+) bit", read("helped_terms.out")):
    span("with helpers, %s keys, %s" % (m[1], "dealt" if m[2] == "d" else "on seeds"), ramp if m[1] == "Gaussian" else pieces, [float(m[3]), float(m[4])])

print("   The whole bound by the method of security/margins.md, which reads the loss at a larger advantage: row | Pingo")
rows = json.loads(read("_pingo_rows.json"))
tilt = {m[1]: float(m[2]) for m in re.finditer(r"^   (ramp \d+ \d+ \d+) \| (\S+);", read("pingo_tilt.out"), re.M)}
for name, z in tilt.items():
    t, n, a = map(int, name.split()[1:])
    cell = dict(T=t, N=n, f=(t - 1) // 2, Th=t, Ta=a, B=rows[name][0], z=z, sets=1 if a == t else a)
    d = entry("pingo", "ROM")
    d["setting"].update(cell)
    print("   %d of %d, %d active | %s" % (t, n, a, signed(margins(d))))

print("2. Stored prices of Gaussian keys in ML-DSA-65's shape: widths | core-SVP; rough; gates")
for name in ("mlwe-65", "mlwe-cont-glaze", "mlwe-grid65-ramp"):
    x = instances[name]
    widths = "(%.3f, %.3f)" % (x["secret"]["sigma"], x["error"]["sigma"]) if "sigma" in x.get("secret", {}) else name
    print("   %s | %s" % (widths, "; ".join("%.1f" % pricers[m].price(name) for m in ("core", "rough", "gates"))))

control([("Pingo, on a ramp", entry("pingo", "QROM"), {}), ("Late-binding Pingo", entry("pingo-late", "QROM", T=17), dict(bd=1))])
built = entry("pingo", "ROM")
built["setting"].update(B=rows["ramp 17 25 17"][0], z=tilt["ramp 17 25 17"])
check("the cell for 17 of 25 from the files in ../variants gives the stored entry", margins(built), margins(entry("pingo", "ROM")), margins(built, Qa=73), 0.005)
