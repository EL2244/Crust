"""Margins at counts, rules and terms that the tables of security/margins.md do not print.

Run: python3 other_counts.py
It serves security/margins.md (the list under Table 5 and the text under Table 7), the text under Table 10 in security/margins-games.md
and security/README.md. The entries are those of _data, read at other counts or with the terms that a line names, and the prices are
the stored ones. All figures are estimates by the method of security/margins.md. A pair of margins is for the circuit depths 2^40 and 2^64.
"""
from math import log2

from _entries import *

HEAD = "margin in bits | the term that binds | online error"
quantum = lambda name, **cell: entry(name, "QROM", **cell)


def line(label, d, *settings):
    """Margins and online error of one entry at several counts."""
    print("   %s | %s" % (label, " | ".join("" if c is None else "%s, 2^%.1f" % (signed(margins(d, **c)), online(d, **c)) for c in settings)))


def under_falls(d, count, weak=WEAK):
    """Theorem 2 of proofs/adaptive-moulin-majority.md for quantum queries, with 2^count places for ciphertexts."""
    d["terms"].append({"instance": "mlkem-1024", "role": "machinery", "loss": {"hybrid": count, "weak": weak}, "root": True})
    d["hash"] += [{"log2": count + " + 2 + Qh - 256", "short": "search on pair secrets"},
                  {"log2": weak + " + " + count + " + 2 + Qh - 256", "short": "search on pair secrets", "root": True},
                  {"log2": "log2(36) + D + Qh - 256", "short": "search on 32-byte secrets", "root": True},
                  {"log2": "log2(9) + D + Qh - 256", "short": "search on 32-byte secrets"}]
    return d


print("1. The list under Table 5, in gates unless a pair is given: " + HEAD)
d = entry("moulin-unaided", "ROM", T=17)
rule = mg.Pricer(instances, designs, pricers["gates"].m, root_rule=True)  # the last column of Table 6, where the bound reaches 1
stock = rule.level(entry("mldsa-65", "ROM"))[3]
capped = rule.level(d)[3] - stock
next(t for t in d["terms"] if t["instance"] == "moulin-escrow-mlwe-38")["loss"]["guess"] = "7 + Qc"
print("   unaided Moulin under the root rule: %+.2f for committees of at most 25, %+.2f for the 128 of the theorem" % (capped, rule.level(d)[3] - stock))
d = entry("moulin-majority", "ROM", T=17)
show("majority Moulin, Lean's count of ciphertexts", d, lean=1)
d["stat"].append({"log2": "Qct + nek + 38 + log2(2**M + 2) - 255"})  # kemTerm of lean/MoulinMajority/StandardKem, at a spread of 2^-255
show("the same with Lean's step to the usual IND-CCA game", d, lean=1)
for name in ("graupel", "graupel-keygen"):
    d = entry(name, "ROM", T=17)
    d["let"]["Fk"] = "-log2(3/4)"
    show(name + ", the key test passes with 3/4", d)
show("graupel, 2^10 deals", entry("graupel", "ROM", T=17), K=10)
show("helped Gyre, 25 long-term keys", quantum("gyre-helped-masks", T=13))
show("helped Gyre, 1,024 long-term keys", quantum("gyre-helped-masks", T=13), Np=1024)

print("2. Databases in a circuit: margins and online error")
for wide in (0, 1):
    line("Glaze, proofs at %d bits: free | the attacker's queries and the measured marks | with the entries of honest parties" % (192, 228)[wide],
         quantum("glaze"), dict(wide=wide), dict(wide=wide, db=1), dict(wide=wide, db=1, hon=1))
for t, n in ((13, 19), (7, 10), (11, 13)):
    line("earned responses, any signer set, %d of %d: free | circuit | both with set flags as releases" % (t, n),
         quantum("rime-earned-any", T=t), {}, dict(db=1), dict(Rl=1), dict(Rl=1, db=1))

SEEDS = (("Yedoma, 13 of 25", "yedoma", dict(T=13), {}), ("Yedoma, 9 of 25", "yedoma", dict(T=9, kap=1), {}),
         ("Yedoma on slots, short verdicts", "yedoma", dict(T=9, kap=9), dict(sv=1, after=1)), ("Serac", "serac", dict(T=17), {}),
         ("Frazil", "frazil", dict(T=17, two=0), {}), ("Frazil in two rounds", "frazil", dict(T=17, two=1), dict(Qk=65)),
         ("Nunatak on cores", "nunatak-cores-masks", dict(T=13), {}), ("the hash left alone", "plain-cores-masks", dict(T=13), {}))


def seeds():
    for label, name, cell, counts in SEEDS:
        d = quantum(name, **cell)
        d["counts"].update(counts)  # the counts of the row in Table 8
        yield label, d


print("3. The engine on seeds, static: one set-up | 2^20 set-ups | 2^20 lists with keys of their own | named among 2^10 long-term keys | streams from AES")
own, lasting = dict(S=20, H=20 + log2(25), Cp=log2(24)), dict(S=20, H=10)
for label, d in seeds():
    line(label, d, {}, dict(S=20), own, lasting, dict(aes=1) if "aes" in d["counts"] else None)
small = dict(S=20.585 - log2(600), H=10, Cp=10.585)
print("   at 2^20.6 ciphertexts beside lists that the adversary holds: static | for Yedoma, under adaptive corruption with no other list | the same beside such lists")
for label, d in seeds():
    line(label, d, small, *((dict(Ad=1), dict(small, Ad=1)) if "Yedoma" in label else ()))
line("robust Frazil, 17 of 25, %s in gates: one set-up | 2^20 set-ups | both again under adaptive corruption" % signed(margins(entry("frazil-robust", "ROM", T=17))), quantum("frazil-robust", T=17), {}, dict(S=20), dict(Ad=1), dict(S=20, Ad=1))
late, base = ([margins(entry(x, m, T=17, two=0)) for m in ("ROM", "QROM")] for x in ("frazil-late", "frazil"))
print("   a late approval costs Frazil: " + signed(x - y for a, b in zip(late, base) for x, y in zip(a, b)) + " (gates and both depths)")
print("   outside signers and large groups: one run for pair keys | 2^20 runs | one run under adaptive corruption | 2^10 runs under adaptive corruption | ciphertexts of a run")
OUTSIDE = [("Frazil, %d of %d helpers corrupt" % (h, m), "outside-frazil", dict(M=m, h=h), dict(Ad=1)) for m, h in ((13, 4), (25, 8), (25, 12))]
LARGE = [(x + " among 100", x.lower() + "-large", dict(T=67), dict(Ad=1, prof=p)) for x, p in (("Serac", 1), ("Yedoma", 1), ("Frazil", 2))]
for label, name, cell, falls in OUTSIDE + LARGE:
    d = quantum(name, **cell)
    print("   %s | %s | 2^%.1f" % (label, " | ".join(signed(margins(d, **c)) for c in ({}, dict(S=20), falls, dict(falls, S=10))), ciphertexts(d, **falls)))
line("Yedoma on three outside servers: one run for each channel | 2^20 set-ups | 2^64 runs for channels | one run under adaptive corruption",
     quantum("yedoma-outside", M=3), {}, dict(S=20), dict(Nc=64), dict(Ad=1))

print("4. Adaptive corruption")
for model in ("q40", "q64"):
    p = pricers[model]
    reserve, weak = p.price("mlkem-1024") - mg.yardstick(p, False), mg.ev(WEAK, {"D": p.m.depth})
    print("   %s: ML-KEM-1024's reserve %.1f bits, the weak tests %.1f, so it bears 2^%.1f ciphertexts" % (model, reserve, weak, reserve - weak))
print("   at 17 of 25: static | under adaptive corruption | ciphertexts")
d = quantum("moulin-majority", T=17)
print("   majority Moulin | %s | %s | 2^%.1f" % (signed(margins(d)), signed(margins(under_falls(d, "Qsl"))), ciphertexts(d)))
d, a = quantum("moulin-unaided-modules", T=17), entry("moulin-unaided-adaptive", "ROM", T=17)
engine = lambda t: t["instance"].startswith("moulin-")  # the steps on oracles are those of the form on modules, and the engine's terms those of the ring
d["terms"] = [t for t in d["terms"] if not engine(t)] + [t for t in a["terms"] if engine(t)]
d["let"]["Fe"] = a["let"]["Fe"]
print("   unaided Moulin | %s | %s | 2^%.1f" % (signed(margins(quantum("moulin-unaided", T=17))), signed(margins(d, ad=1)), ciphertexts(d, ad=1)))
d = quantum("graupel-keygen", T=17)
print("   Graupel with no dealer | %s | %s | 2^%.1f" % (signed(margins(d)), signed(margins(d, ad=1)), ciphertexts(d, ad=1)))
d = quantum("gyre-masks", T=17)
print("   Gyre on a coordinator, static: with purposes %s, 2^%.1f ciphertexts; without %s (under adaptive corruption: security/adaptive-quantum-gyre.py)"
      % (signed(margins(d)), ciphertexts(d), signed(margins(d, p4=0))))
for t in (13, 34):
    d = quantum("gyre-helped-masks", T=t)
    print("   helped Gyre, %d of %d: %s; 2^%.1f ciphertexts" % (t, d["setting"]["N"], signed(margins(d)), ciphertexts(d)))
print("   the engine on seeds: static | the proof sets KMAC | the same at 2^20 set-ups | a guess of the set | ciphertexts of a set-up")
for label, d in seeds():
    cells = [margins(d), margins(d, Ad=1), margins(d, Ad=1, S=20), margins(d, Ad=2)]
    print("   %s | %s | 2^%.1f" % (label, " | ".join(signed(c) for c in cells), ciphertexts(d)))
static, late = quantum("pingo", T=17), quantum("pingo-late", T=17)
cut = re.findall(r"ramp 17 25 17 \| \S+ \| (?:.*\| \(\S+ (\S+)\) \||(\S+);)", open(os.path.join(HERE, "..", "variants", "pingo_quantum_cut.out")).read())
factors = float(cut[0][0]), float(cut[1][1])
assert factors == (static["setting"]["x0"], late["setting"]["x0"])
print("   Pingo, 17 of 25: the factor in place of a database is %.2f bits, and %.2f under adaptive corruption (variants/pingo_quantum_cut.py); 2^%.1f ciphertexts"
      % (*factors, ciphertexts(late, bd=1)))
line("static: no database | free | a guess of the set, no database", static, {}, dict(db=0), dict(Ad=1))
line("late binding: default form, free | no database | without the rules for clones, no database", late, dict(bd=1, db=0), dict(bd=1), {})
print("   Rime on a ramp, the static bound for the notion of its late-binding form: %s in gates; %s"
      % tuple(signed(margins(entry("rime-majority", m, T=17), rel=0)) for m in ("ROM", "QROM")))

control([("Rime", quantum("rime", T=3), {}), ("Yedoma", quantum("yedoma", T=13), {}), ("Serac", quantum("serac", T=17), {}), ("Frazil", quantum("frazil", T=17), {}),
         ("Pingo, on a ramp", static, {}), ("Glaze", quantum("glaze"), {}), ("Graupel, no dealer", quantum("graupel-keygen", T=17), {})])
falls = lambda weak: margins(under_falls(quantum("moulin-majority", T=17), "Qsl", weak))[1:]
check("at the same count of ciphertexts the terms for adaptive corruption give the margin of unaided Moulin on modules, whose entry holds the weak tests",
      falls(WEAK), margins(quantum("moulin-unaided-modules", T=17), ad=1)[1:], falls("0"), 0.1)
lists = lambda **c: [None] + levels(quantum("yedoma", T=13), **c)
check("Yedoma beside other lists gives the levels of Table 10", lists(**lasting), premise("Yedoma, 13 of 25, 12; all online", "one list of holders"), lists(**own))
