"""Levels and margins of Yedoma, Serac and Frazil on ML-DSA-44 and ML-DSA-87 (proofs/other-sets-machinery.md).

Run: python3 sets_machinery_levels.py
A margin is the level of a design less that of one stock key of the same set, in the five models of security/margins.md.
"""
from dataclasses import replace
from math import ceil, log2

from _sets_cores import CORES
from _sets_margins import MODELS, PRICERS, entry, margins, mg, stock
from _sets_profile import FIVE, FIVE_RUNS, TODAY, TWO

bad = []
CELLS = {"yedoma": dict(T=17, N=25, f=8), "serac": dict(T=17, N=25, f=8), "frazil": dict(T=17, N=25, f=8, two=0), "frazil, two rounds": dict(T=17, N=25, f=8, two=1),
         "frazil-robust": dict(N=25)}
PLAIN, ROBUST = list(CELLS)[:4], list(CELLS)[4:]


def at(name, s, p, over=None, **kw):
    c = CORES.get((name, s), {})
    return margins(name.split(",")[0], s, p, CELLS[name], over={**c.get("over", {}), **(over or {})}, core=c.get("core"), prime=c.get("prime", 1021), **kw)


def online(s, p, Ad=0, S=0, **kw):
    c = CORES.get(("yedoma, all online", s), {})
    return margins("yedoma", s, p, dict(T=9, N=25, f=8, kap=9), over={**c.get("over", {}), "Ad": Ad, "S": S}, core=c.get("core"), prime=c.get("prime", 1021), **kw)


def show(tag, r, binds=True):
    print(f"     {tag}: " + "; ".join("%+.1f" % r[m][0] + (" " + r[m][1].replace("hash: ", "") if binds else "") for m in r) + " | online " + ", ".join(sorted({"%d" % ceil(r[m][2] - 0.05) for m in r})))


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    bad.extend([] if ok else [text])


print("0. Controls")
same = True
for name, cell in CELLS.items():
    mine = margins(name.split(",")[0], 65, TODAY, cell, sponge=False)
    for kind in ("ROM", "QROM"):
        if kind == "ROM" or len(mine) == 5:
            for m, r in mg.row(entry(name.split(",")[0], kind, **cell), PRICERS, None, False).items():
                same &= abs(r["margin"] - mine[m][0]) < 0.005 and abs(r["online"] - mine[m][2]) < 0.05
check("at current sizes on ML-DSA-65 the five entries return their margins and online errors", same)
check("the levels of ML-DSA-65 are the printed 181.0, 181.0, 203.8, 191.8 and 189.9", ["%.1f" % stock(65, m) for m in MODELS] == ["181.0", "181.0", "203.8", "191.8", "189.9"])
check("control: fields of 176 bits bind on ML-DSA-44 at depth 2^64", at("frazil", 44, replace(TWO, ell=176, ell_ring=176))["q64"][0] < -4)

print("1. Levels of one stock key, and prices of primitives less these levels (" + ", ".join(MODELS) + ")")
for s in (44, 65, 87):
    print(f"     ML-DSA-{s}: " + ", ".join("%.1f" % stock(s, m) for m in MODELS))
for s, names in ((44, ("mlkem-768", "mldsa-65", "key-192", "key-208", "aes-256", "collision-512")), (87, ("mlkem-1024", "mldsa-87", "key-256", "key-272", "key-288", "aes-256", "collision-512"))):
    for i in names:
        print(f"     over ML-DSA-{s}, {i}: " + ", ".join("%+.1f" % (PRICERS[m].price(i) - stock(s, m)) for m in MODELS))

print("2. ML-DSA-87 with keys carried by hand: bits lost against the profile if one size stays as it is built (the most over the four plain forms)")
base = {n: at(n, 87, FIVE, links="by hand") for n in PLAIN}
for tag, kw in (("binary field and ring, 256 bits", dict(ell=256, ell_ring=256)), ("the same, 264 bits", dict(ell=264, ell_ring=264)), ("check fields of 252 bits", dict(field_bits=252)),
                ("keys of 32 bytes", dict(key=32)), ("hidden strings of 32 bytes", dict(secret=32)), ("digests of 64 bytes", dict(digest=64)),
                ("all of current sizes", {k: getattr(TODAY, k) for k in ("ell", "ell_ring", "field_bits", "link_bits", "key", "secret", "digest")}),
                ("all sizes a quarter larger", dict(ell=336, ell_ring=336, field_bits=336, key=48, secret=42, digest=88))):
    r = {n: at(n, 87, replace(FIVE, **kw), links="by hand") for n in PLAIN}
    print(f"     {tag}: " + ", ".join("%.1f" % max(base[n][m][0] - r[n][m][0] for n in PLAIN) for m in MODELS))
for tag, kw in (("binary field and ring", dict(ell=256, ell_ring=256)), ("degrees", dict(field_bits=252)), ("digests", dict(digest=64)),
                ("all", {k: getattr(TODAY, k) for k in ("ell", "ell_ring", "field_bits", "link_bits", "key", "secret", "digest")})):
    for how, opt in (("honest calls left out of the level", dict(honest_in_level=False)), ("in the standard's own game", dict(standard=True))):
        loss = lambda n, m: at(n, 87, FIVE, links="by hand", **opt)[m][0] - at(n, 87, replace(FIVE, **kw), links="by hand", **opt)[m][0]
        print(f"     {tag}, {how}: " + ", ".join("%.1f" % max(loss(n, m) for n in PLAIN) for m in MODELS[3:]))
base = {n: at(n, 44, TODAY) for n in CELLS}
lean = {n: at(n, 44, TWO) for n in CELLS}
print("     ML-DSA-44, the lean profile against current sizes: at most %.2f bit" % max(base[n][m][0] - lean[n][m][0] for n in CELLS for m in lean[n]))

print("3. ML-DSA-87, Frazil in three rounds, by the source of pair keys")
show("current sizes and set-up", at("frazil", 87, TODAY))
show("as specified, both ciphertexts in the input", at("frazil", 87, FIVE, named=True))
for links in ("as specified", "relays", "signed relays", "signed relays, all keys", "lasting relays"):
    for basic in (False, True):
        show(links + (", basic notion" if basic else ""), at("frazil", 87, FIVE, links=links, basic=basic))
for links in ("as specified", "relays", "lasting relays"):
    show(links + ", a second scheme of which only the seed binds", at("frazil", 87, FIVE, links=links, kem_as="key-256"))
for links in ("relays", "lasting relays"):
    show(links + ", by the hybrid alone", at("frazil", 87, FIVE, links=links, hybrid=True))
show("relays, a second scheme at the price of ML-DSA-87", at("frazil", 87, FIVE, links="relays", kem_as="mldsa-87"))
show("by hand", at("frazil", 87, FIVE, links="by hand"))
for links in ("as specified", "relays", "lasting relays", "by hand"):
    show(links + ", honest calls left out of the level", at("frazil", 87, FIVE, links=links, honest_in_level=False), False)
show("current sizes and set-up, honest calls left out of the level", at("frazil", 87, TODAY, honest_in_level=False), False)
show("lasting relays, basic notion, honest calls left out of the level", at("frazil", 87, FIVE, links="lasting relays", basic=True, honest_in_level=False), False)
gain = lambda n, s, p, **kw: at(n, s, p, honest_in_level=False, **kw)["q40"][0] - at(n, s, p, **kw)["q40"][0]
five = [dict(links=k, basic=b) for k in ("as specified", "relays", "lasting relays") for b in (False, True)] + [dict(links="signed relays"), dict(links="relays", kem_as="key-256"), dict(links="by hand")]
six = [gain(n, s, p, over={"aes": a}, **kw) for n in ("yedoma", "serac") for s, p, kw in ((44, TWO, {}), (65, TODAY, {}), (87, FIVE, dict(links="by hand"))) for a in (0, 1)]
columns = [(44, TWO, "as specified")] + [(87, FIVE, k) for k in ("as specified", "relays", "lasting relays", "by hand")]
eight = [gain(n, s, p, links=k, standard=True) for n in PLAIN for s, p, k in columns] + [online(s, p, links=k, honest_in_level=False)["q40"][0] - online(s, p, links=k)["q40"][0] for s, p, k in columns]
print("     bits gained at depth 2^40 with honest calls left out: %.2f in the first row of Table 5; at most %.2f in its other rows, %.2f in Table 6 and %.2f in Table 8"
      % (gain("frazil", 87, TODAY), max(gain("frazil", 87, FIVE, **kw) for kw in five), max(six), max(eight)))
far = max(abs(at(n, 87, FIVE, links=k, basic=b)[m][0] - at("frazil", 87, FIVE, links=k, basic=b)[m][0]) for n in ("yedoma", "serac")
          for k in ("as specified", "relays", "signed relays", "lasting relays") for b in (False, True) for m in MODELS)
print("     Yedoma and Serac differ from these rows with ML-KEM and large sizes by at most %.2f bit" % far)
show("yedoma on 44, short verdicts", at("yedoma", 44, TWO, over={"sv": 1}), False)
show("yedoma on 87, short verdicts", at("yedoma", 87, FIVE, links="relays", over={"sv": 1}), False)
for m in MODELS:  # the best known attack with no authentic ciphertexts: the lattice on one key, or one search among 17 seeds
    lattice = PRICERS[m].price("mlkem-1024")
    print(f"     the known attack on one of 17 keys, {m}: %+.1f" % (min(lattice, PRICERS[m].price("key-256") - log2(17)) - stock(87, m)))
for S in (16, 20):
    for n in CELLS:
        show(f"{n} on 44, 2^{S} set-ups", at(n, 44, TWO, over={"S": S}), False)
for S in (4, 10):
    show(f"frazil-robust on 87, lasting relays, 2^{S} set-ups", at("frazil-robust", 87, FIVE, links="lasting relays", over={"S": S}))
for S in (10, 20):
    show(f"relays, 2^{S} set-ups", at("frazil", 87, FIVE, links="relays", over={"S": S}))
    show(f"lasting relays, 2^{S} set-ups", at("frazil", 87, FIVE, links="lasting relays", over={"S": S}))
    show(f"ML-DSA-44, as specified, 2^{S} set-ups", at("frazil", 44, TWO, over={"S": S}))
for links in ("by hand", "lasting relays", "relays"):
    one = {n: at(n, 87, FIVE, links=links) for n in PLAIN}
    lost = lambda S: max(one[n][m][0] - x[0] for n in PLAIN for m, x in at(n, 87, FIVE, links=links, over={"S": S}).items())
    print(f"     {links}, static corruption: bits lost beside one set-up at 2^18, 2^20, 2^22, 2^24 and 2^26 set-ups, the most over the four plain forms and five models: " + ", ".join("%.2f" % lost(S) for S in (18, 20, 22, 24, 26)))
for N, f in ((4, 1), (10, 3), (13, 4)):
    o = dict(N=N, f=f, M=N, T=2 * f + 1)
    for links in ("as specified", "relays", "lasting relays"):
        show(f"{2 * f + 1} of {N}, {links}", at("frazil", 87, FIVE, links=links, over=o), False)

print("4. Streams")
aes = lambda d: mg.total(next(t for t in d["terms"] if t["instance"] == "aes-256")["loss"], PRICERS["gates"].env(d, None, {"aes": 1}))
print("     log2 of the hidden keys of AES: " + ", ".join("%s %.1f" % (n, aes(entry(n, "ROM", **CELLS[n]))) for n in ("yedoma", "serac", "frazil")))
for s, p, kw in ((44, TWO, {}), (65, TODAY, {}), (87, FIVE, dict(links="by hand"))):
    for n in ("yedoma", "serac", "frazil"):
        show(f"{n} on {s}, Keccak", at(n, s, p, **kw), False)
        show(f"{n} on {s}, AES as specified", at(n, s, p, over={"aes": 1}, **kw), False)
        show(f"{n} on {s}, whitened", at(n, s, p, over={"aes": 1}, white=True, **kw), False)

print("5. All forms at 17 of 25 with 8 corrupt")
for n in CELLS:
    show(f"{n} on 44, lean profile", at(n, 44, TWO))
    for links in ("as specified", "relays", "lasting relays", "by hand"):
        show(f"{n} on 87, {links}", at(n, 87, FIVE, links=links))
    if "yedoma" not in n:
        show(f"{n} on 44, to the standard's own game", at(n, 44, TWO, standard=True), False)
        show(f"{n} on 87, by hand, to the standard's own game", at(n, 87, FIVE, links="by hand", standard=True), False)
    if n in ROBUST:
        show(f"{n} on 87, by hand, basic notion", at(n, 87, FIVE, links="by hand", basic=True), False)
        show(f"{n} on 87, by hand, claims priced as two searches on 32 bytes", at(n, 87, FIVE, links="by hand", claim_as="key-255"), False)
    show(f"{n} on 87, by hand, runs as work", at(n, 87, FIVE_RUNS, links="by hand"), False)

print("   The table of the text: each proof ends in the standard's own game")
for n in CELLS:
    show(f"{n} on 44, table", at(n, 44, TWO, standard=True), False)
    for links in ("as specified", "relays", "lasting relays", "by hand"):
        show(f"{n} on 87, table, {links}", at(n, 87, FIVE, links=links, standard=True), False)

print("6. Falls during the run: Yedoma with all 25 online (1: pads set late; 3: a PRF, one party carries the shift)")
for Ad in (0, 1, 3):
    for s, p, links in ((44, TWO, "as specified"), (87, FIVE, "as specified"), (87, FIVE, "relays"), (87, FIVE, "lasting relays"), (87, FIVE, "by hand")):
        show(f"Ad = {Ad}, ML-DSA-{s}, {links}", online(s, p, Ad, links=links), False)
for Ad in (1, 3):
    for links in ("by hand", "lasting relays"):
        one = online(87, FIVE, Ad, links=links)
        lost = lambda S: max(one[m][0] - x[0] for m, x in online(87, FIVE, Ad, S, links=links).items())
        print(f"     Ad = {Ad}, ML-DSA-87, {links}: bits lost beside one set-up at 2^2, 2^4, 2^8, 2^10, 2^20 and 2^22 set-ups, the most over five models: " + ", ".join("%.2f" % lost(S) for S in (2, 4, 8, 10, 20, 22)))
raise SystemExit(1 if bad else 0)
