"""Single instances of Glaze beside ML-DSA-65's: the two long-term secrets after their hops, and keys near the widths (1.0, 0.663) on ML-DSA-87.

Run: python3 glaze_lasting_terms.py
Part 1 serves proofs/glaze-lasting-samples.md (after Lemma X8, and the reading of Theorem X15), proofs/glaze-lasting-pool.md (the reading of its bound) and
ideas/test-hidden/glaze-lasting-samples.md. Part 2 serves the paragraph on keys in proofs/glaze-variants.md.
All figures are estimates by the method of security/margins.md, from the entries of _data and the stored prices, for one key generation. The long-term instances
are priced on eight samples for each unknown. As in Table 14 there, a dagger marks an instance on which one attack of the estimator gave no result.
"""
from math import exp, log

from _entries import *

MODELS = ("gates", "core", "rough")
gates, cap = pricers["gates"], dict(Rs=10, ns=10)
samples, rows, main = (entry(name, "ROM", T=17, h=4, w2=0.45) for name in ("glaze-lasting-samples", "glaze-lasting-pool", "glaze-lasting-pool"))
main["counts"]["late"] = 0
KEY, OWN, MAIN = "mlwe-glaze-lasting-late", "mlwe-glaze-lasting-own", "mlwe-glaze-lasting-main"
price = lambda inst: [pricers[m].m.price(instances[inst]) for m in MODELS]
level, stock = [mg.yardstick(pricers[m], False) for m in MODELS], price("mlwe-65")
each = lambda d, inst, without, **counts: [alone(d, inst, m, without, **counts) + x - y for m, x, y in zip(MODELS, level, stock)]
whole = lambda d, **counts: [result(d, **counts)[m]["margin"] for m in MODELS]

print("1. At 17 of 25, in gates; Core; Rough. Bits over ML-DSA-65's MLWE instance (%s)" % "; ".join("%.2f" % x for x in stock))
print("   instance | with no hop | after one set-up | at 2^10 set-ups and stores | the last two with the factor of store and sessions")
for d, inst, label in ((samples, OWN, "own secret"), (samples, KEY, "engine key, on samples"), (rows, KEY, "engine key, on rows"), (main, MAIN, "engine key of the main form")):
    print("   %s | %s" % (label, " | ".join(map(signed, ([x - y for x, y in zip(price(inst), stock)], each(d, inst, ("constant",)), each(d, inst, ("constant",), **cap), each(d, inst, ()), each(d, inst, (), **cap))))))
most = copy.deepcopy(samples)
most["setting"].update(T=2, N=32, f=1)
print("   the own secret at 2 of 32, with %d honest parties, at 2^10 set-ups: %s" % (gates.env(most, None, cap)["m"], signed(each(most, OWN, ("constant",), **cap))))
env = gates.env(samples, None, cap)
print("   the factor at the cap, for the larger of the two degrees: %.3f bit on samples, of which the samplers of samples take %.4f on this row; %.3f on rows, and %.3f in the main form" % (
    env["Fe"], env["iX"] / log(2), gates.env(rows, None, cap)["Fe"], gates.env(main, None, cap)["Fe"]))
print("   the whole bound, on the narrower key, over the level of one stock key (%s): form | one set-up | 2^10 set-ups that leave one store | 2^10 set-ups and stores" % "; ".join("%.2f" % x for x in level))
for d, label in ((samples, "on samples"), (rows, "on rows"), (main, "main form")):
    print("   %s | %s" % (label, " | ".join(signed(whole(d, **c)) for c in ({}, dict(Rs=10), cap))))

print("2. Stored prices: widths | gates, and the attack that binds | Core | Rough | quantum sieve")
for name in ("mlwe-glaze87-even", "mlwe-glaze87-narrow", "mlwe-glaze87-nt", "mlwe-glaze87-late-wide"):
    i, row = instances[name], gates.m.table[mg.model.key(instances[name])]
    print("   (%g, %g)%s | %.2f, %s | %s" % (i["secret"]["sigma"], i["error"]["sigma"], "\u2020" * any(p.is_partial(name) for p in pricers.values()), gates.m.price(i),
                                          min(row, key=row.get).split("/")[0].replace("_", " "), " | ".join("%.2f" % pricers[m].m.price(i) for m in ("core", "rough", "q40"))))
mass = {x: exp(-x * x / (2 * 0.663**2)) for x in range(-9, 10)}
print("   a centred discrete Gaussian of width 0.663 has the deviation %.4f" % (sum(x * x * p for x, p in mass.items()) / sum(mass.values())) ** 0.5)

check("on samples the caps give the level of Table 10", levels(samples, **cap), premise("Glaze with commitments by one sample", "where the engine key binds"), levels(samples, Rs=10))
check("on rows too", levels(rows, **cap), premise("Glaze on a lasting engine key, late check", "one set-up and one store"), levels(rows, Rs=10))
for label, d, inst, counts, other, within in (("the engine key on rows", rows, KEY, cap, dict(Rs=10, ns=9), 0.05), ("the own secret", samples, OWN, dict(Rs=10), dict(Rs=9), 0.05),
                                              ("the own secret at 2 of 32", most, OWN, dict(Rs=10), dict(Rs=9), 0.05), ("the engine key of the main form", main, MAIN, cap, dict(Rs=10, ns=9), 0.15)):
    check("%s, which leads in Rough, is within %.2f bit of the whole bound" % (label, within), [alone(d, inst, "rough", **counts)], [result(d, **counts)["rough"]["margin"]], [alone(d, inst, "rough", **other)], within)
