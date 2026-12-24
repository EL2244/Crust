"""Prices of Frazil on ML-DSA-44 and ML-DSA-87 (proofs/other-sets-frazil.md), on the counts of moulin_tables_costs.py and names_tables_costs.py.

Run:  python3 sets_frazil_costs.py              (about five minutes)
      python3 sets_frazil_costs.py --controls   doubles the gates of a place; the first check must then fail

An entry gives kB sent by the busiest party / kB received, for a later signature, at a mean number of rounds after the message.
Sizes of keys, labels, digests and fields come from _sets_profile.py. A cell may mix two schedules under one profile.
Section 9 gives the cells for the base in Table 3, and in Tables 1, 3, 4 and 5 of ideas/across/other-sets.md.
"""
import sys
from fractions import Fraction
from math import ceil, comb, prod

from mpmath import mp, mpf

TWICE, sys.argv = 2 if "--controls" in sys.argv else 1, sys.argv[:1]      # a script that the model reads has a control of its own under this flag

from _sets_frazil import FILTER, HOEFF, MAIN2, MAIN3, MAIN3S, PRIME, ROW, forms
from _sets_frazil_costs import SE, SETS, alone, blocks, gates, lifts, names, nonce_bits, outside, parts, pick, primes, rows, values
from _sets_frazil_math import geometry
from _sets_profile import BY_SET, FIVE_RUNS, TODAY

bad, KECCAK = [], 7e9 / 1.5 / 0.45e9


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


show = lambda x, key="any": "-" if x is None else "%.0f/%.0f" % (x[key], x["down"])
old = dict(digits=(11, 12, 13), most=6)
print("1. Controls: the rows of ML-DSA-65 at current sizes")
for st, want in (((25, 8, 17, 9), "22/100 47/124"), ((13, 4, 9, 5), "29/100 49/107"), ((10, 3, 7, 4), "34/100 52/107"), ((4, 1, 3, 2), "59/99 78/107"), ((17, 8, 17, 1), "111/102 152/111")):
    got = " ".join(show(pick(rows(R, TODAY, *st, twice=TWICE, **old), at)) for R, at in ((MAIN3, 3.2), (MAIN2, 2.15)))
    check(f"{st[2]} of {st[0]} beside {st[1]}: {got}, printed {want}", got == want)
    if TWICE > 1:
        sys.exit(len(bad) != 1)
got = " ".join(show(names(MAIN3, TODAY, N, f, M, **old)) for N, f in ((4, 1), (25, 8)) for M in (N, N - f))
check(f"the robust form among 4 and 25, calm and with f left out: {got}, printed 61/102 115/106 22/105 116/108", got == "61/102 115/106 22/105 116/108")
x = [pick(rows(R, TODAY, 25, 8, 17, 9, **old), at)["secs"] for R, at in ((MAIN3, 3.2), (MAIN2, 2.15))]
check("work at 17 of 25: %.0f and %.0f core-seconds, printed 47 and 72" % tuple(x), [round(v) for v in x] == [47, 72])
print("   a nonce: row | gates and bits of squares for a place of each part | kbit on rows in one block, on short circuits, and with the sign lifted in full")
for r in [MAIN3[0]] + [ROW[k] for k in ((44, 3), (44, 2), (87, 3), (65, 3))]:
    full = nonce_bits(r) + r["odd"] * (sum(c * m for c, _, m, _, _ in parts(r)) - 256)
    print(f"   {r['row']} | " + "; ".join(f"{g}, {sum(lifts(n, m, r['odd']))}" for g, (_, n, m, _, _) in zip(gates(r, 'deep')[0], parts(r))) + f" | {nonce_bits(r) / 1e3:.0f}, {nonce_bits(r, 'short') / 1e3:.0f}, {full / 1e3:.0f}")

SLOTS = (("3 of 4, 1", 4, 1, 3, 2), ("5 of 7, 2", 7, 2, 5, 3), ("7 of 10, 3", 10, 3, 7, 4), ("9 of 13, 4", 13, 4, 9, 5), ("13 of 19, 6", 19, 6, 13, 7), ("17 of 25, 8", 25, 8, 17, 9))
BARE = tuple((f"{2 * f + 1} sign, {f}", 2 * f + 1, f, 2 * f + 1, 1) for f in (1, 2, 4, 8, 12))
for part, name in enumerate((44, 87, 65)):
    prof = BY_SET[name]
    print(f"\n{part + 2}. ML-DSA-{name}, sizes '{prof.name}'. Three rounds at 3.1, 3.2 and 3.5, then two rounds at 2.1, 2.15 and 2.5 | at current sizes | a fixed signer set | 32,768 offsets | short circuits | a first batch of two and of three")
    for label, *st in SLOTS + BARE:
        for form, at in ((3, (3.1, 3.2, 3.5)), (2, (2.1, 2.15, 2.5))):
            R = forms(name, form)
            res = rows(R, prof, *st)
            x = pick(res, at[1])
            own = [r for r in R if (r["row"], r.get("p")) == x["profile"][:2]]
            start = [next(y for y in rows(own, prof, *st, depth="short", first=n) if y["profile"] == x["profile"]) for n in (2, 3)] if form == 3 else []
            slow = pick(rows(own, prof, *st, slow=KECCAK), at[1])
            print(f"   {label} | " + ", ".join(show(pick(res, r)) for r in at) + f" | {show(pick(rows(R, TODAY, *st), at[1]))} | {show(pick(res, at[1], 'fixed'), 'fixed')} | {show(pick(rows([dict(r, rows=64) for r in R], prof, *st), at[1]))}"
                  f" | {show(pick(rows(R, prof, *st, depth='short'), at[1]))} | " + ", ".join("%s signs with %.2f" % (show(y), y["signs"]) for y in start))
            print(f"      {x['any']:.1f} kB: {x['at'].split('; ')[0]}; {x['a']:.2f} attempts, {x['bodies']:.2f} bodies, {x['kits']:.2f} kits; {x['after']:.1f} kB after the message; {x['secs']:.2g} core-seconds on AES, {slow['secs']:.2g} on Keccak, and {x['pick'] * 1e3:.0f} ms of Pick; "
                  f"a batch of {x['size']} sends {x['fill']:.2f} MB; the coordinator keeps {x['keep']:.0f} kB an attempt", flush=True)
print("\n5. The robust form: N | calm; f left out | at current sizes | core-seconds on AES")
for name in (44, 87, 65):
    for N, f in ((4, 1), (7, 2), (10, 3), (13, 4), (25, 8)):
        xs, ys = ([names(forms(name, 3), p, N, f, M) for M in (N, N - f)] for p in (BY_SET[name], TODAY))
        print(f"   ML-DSA-{name}, {N} | {show(xs[0])}; {show(xs[1])} | {show(ys[0])}; {show(ys[1])} | {xs[0]['secs']:.2g}, {xs[1]['secs']:.2g}; rounds {xs[0]['rounds']:.2f}, {xs[1]['rounds']:.2f}", flush=True)
print("   25 with 2, 4 and 6 left out:", {n: [show(names(forms(n, 3), BY_SET[n], 25, 8, 25 - s)) for s in (2, 4, 6)] for n in (44, 87)})
print("   on ML-DSA-87 with chances per run under 2^-251, 17 of 25 and 7 of 10 in both forms:", [show(pick(rows(forms(87, form), FIVE_RUNS, *st), at)) for st in ((25, 8, 17, 9), (10, 3, 7, 4)) for form, at in ((3, 3.2), (2, 2.15))])
print("   fewer holders beside eight corrupt, 17 sign: 23, 21 and 19 at 3.2 rounds:", {n: ["%s, %.0f s" % (show(x), x["secs"]) for M in (23, 21, 19) for x in [pick(rows(forms(n, 3), BY_SET[n], M, 8, 17, M - 16), 3.2)]] for n in (44, 87)})


def keygen(prof, P, places, shown, M, f):
    """kB sent, rounds and GB of streams, by the count of moulin_tables_constants.py: four products for a coefficient."""
    two, one, flat, tests, d = (2 * f + 1) / M, (f + 1) / M, M > 3 * f, 6 * 26 + 80 + 4 * 96 + 2, prof.degree(2 ** 48.8)
    products, EP, size = 132 * places + 127 + tests, ceil(49 * d / 8), (prof.ell / 8 + prof.element(8380417)) / 64      # size: of the engine's two elements, over their 32 bytes each
    kb = 49 / 8 * ((4 * places + 128 + tests) * two + (places + 2) * one) + 23 / 8 * shown * one + 32 * one
    y, whole = SE["batch"](M, f, 1, residues=1, flat=flat), (values(blocks(products)) + 1) * (not flat) + M * (2 - flat)
    kb += y["sent"] + EP * ((values(blocks(products)) * two + one) * (not flat) + M - 1) + (prof.digest - 64) + (prof.mac - 32) * (M - 1) + (size - 1) * (y["parts"]["folds"] + y["parts"]["verdict"])
    stream = comb(M - 1, f) * (49 * 2 ** 49 / P * (4 * places + 128 + tests - 7 + d * whole) + 26 * places) + size * y["stream"]
    return kb / 1e3, 19 + (len(blocks(products)) + 1) * (not flat), stream / 8e9


print("\n6. Key generation: holders, corrupt: kB sent, rounds, GB of streams")
x = [keygen(TODAY, 60392640 * 8380417 + 1, 2816, 1536, M, f) for M, f in ((4, 1), (17, 8), (25, 8))]
check("control: ML-DSA-65 gives " + "; ".join("%.0f, %d, %.3g" % v for v in x) + ", printed 67, 19; 90, 27; 61, 19, 68.8", [round(v[0]) for v in x] == [67, 90, 61] and abs(x[2][2] - 68.8) < 0.1)
for name, prof, P, places, shown in [(n, BY_SET[n], PRIME[n], 256 * (SETS[n].L + SETS[n].K), 256 * SETS[n].K) for n in (44, 87)] + [("65, the base", TODAY, 60392640 * 8380417 + 1, 2816, 1536)]:
    print(f"   ML-DSA-{name}: " + "; ".join("%d, %d: %.0f, %d, %.3g" % (M, f, *keygen(prof, P, places, shown, M, f)) for _, M, f, *_ in SLOTS + BARE))


def level(row, n0):
    """The level with its margin over the circle, in units of 2^-40, rounded up."""
    S, cap, h, M0 = SETS[row["set"]], FILTER[row["set"]], mpf(str(HOEFF[row["set"]])), mpf(prod(primes(n0)))
    margin = h * mp.sqrt(n0) / 2 ** 22 + mpf((S.TAU + 2) // 2 * (n0 + 1)) / PRIME[S.name] if row["form"] == 3 else h * mp.sqrt(n0 * (mpf(2) ** -44 + (S.TAU + S.TAU ** 2 + 4 * cap) / M0 ** 2)) + ceil(S.TAU + (127 * cap) ** .5 + .5) / M0
    v = Fraction(row["var"][0])
    return int(mp.ceil((mpf(str(row["level"])) * row["nu"] * mp.sqrt(mpf(v.numerator) / v.denominator) / 2 ** row["n"] + margin) * 2 ** 40))


print("\n7. Profiles: T of N, f | three rounds: T_1, T_2, digits; level | two rounds: cells, p'; T_1, T_2, digits; level")
mp.prec = 200
check("control: the levels of the specification at 17 of 25 on ML-DSA-65, 395,684,158,919 and 201,248,897,262", (level(MAIN3[0], comb(25, 8)), level(MAIN2[0], comb(25, 8))) == (395684158919, 201248897262))
for name in (44, 87):
    for label, *st in SLOTS + BARE:
        x, y = (pick(rows(forms(name, form), BY_SET[name], *st), at) for form, at in ((3, 3.2), (2, 2.15)))
        print(f"   ML-DSA-{name}, {label} | {x['T1']}, {x['T2']}, {x['r']}; {level(x['row'], comb(st[0], st[1])):,} | {y['row']['G']}, {y['row']['p']}; {y['T1']}, {y['T2']}, {y['r']}; {level(y['row'], comb(st[0], st[1])):,}")

print("\n   two rounds at 2.15: log2 of the far end for a key over 2^65 attempts on the profile above | 32 cells at p' = 151: kB, far end | core-seconds in three and in two rounds with streams at 1.3 times the time")
for name in (44, 87):
    far = lambda r, n0: 66 + geometry(SETS[name], r, n0, PRIME[name], FILTER[name], HOEFF[name])["wrap"]
    for label, *st in SLOTS + BARE:
        y, z = pick(rows(forms(name, 2), BY_SET[name], *st), 2.15), pick(rows([dict(ROW[name, "2f"], p=151)], BY_SET[name], *st), 2.15)
        w = [pick(rows(forms(name, form), BY_SET[name], *st, slow=1.3), at)["secs"] for form, at in ((3, 3.2), (2, 2.15))]
        print(f"   ML-DSA-{name}, {label}: {far(y['row'], comb(st[0], st[1])):.0f} | {show(z)}, {far(z['row'], comb(st[0], st[1])):.0f} | {w[0]:.2g}, {w[1]:.2g}")
print("   the base at 3 of 3:", ", ".join("%s, %.2g s" % (show(x), x["secs"]) for x in (pick(rows(R, TODAY, 3, 1, 3, 1, **old), at) for R, at in ((MAIN3, 3.2), (MAIN2, 2.15)))))

print("\n8. Two sibling forms")
FEW, OUT = ((5, 2, 3, 1), (9, 4, 5, 1), (17, 8, 9, 1), (25, 12, 13, 1), (25, 8, 9, 9)), ((3, 1, 1), (13, 4, 5), (25, 8, 9))
got = [show(pick(alone(MAIN3S, TODAY, *st, 1, **old), 4.2)) for st in FEW]
check(f"control: f + 1 sign alone on ML-DSA-65 at 4.2 rounds, {got}, printed 130, 133, 137, 142 and 34", [x.split("/")[0] for x in got] == ["130", "133", "137", "142", "34"])
got = ["%.1f; %.0f" % (x["sent"], x["up"]) for x in (outside(MAIN3[0], TODAY, *st, **old) for st in OUT)]
check(f"control: outside signers on ML-DSA-65, {got}, printed 4.4; 128, 5.1; 31 and 5.9; 21", got == ["4.4; 128", "5.1; 31", "5.9; 21"])
for name in (44, 87):
    R = [ROW[name, k] for k in (3, "3s", "3u")]
    print(f"   ML-DSA-{name}, f + 1 sign alone, 3 of 5, 5 of 9, 9 of 17, 13 of 25 and 9 of 25 on slots: " + " | ".join(", ".join(show(pick(alone(R, BY_SET[name], *st, four), at)) for st in FEW) + f" at {at}" for four, at in ((1, 4.2), (1, 4.5), (0, 3.2))))
    print(f"   ML-DSA-{name}, outside signers beside 3, 13 and 25 helpers, signer; helper, rounds: " + ", ".join("%.1f; %.0f, %.1f" % (x["sent"], x["up"], x["rounds"]) for x in (outside(ROW[name, 3], BY_SET[name], *st) for st in OUT)))

print("\n9. The base on ML-DSA-65, on its own rows and at current sizes: three rounds at 3.2, with attempts and core-seconds on AES | two rounds at 2.15")
for label, *st in SLOTS + BARE:
    x, y = (pick(rows(R, TODAY, *st, **old), at) for R, at in ((MAIN3, 3.2), (MAIN2, 2.15)))
    print(f"   {label} | {show(x)}, {x['a']:.2f}, {x['secs']:.2g} | {show(y)}", flush=True)
print("   the robust form, calm; f left out: " + " | ".join(f"{N}: " + "; ".join(show(names(MAIN3, TODAY, N, f, M, **old)) for M in (N, N - f)) for N, f in ((4, 1), (7, 2), (10, 3), (13, 4), (25, 8))))
sys.exit(1 if bad else 0)
