"""Figures of security/README.md and security/adaptive.md that no table or other output prints.

Run: python3 security_overview.py   (about two minutes)
Margins, online errors and counts are read from the entries of margins/_data on the stored prices, by the method of security/margins.md.
No price is computed here. The other parts name their sources. Each line ends with the figure of the page, which the value must meet.
"""
import importlib
import re
import sys
from math import log, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(CALC / x) for x in ("margins", "rime", "moulin")]
E, rime, moulin = map(importlib.import_module, ("_entries", "constants", "_majority_model"))
mg, gates, good = E.mg, E.pricers["gates"], []


def line(label, value, page, within=0.0501, at_most=False):
    """The value rounds to the figure of the page, or lies under it by less than within."""
    good.append(0 <= page - value < within if at_most else abs(value - page) < within)
    print("%s %s: %.2f; page %s%g" % ("ok  " if good[-1] else "FAIL", label, value, "at most " * at_most, page))


rom = lambda name, **cell: E.entry(name, "ROM", **cell)
margin = lambda d, **counts: E.margins(d, **counts)[0]

print("1. security/README.md, Table 1 and adaptive corruption: margins in gates")
line("Serac, plain AES streams, adaptive", margin(rom("serac", T=17), aes=1, Ad=1), -22.0)
line("the same by a guess of the corrupt set", margin(rom("serac", T=17), aes=1, Ad=2), -21.6)
line("Frazil, plain AES streams, adaptive", margin(rom("frazil", T=17, two=0), aes=1, Ad=1), -23.5)
line("Yedoma, 13 of 25, plain AES streams, adaptive", margin(rom("yedoma", T=13), ic=1, Ad=1), -25, 0.501)
line("Moulin in blocks, a message counts after the last round", margin(rom("block-sessions", T=17), late=1), -1.5)

print("2. security/README.md, the square-root rule: work at which the bound reaches 1, less that of one stock key (last column of Table 6)")
root = lambda model: mg.Pricer(E.instances, E.designs, model, root_rule=True)
rule = root(gates.m)
stock = rule.level(rom("mldsa-65"))[3]
rooted = lambda d, p=rule, **counts: p.level(d, counts)[3] - stock
blocks = rom("block-sessions", T=17)
line("Moulin in blocks, escrow matrix guessed among 128 parties", rooted(blocks), -33, 0.501)
escrow = next(t for t in blocks["terms"] if t["instance"] == "moulin-escrow-mlwe-38")["loss"]
escrow["guess"] = escrow["guess"].replace("8 +", "1 + log2(N) +")  # 2 N choices, where the entry has 2 * 128
line("the same among 25", rooted(blocks), -28, 0.501)
big, small = dict(T=17, h=4, w2=.45), dict(T=7, h=0, set=65)
for label, name, cell, counts, page in (
        ("late check, 17 of 25", "pool", big, dict(late=1), -7), ("late check, 7 of 10", "pool", small, dict(late=1), -7),
        ("main form, 17 of 25", "pool", big, dict(late=0), -1), ("main form, 7 of 10", "pool", small, dict(late=0), -4),
        ("commitments by one sample, 17 of 25", "samples", big, {}, -9)):
    line("lasting engine key, 2^10 set-ups and stores, " + label, rooted(rom("glaze-lasting-" + name, **cell), Rs=10, ns=10, **counts), page, 0.501)
cores = rom("nunatak-cores-masks", T=13)
line("Nunatak on cores", rooted(cores), -0.2)

print("3. security/README.md, under Table 1: log2 of the cap on calls of the hedged signer, one for each attempt or, in Yedoma, each carried attempt")
calls = [(label, gates.env(rom(name, T=t), None, {})[count]) for label, name, t, count in (
    ("majority Gyre, short masks", "gyre", 17, "Qa"), ("majority Gyre, band opening", "gyre-band", 17, "Qa"), ("helped Gyre", "gyre-helped-masks", 13, "Qa"),
    ("Yedoma", "yedoma", 13, "Qc"), ("Nunatak", "nunatak-masks", 2, "Qa"))]
line(*calls[0], 66.4)
line(*calls[1], 66.4)
line(*calls[2], 66.7, 0.3, True)  # inside the range of the page
line(*calls[3], 66.7, 0.1, True)
line(*calls[4], 66.7)

print("4. security/README.md, online errors as binary logarithms, which the page rounds up")
line("tossed proof, 64 groups a run, 2^10 set-ups and stores", E.online(rom("glaze-lasting-pool", **big), toss=1, ng=6, Rs=10, ns=10), -58, 1, True)
line("Glaze, 7 of 10, under the guess", E.online(rom("glaze", T=7), Ad=1), -58)
for name in ("glaze-more-signers", "glaze-87"):
    line(name.replace("glaze-more-signers", "Glaze with more signers").replace("glaze-87", "Glaze on ML-DSA-87") + ", 17 of 25, under the guess",
         E.online(rom(name, T=17), Ad=1), -44, 1, True)

print("5. security/README.md, Rime on a ramp, 14 stores: 64 sorts of lists of 2^46 entries (proofs/rime-wider-stores.md), which fill %.1f petabytes each at 16 bytes an entry" % (2**50 / 1e15))
line("log2 of the comparisons", 6 + 46 + log2(46), 58, 1, True)

print("6. security/README.md, Rime past 2^64 sessions: bits lost by Theorem 1 of proofs/rime.md at an advantage of 2^-192, worst row of suite 1")
rows = [list(map(int, x.split())) for x in next(iter(rime.ROWS.values())).split("\n")[1:-1]]


def lost(count, order):
    """The factors e^Lambda_s and e^(Lambda / a) and the two powers under 1, by row() of rime/constants.py at this order and count."""
    rime.A, rime.QS, two, worst = order, rime.mpf(2)**count, rime.mpf(2), 0
    for T, N, K, *rest in rows:
        r, Qa = rime.row(T, N, K, *rest, 1), two**count * K
        assert r["ok"]
        lam_s = (Qa * T + 1) * (2816 * two**rime.mpf("-92.43") + two**rime.mpf("-118.1")) + Qa * rime.comb(T, 2) * 1280 * two**rime.mpf("-105.1")
        core = float(r["Lam"]) / order / log(2) - 192 * (1 - 256 / (255 * order))
        worst = max(worst, float(lam_s) / log(2) + core * (1 - 2.0**-14) + 192)
    return worst


line("2^68 sessions, order 96", lost(68, 96), 7.1, 0.1, True)
line("2^72 sessions, order 14", lost(72, 14), 37, 1, True)

print("7. security/adaptive.md, the seed: log2 of the term for ML-KEM at Q = D = 2^64, 2^34.3 ciphertexts and an advantage of 2^-128 (proofs/adaptive-seed.md, section 2)")
line("2 sqrt((D + 1) N Adv), which the page rounds up", 1 + (64 + 34.3 - 128) / 2, -13.8, 0.1, True)
line("2 c_D sqrt(N Adv), under weak tests", 1 + log2(mg.weak(64)) + (34.3 - 128) / 2, -41.4)

print("8. security/adaptive.md, majority Moulin: Theorem 2' less the static term (security/adaptive-quantum-kem.out, Table 3)")
weak = 2 * log2(mg.weak(32))
line("the weak tests at D = 2^32", weak, 7)
found = re.findall(r"^(.*?) +N0-Q .* places (\S+) .* static (\S+)$", (CALC / "security" / "adaptive-quantum-kem.out").read_text(), re.M)
for (label, places, static), page in zip(found, (12, 15, 27, 12)):
    line(label, float(places) - float(static), page, 0.501)

print("9. security/adaptive.md and proofs/adaptive-moulin-majority.md, majority Moulin: percent more bytes at degree 8 than at 4 for the busiest party, without the sealed layer (moulin/_majority_model.py)")
moulin.SEALED = False
SIZES = ((7, 10), (17, 25), (67, 100), (86, 128))  # those of moulin/majority-check-fields.py, with all parties available


def more(size):
    sent = []
    for moulin.E in (4, 8):
        sent.append([size(t, n, (t - 1) // 2) for t, n in SIZES])
    return sorted(100 * (b / a - 1) for a, b in zip(*sent))


batch = lambda attempts, pack: more(lambda t, n, f: max(moulin.Run(t, n, f, n, attempts, pack).sent))
for label, xs, low, high in (("batch of 32, unpacked", batch(32, False), 1.1, 1.1), ("batch of 32, packed", batch(32, True), 1.8, 3.5),
                             ("batch of 4, unpacked", batch(4, False), 2.8, 2.8), ("batch of 4, packed", batch(4, True), 5.0, 6.5),
                             ("key generation", more(lambda t, n, f: moulin.key_generation(f, n)), 4.4, 5.7)):
    line(label + ", least", xs[0], low)
    line(label + ", most", xs[-1], high)

spoiled = margin(E.times(rom("serac", T=17), "1"), aes=1, Ad=1), lost(68, 4096)
seen = abs(spoiled[0] + 22.0) > 0.05 and spoiled[1] > 7.1
print("control: Serac's bound doubled gives %.2f, and Rime at order 4096 loses %.2f; both leave their figures: %s" % (*spoiled, "seen" if seen else "NOT SEEN"))
sys.exit(0 if all(good) and seen and len(found) == 4 else 1)
