#!/usr/bin/env python3
"""Further figures of proofs/glaze-lasting-samples-state.md (ST), glaze-lasting-setup-modules.md (SM) and glaze-modules.md (GM).
Run: python3 glaze_lasting_c.py   (from code/calc/terms; a few seconds)

Prices and levels are read from ../margins/tables.out, and sums of a whole bound come from ../margins/_entries.py on the stored prices, so no lattice
instance is priced here. Other inputs are read from the outputs that a line names. Logarithms are base 2. A line ends in ok if the page's figure is met.
"""
import importlib
import os
import re
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb, floor, log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
en = importlib.import_module("_entries")
read = lambda path: open(os.path.join(HERE, path)).read()
failed = []


def show(label, got, holds, page):
    failed.extend([] if holds else [label])
    print("   %s: %s  %s" % (label, got, "ok" if holds else "FAIL, the page has " + page))


TABLES = read("../margins/tables.out")
level = {m: float(re.search(r"^\| %s \| ([\d.]+) " % m, TABLES, re.M).group(1)) for m in ("gates", "core", "rough")}


def price(name):
    """Core, Rough and gates of a line in the table Instances."""
    cells = next(x for x in TABLES.split("### Instances\n")[1].splitlines() if re.match(r"\| %s\W? \|" % re.escape(name), x)).split(" | ")
    return dict(zip(("core", "rough", "gates"), map(float, cells[3:6])))


print("1. ST, under Table 3: 1.007 * 20 R_s^2 hops on MLWE_own for one pair, bits over ML-DSA-65 in gates, Core, Rough")
own = price("Glaze's own secret for samples")
for name, rs, page in (("one set-up", 0, [15, 11, 11]), ("the cap", 10, [-5, -9, -9])):
    left = [own[m] - level[m] - log2(1.007 * 20) - 2 * rs for m in ("gates", "core", "rough")]
    show(name, ", ".join("%+.1f" % x for x in left), [round(x) for x in left] == page, str(page))
show("a sum over 24 partners", "%.1f" % log2(24), round(log2(24), 1) == 4.6, "4.6")

two = lambda x: Fr(2) ** x
lg = lambda x: log2(x.numerator) - log2(x.denominator)


@lru_cache(None)
def pair(F):
    """p_F of section 2, and Lemma X7 (a) at F = 0, as in Table 1."""
    return two(-100) + sum(comb(8, a) * comb(8, b) * comb(4, e) * (two(-5 * (20 - a - b - e)) + (F + 1) * min(1, max(two(-131 + 11 * (e + min(a, b))), two(7 - 11 * (20 - a - b - e)))))
                           for a in range(9) for b in range(9) for e in range(5) if F and a + b + e <= F)


@lru_cache(None)
def four(n, F, left):
    """Proposition 4 (d): sweeps that may stop s steps early, with the product of the numbers s at most 4."""
    return Fr(1) if n == 0 else max(Fr(s, 2048) * four(n - 1, F, left // s) + ((1 - Fr(s, 2048)) * four(n - 1, F - 1, left) if F else 0) for s in range(1, left + 1))


residue = lambda F: two(-132 + 11 * F if F < 2 else -110 + 11 * min(8, (F - 2) // 2))  # Proposition 4 (c); an odd F from 3 on uses F - 1 marks
best = lambda F: max(residue(F), four(20, F, 4))  # the sweep of (b) lies under (d)
stored = {int(f[0]): (float(f[2]), max(float(f[-3]), float(f[-1]))) for f in (x.split() for x in read("../variants/glaze_lasting_samples_state.out").splitlines()) if f[0].isdigit() and f[1] == "|"}
print("2. ST, under Table 1: bits from p_F down to the best attack of Proposition 4")
show("control, p_F and the best attack against glaze_lasting_samples_state.out", "%d lines" % len(stored),
     len(stored) == 12 and all(-1e-9 <= p - lg(pair(F)) < 0.1 and -1e-9 <= lg(best(F)) - a < 0.1 for F, (p, a) in stored.items()), "the stored lines")
gap = lambda F: lg(pair(F)) - lg(best(F))
for name, Fs, lo, hi in (("F = 1 and even F up to 12", (1, 0, 2, 4, 6, 8, 10, 12), 27, 34), ("odd F from 3 to 11", (3, 5, 7, 9, 11), 35, 40), ("F = 16", (16,), 23, 23.5)):
    show(name, ", ".join("%d: %.1f" % (F, gap(F)) for F in sorted(Fs)), all(lo <= gap(F) <= hi for F in Fs), "%s to %s" % (lo, hi))

print("3. ST, Limits: the term for digits, 1.007 R R_s m (T - 1) p_F at 17 of 25")
term = lambda F, rs, r=0: log2(1.007 * 9 * 16) + r + rs + lg(pair(F))
first = lambda over, rs, r=0: next(F for F in range(21) if term(F, rs, r) > over)
void = [first(0, 10, r) for r in (0, 10, 20)]
show("void at the cap from F, at R = 1, 2^10, 2^20", void, void == [14, 12, 10], "14, 12, 10")
BOUND = read("../variants/glaze_lasting_samples_bound.out").split("\n5. ")[0]
for form, rs, page in (("no lever", 10, 2), ("A to C", 10, 3), ("no lever", 0, 4), ("A to C", 0, 4)):
    online = float(re.search(r"142, %s, %d; 0 \| \S+ (\S+) \|" % (form, rs), BOUND).group(1))  # rounded up, at 2^64 runs
    F = first(online, rs)
    show("row 142, %s, 2^%d set-ups: online error 2^%.1f, passed from F" % (form, rs, online), "%d (2^%.1f, after 2^%.1f)" % (F, term(F, rs), term(F - 1, rs)),
         F == page == first(online - 0.1, rs), str(page))

print("4. SM, caption of Table 4: the entry glaze-lasting-pool in gates, at 2^10 set-ups and stores")
r142, r211 = en.entry("glaze-lasting-pool", "ROM", T=17, h=4, w2=0.45), en.entry("glaze-lasting-pool", "ROM", T=7, h=0, w2=1.475)
for name, d, over, page in (("row 142, rank 18", r142, dict(mod=1), 5.0), ("row 142, rank 32", r142, dict(mod=2), 0.1), ("row 142, rank 32, two names", r142, dict(mod=2, G=1), -0.9),
                            ("row 211, rank 18", r211, dict(mod=1), 0.2), ("row 211, rank 32", r211, dict(mod=2), -0.4)):
    x, = en.margins(d, Rs=10, ns=10, **over)
    show(name, "%+.1f" % x, round(x, 1) == page, str(page))
hops = lambda N, T, k=32: 2 * k + (N - T + 1) * (N // 2 + 10)  # Lemma SM3
show("hops a run at 7 of 10; control, at 17 of 25", (hops(10, 7), hops(25, 17)), (hops(10, 7), hops(25, 17)) == (124, 262), "124; 262")

print("5. SM, reading the bound: work of a reduction, log2 of gates by schoolbook methods, at N = 32 and 2^15 runs or sessions")
mul = lambda bits: 6 * bits * bits  # an AND and a full adder for each pair of bits, as in ../margins/fixed_work.py
values = lambda N, r, k: 256 * (k + 2 * k * r) + N // 2 * 256 * (r + 1) + 10 + 2560 * r + 256 * (4 + N // 2 * 2) + 1  # lists 1, 3, 5, masks and Y_1
counted = [int(x) for x in re.findall(r"values in the matrices (\d+)", read("../variants/lasting_modules_costs.out"))]
show("control, values of the first matrix at 17 of 25 against lasting_modules_costs.out", counted, counted == [values(25, 18, 32), values(25, 32, 32)], str(counted))
work, wide = dict(roots=0, decoding=0, draws=2 ** 48 * mul(2048)), mul(2048)  # 2^24 draws a run, each a row on 2^24 normals (Lemma 10), at twice the engine's 1,024 bits
for r, k, kappa in ((18, 35, 4096), (35, 35, 8192)):
    n, handed = 128 * k * (k + 1), 2160 * 16  # rows of the hints under g and under w; under g' and under g''
    work["roots"] = max(work["roots"], 2 * (n ** 3 + handed ** 3) * wide // 3 + 2 * (n ** 2 + handed ** 2) * 2 * values(32, r, k) * mul(128))  # Cholesky, and forming the covariances
    lines = [(size, -(-v // (size - 172)) + 2) for size, v in ((kappa, values(32, r, k)), (1024, 256 * k + 2))]
    work["decoding"] = max(work["decoding"], 31 * sum(m * (8 * size) ** 3 for size, m in lines) * 3 * mul(132))  # elimination for each line of 31 cheaters
total = 15 + log2(sum(work.values()))
show("square roots, decoding, draws; sum", "%s; %.1f" % (", ".join("%.1f" % (15 + log2(x)) for x in work.values()), total), total < 95, "under 95")
calls = en.pricers["gates"].env(r142, None, {})["own"] + en.pricers["gates"].m.hash_cost
show("hash calls of 2^64 runs of pools on row 142, in gates", "%.1f" % calls, round(calls, 1) == 112.4, "112.4")
for line, name, page in (("third", "Glaze's lasting engine key, set up on modules", -91), ("first", "Samples of Glaze's set-up on modules", -99)):
    x = 10 + log2(hops(25, 17)) + calls - price(name)["gates"]
    show("these calls in the term for the hops, %s line of Table 4" % line, "2^%.1f" % x, page - 1 < x < page, "under 2^%d" % page)

print("6. GM, the root rule: price in gates less twice the loss at 2^64 runs, over ML-DSA-65")
root = lambda name, loss: price(name)["gates"] - 2 * loss - level["gates"]
show("control, Gyre's masks at a loss of 66.4 as in Table 6 of the margins", "%+.1f" % root("Gyre's masks", 66.4), "%.1f" % -root("Gyre's masks", 66.4) == re.search(r"\u2212([\d.]+), Gyre's masks \|$", TABLES, re.M).group(1), "-48.9")
x, y = root("Unaided Moulin's engine", 64 + log2(263)), root("Unaided Moulin's escrow", 64 + log2(2 * 9))
show("rank 64 with 263 hops; rank 24 with 2m hops at m = 9", "%+.1f; %+.1f" % (x, y), (round(x), round(y)) == (37, 5), "37; 5")
most = 9 * 2 ** (y / 2)
show("rank 24 meets the level at mR; first R past it at m = 9", "%.0f; %d" % (most, floor(most / 9) + 1), (round(most), floor(most / 9) + 1) == (52, 6), "52; 6")

print("7. GM, the first signature at 17 of 25, under a cap of 2^24")
POOLS, RIVALS = read("../variants/glaze_modules.out").split("\n17 of 25\n")[1], read("../variants/term_rivals.out").split("unaided, 17 of 25\n")[1]
column = lambda text, name, i: float(re.search(name + r".*?: (.*)", text).group(1).split(" | ")[i].split(";")[0])
sent, serves = map(int, re.search(r"24: a pool of \d+ attempts sends (\d+) MB, receives \d+, serves (\d+)", POOLS).groups())
each = column(POOLS, "  long", 2) - 1000 * sent / serves  # kB of a signature beside its pool
for name, row, i, kb, page in (("control, the ring with no cap", "one block, large ring", 4, 1870, 220), ("on modules", "one block per session, degree 256", 1, 1860, 220), ("on the ring", "one block, large ring", 1, 1520, 300)):
    rival = column(RIVALS, row, i)
    show("signatures of a set that match a block session, %s" % name, "%d kB, %d" % (rival, 1000 * sent / (rival - each)), rival == kb and round(1000 * sent / (rival - each), -1) == page, "%d kB, %d" % (kb, page))

print("all figures are met" if not failed else "A CHECK FAILED")
sys.exit(1 if failed else 0)
