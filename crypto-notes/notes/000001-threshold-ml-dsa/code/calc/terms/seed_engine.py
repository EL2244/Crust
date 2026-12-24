"""Terms and sizes that proofs/seed-engine.md prints beside its tables: Corollary 2, the set-up, Table 6, and the bounds of section 11.

Run:  python3 seed_engine.py   (under a second)

Counts come from variants/seed_engine_costs.out, the rate of AES from variants/_cores.py, and the pages of a seed from
lean/SeedEngine/Specified/Witness/SizeFigures.lean. Other inputs stand below with their source. Each check holds a figure as the page prints it.
"""
import re
import sys
from fractions import Fraction as Fr
from math import comb, log2
from pathlib import Path

CALC, bad = Path(__file__).resolve().parent.parent, []
COSTS = (CALC / "variants" / "seed_engine_costs.out").read_text()
find = lambda pattern, text=COSTS: re.search(pattern, text, re.M).groups()
lg = lambda x: log2(Fr(x).numerator) - log2(Fr(x).denominator)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


print("1. Corollary 2: the least term for F as a generator, at 2^23 rows and a coin of 32 bytes")
# A value of the coin puts 256 linear conditions on errors in bits (K has degree 256) and 11 on errors in residues (F has q^11 elements).
# Nonzero errors meet the conditions of c values if there are more rows than conditions.
bits, residues = (lg(Fr((2 ** 23 - 1) // each, 2 ** 256)) for each in (256, 11))
check("bits: 2^%.1f, printed about 2^-241 or more" % bits, round(bits, 1) == -241)
check("residues: 2^%.1f, printed 2^-237 or more" % residues, -237 <= residues < -236)

print("2. Section 9, set-up: kB sent by the mean holder, on pair keys that stand and with the run of Algorithm 6 in specs/seed-engine.md")
CIPHERTEXT = 1568  # bytes, ML-KEM-1024 (FIPS 203), one to each other holder in step 2
for n, f, unit, digits, printed in ((5, 2, "kB", 1, 6.5), (17, 8, "MB", 2, 0.35), (25, 12, "MB", 0, 73)):
    standing = comb(n, f) * (n - f - 2) * 32 / n + 64 + 32 * (n - 1)  # seeds to all but the maker and the next holder, salt, echo
    whole = standing + CIPHERTEXT * (n - 1)
    same = "%.1f" % (standing / 1e3) == find(r"^   %d, %d: ([\d.]+), [\d.]+; \d+$" % (n, f))[0]
    check("%d of %d: %.2f, as in the costs, and %.2f, printed %g %s" % (f + 1, n, standing / 1e3, whole / 1e3, printed, unit),
          same and round(whole / (1e3 if unit == "kB" else 1e6), digits) == printed)

print("3. Section 9, Table 6: 2^23 products at elements of 32 bytes")
row = {}
for most in (8, 2):
    levels, folds = map(int, find(r"^   %d \(.*?\) \((\d+), (\d+), " % most))
    row[most] = levels, folds, (folds + 2) * 0.032  # a reply for each value of a fold, for Open and for Verdict
check("the relay's replies: %.2f kB on blocks of 8 and %.2f on blocks of 2, printed 3.3 and 1.6" % (row[8][2], row[2][2]), [round(row[b][2], 1) for b in (8, 2)] == [3.3, 1.6])
for n, printed in ((5, [6.7, 3.3]), (25, [7.4, 3.9])):
    sent = [(row[b][1] + (n // 2 + 1) / n + n - 1) * 0.032 for b in (8, 2)]
    same = tuple("%.1f" % x for x in sent) == find(r"^   m 2\^23, n %d: this engine, blocks of 8 ([\d.]+) in \d+ rounds, blocks of 2 ([\d.]+)" % n)
    both = [x + row[b][2] for x, b in zip(sent, (8, 2))]
    check("%d parties: sent %.3f; %.3f, as in the costs, and with the replies %.2f; %.2f, printed %.1f; %.1f" % (n, *sent, *both, *printed), same and [round(x, 1) for x in both] == printed)
hashed = lg(Fr(14 * 2 ** 128, 2 ** 256))
check("hashed coins, 14 roots in 2^256 at 2^128 calls: 2^%.1f, printed 2^-124; with 2^64 checks this gives the 188 bits" % hashed, round(hashed) == -124 and 64 - round(hashed) == 188)
roots = 14 * row[8][0] + 2
sizes = [188 + log2(c) for c in (roots, 2 ** 23)]
less = [1 - x / 256 for x in sizes]
check("opened coins: %.1f bits at c = %d and %.1f at c = 2^23, printed 195 at 114 and 211" % (sizes[0], roots, sizes[1]), roots == 114 and [round(x) for x in sizes] == [195, 211])
check("these lie %.1f%% and %.1f%% under 256, printed about a quarter and a sixth" % (100 * less[0], 100 * less[1]), [round(1 / x) for x in less] == [4, 6])

print("4. Section 11, the caps of the Lean claims")
calls, width, salts = 2 ** 128, 2 ** 32, 2 ** 128  # Counts.Capped in lean/SeedEngine/Statement/Figures.lean
b1 = lambda count: Fr(3 * count ** 2, 2 ** 512)
term = b1((1 + width) * calls + salts)  # Counts.all in lean/SeedEngine/Statement/Simulator.lean
check("the term for B1: 2^%.1f, printed under 2^-190; control: not under 2^-191" % lg(term), Fr(1, 2 ** 191) < term < Fr(1, 2 ** 190))
run = Fr(32, 2 ** 174)  # 32 parties, and a KEM that fails with chance 2^-174
check("a run on a KEM: 2^%.0f, equal to 2^-119 at 2^%.0f runs and 2^%.0f at 2^64, printed 2^-169, 2^50 and 2^-105" % (lg(run), -119 - lg(run), lg(run) + 64),
      [lg(run), -119 - lg(run), lg(run) + 64] == [-169, 50, -105])

print("5. Section 11, a search over keys of 256 bits at the work of a solver")
lean = (CALC.parent.parent / "lean/SeedEngine/Specified/Witness/SizeFigures.lean").read_text()
pages, seeds = int(find(r"\.count k = (\d+)\)", lean)[0]), comb(25, 12)
work = pages * seeds * 2 ** 120
check("%d pages on %d seeds: 2^%.2f calls for a call that reads, and 2^%.2f at 2^120, printed 2^163.6" % (pages, seeds, lg(pages * seeds), lg(work)), round(lg(work), 1) == 163.6)
one, terms = lg(Fr(work, 2 ** 256)), lg(Fr(work * 25 * 2 ** 64, 2 ** 256))
check("one term 2^%.1f, and 25 terms for each of 2^64 runs 2^%.1f, printed 2^-92.4 and about 2^-24" % (one, terms), round(one, 1) == -92.4 and round(terms) == -24)
a, b, c = map(float, find(r"^AES, GF = ([\d.e]+) \* ([\d.]+) / ([\d.]+),", (CALC / "variants" / "_cores.py").read_text()))
seconds = float(find(r"cores, ring top, 128 attempts, 24 cores, 12 of 25 \{\} \| .*?\), \d+, ([\d.]+) s")[0])  # the largest row of Table 4
blocks = lambda rate: 64 + log2(25 * seconds * rate / 128)
check("2^64 batches of %.0f core-seconds at 25 parties, at the count's %.1f GB/s: 2^%.1f blocks of AES, printed under 2^104" % (seconds, a * b / c / 8e9, blocks(a * b / c)), blocks(a * b / c) < 104)
print("     the same time at the 12 GB/s of the crate (section 9, Work): 2^%.1f blocks" % blocks(12e9 * 8))
after = lg(Fr((2 ** 128 + 2 ** 105) * 2 ** 69, 2 ** 256))
check("2^128 steps with 2^105 more, over 2^69 terms: 2^%.3f, printed 2^-59" % after, round(after, 3) == -59)
sys.exit(1 if bad else 0)
