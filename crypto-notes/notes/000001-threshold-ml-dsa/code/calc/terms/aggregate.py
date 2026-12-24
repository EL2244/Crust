#!/usr/bin/env python3
"""Small figures of the proofs on aggregates: proofs/aggregate.md, aggregate-callers.md, aggregate-costs.md and aggregate-flat-forms.md.

Command: python3 aggregate.py
Logarithms are to base 2. Prices and rates are read from the stored outputs that the lines name, and nothing is estimated here.
Each line gives the value and the figure of the page, and a figure that is not met ends the script with exit code 1."""
import re
import sys
from fractions import Fraction as F
from math import comb, floor, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
bad = 0


def read(name, pattern):
    """The numbers that the groups of a pattern match in a stored output."""
    return [float(x) for x in re.search(pattern, (CALC / name).read_text(), re.M).groups()]


def lg(x):
    x = F(x)
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    return shift + log2(x / F(2) ** shift)


def show(label, value, page, holds, want=True):
    global bad
    bad += holds != want
    print("  %-104s %8s   %-16s %s" % (label, value, page, ("ok" if want else "not met, as it must") if holds == want else "FAILED"))


two = lambda e: F(2) ** e
down = lambda x: floor(10 * x) / 10

print("1. aggregate.md, costs: the early stop, 2^16 Q 2^-256 for each reduction (aggregate-costs.md, Lemma 1)")
x = 256 - 16 - log2(4 * 1024)
show("Q at which four reductions for each of 1,024 keys reach 1", "%.1f" % x, "2^228", x == 228)

print("2. aggregate.md, after Table 3: the signature term at depth 2^40")
key, = read("margins/tables.out", r"^\| q40 \| ([\d.]+)")
aes, = read("margins/checks.out", r"AES-192 against .*\['[\d.]+', '([\d.]+)'")
print("  one key %.1f (margins/tables.out), key search on AES-192 %.1f (margins/checks.out); U keys lose log U" % (key, aes))
show("16,128 keys", "%.1f" % (key - log2(16128)), "177.8", round(key - log2(16128), 1) == 177.8)
show("bits lost from 1,024 keys to 16,128", "%.1f" % log2(16128 / 1024), "4", round(log2(16128 / 1024)) == 4)
show("keys at which the term meets AES-192", "%d" % 2 ** (key - aes), "about 1,800", round(2 ** (key - aes), -2) == 1800)
low, high = 2 ** (key - 0.05 - aes), 2 ** (key + 0.05 - aes)
show("the same over the rounding of the price", "%d-%d" % (low, high), "1,024 to 2,048", 1024 < low and high < 2048)

print("3. aggregate-callers.md: Lemma 3 on blocks, and hashed sets against advice")
used = two(12) * (two(46) + 1) * two(-512)
show("used by the proof, over Q^2", "%.2f" % lg(used), "2^-454 + 2^-500", used == two(-454) + two(-500))
show("with the term 1.5 * 2^-512 of the blocks", "%.2f" % lg(used + F(3, 2) * two(-512)), "under 2^-453", used + F(3, 2) * two(-512) < two(-453))
meeting = lambda n: F(4 ** n - 3 ** n - (2 ** n - 1), 2)      # pairs of distinct sets of n indices with a common index
least = next(n for n in range(1, 600) if meeting(n) * two(-512) >= 1)
show("least number of keys with one such pair in the mean under a uniform hash of 512 bits", least, "about 257", least == 257)
clashes = 3 * two(-513)                                       # each clash: Q0 (Q0 + 2Q) / 2 new pairs at 2^-512
show("three clashes, factor on Q0 (Q0 + 2Q) 2^-512", "%.1f" % (clashes / two(-512)), "1.5", clashes == F(3, 2) * two(-512))
q0, = read("aggregate/block-terms.out", r"the step to blocks alone.* ([\d.]+)$")
show("the Q0 that this term bears (aggregate/block-terms.out, part D)", "%.2f" % q0, "2^229", floor(q0) == 229)

print("4. aggregate-costs.md, limits: the memory of a reduction, with the sizes of aggregate/reduction-costs.py")
cell = 1024 + 512 + 512 + 256                  # block, input, output and link, filed in two tables
rooted = 256 + 256 + 64 + 32                   # two pointers, head and count
index = 512 + 64 + 384 + 256                   # an entry of the list of cells; head, digest and pointer of the last pass
string = 1024 + 256                            # a block of a string that is filed
bits = 2 * cell + rooted + index + string
show("bits for each cell", bits, "under 2^13", bits < 2 ** 13)
rows = re.findall(r"^  \S.{28,}?((?:\s+[\d.]+){9})$", (CALC / "aggregate/reduction-costs.out").read_text(), re.M)
honest = max(float(r.split()[6]) for r in rows)
x = 13 + log2(2 ** (143 - 17.2) + 2 ** honest)
show("2^143 gates at 2^17.2 a call, beside 2^%.1f honest cells (the most of %d forms in part 5)" % (honest, len(rows)), "%.1f" % x, "up to 2^139", x < 139 and len(rows) == 7)

print("5. aggregate-flat-forms.md, section 1: bits lost to a list, log(c' d' / 3.2 g)")
c, = read("obstacles/extraction_cost.out", r"768, 384: [\d.]+; ([\d.]+);")
print("  log c' = %.2f (obstacles/extraction_cost.out); d' is the cap 2^40 over the depth of a call; figures are rounded down" % c)
gates, deep = read("aggregate/quantum-terms.out", r"one pass of SHA-512 in Table 6 .*: ([\d.]+) gates, depth ([\d.]+)")
lost = lambda g, d, f=3.2: c + 40 - d - g - log2(f)
for label, x, page in (("2^19.2 gates at depth 2^8, the last row of the table", lost(19.2, 8), 17.6), ("2^20 gates at depth 2^12", lost(20, 12), 12.8),
                       ("the same with the factor 3.2 left out", lost(20, 12, 1), 14.5),
                       ("2^%.1f gates at depth 2^%.1f (aggregate/quantum-terms.out)" % (gates, deep), lost(gates, deep), 9.0)):
    show(label, "%.2f" % x, page, down(x) == page)

print("6. aggregate-flat-forms.md, section 3: the losses of the standard's proof, without the two SHAKE128 terms")
print("  stockLoss (lean/Common/Ladder/Statement/Stock.lean) and loss (lean/Fips204/Statement/Derived.lean), as joined in lean/Aggregate/Half/Statement/Joined.lean,")
print("  at 2^64 requests, 13,107 passes and the bounds 11 * 2^-256 and 2^-340 of lean/Fips204/Proof/Sizes.lean")
S, L = 2 ** 64, 13107


def losses(q):
    n = q + (2 * L + 2) * S + 4
    stock = 2 * L * S * n * two(-6142) + n * n * two(-512)
    return stock + 11 * two(-256) + S * S * two(-256) + (S * L + q + 5) * two(-340) + (q + S + 5) * (2 * two(-256) + (11 + S) * two(-512))


others = 13 * 1024 + (7 * L + 2) * S + 4096
show("the forger's calls for the other keys, at 1,024 keys", "%.1f" % lg(others), "under 2^81", others < 2 ** 81)
challenge = lg(comb(256, 49) * 2 ** 49)
show("challenges of ML-DSA-65: 49 of 256 places, with signs", "%.2f" % challenge, "225.3", down(challenge) == 225.3)
for e, one, all_keys in ((128, -126, -116), (192, -63, -53)):
    x, how = lg(losses(2 ** e)), "under" if e == 128 else "about"
    meets = (lambda v, p: v < p) if e == 128 else (lambda v, p: round(v) == p)
    show("2^%d calls: one key" % e, "%.1f" % x, "%s 2^%d" % (how, one), meets(x, one))
    show("2^%d calls: 1,024 keys" % e, "%.1f" % (x + 10), "%s 2^%d" % (how, all_keys), meets(x + 10, all_keys))
    show("2^%d calls: bits under guesses of the challenge, at two calls a try" % e, "%.1f" % (e - 1 - challenge - x), "28 or more", e - 1 - challenge - x >= 28)
x = 100 - 1 - challenge - lg(losses(2 ** 100))
show("control: the same at 2^100 calls, where the term for repeated coins leads", "%.1f" % x, "28 or more", x >= 28, False)

print("7. aggregate-flat-forms.md, section 4: some of 2^64 requests is not answered in L passes")
rate, = read("security/signer-tries.out", r"^\s+65 \| [\d.]+ \| ([\d.]+) \|")
print("  a pass signs with chance above %.4f (security/signer-tries.out; gyre-joins.md, Lemma 4)" % rate)
for passes, page in ((814, -12), (1000, -29)):
    x = 64 + passes * log2(1 - rate)
    show("%d passes" % passes, "%.1f" % x, "under 2^%d" % page, x < page and round(1 - rate, 4) == 0.9371)
x = 64 + 814 * log2(1 - 1 / 5.1)
show("814 passes at the 5.1 passes in the mean of FIPS 204 (Table 1, Appendix C)", "%.1f" % x, "2^-192", x < -192)

print("all figures are met" if not bad else "a check failed")
sys.exit(1 if bad else 0)
