#!/usr/bin/env python3
# python3 calc/terms/nunatak_cores.py   (from code/)
# Terms of proofs/nunatak-cores.md, nunatak-cores-as-specified.md, nunatak-cores-lifts.md, nunatak-cores-refresh.md and nunatak-cores-resets.md,
# and of the sections on cores in lean/GUIDE-moulin.md.
# Logarithms are binary. Each line gives the computed value and the figure of the page, and fails if the figure is not met.
import re
import sys
from fractions import Fraction
from math import comb, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(CALC / "variants"))
bad = []


def line(name, pattern):
    """The numbers of the one line of a stored output that matches."""
    found = [m for m in (re.search(pattern, x) for x in (CALC / name).read_text().splitlines()) if m]
    assert len(found) == 1, (name, pattern)
    return [float(x) for x in found[0].groups()]


def show(label, value, page, met):
    print("%s %s: %s; page: %s" % ("ok  " if met else "FAIL", label, value, page))
    if not met:
        bad.append(label)


def rounds(label, value, page, digits=1):
    show(label, "%.2f" % value, "%.*f" % (digits, page), abs(value - page) <= 0.5 * 10.0**-digits)


def under(label, value, page):
    show(label, "%.2f" % value, "under %g" % page, value < page)


def over(label, value, page):
    show(label, "%.2f" % value, "over %g" % page, value > page)


# The counts of blocks and the factor c_D are the functions of variants/nunatak_cores_terms.py.
source = CALC / "variants" / "nunatak_cores_terms.py"
NC = {"__file__": str(source)}
exec(source.read_text().split('\nprint("1. Blocks')[0], NC)
add, TERMS = NC["add"], "variants/nunatak_cores_terms.out"
N, f, CALLS = 25, 8, 128

print("1. nunatak-cores.md, section 3: Mask above the key's instance (margins/masks.out)")
gaps = line("margins/masks.out", r"cells at r = 11: core ([\d.]+), .* gates ([\d.]+), quantum sieve ([\d.]+);")
loss = log2(3) + 67
rounds("the loss of 3 2^67 terms", loss, 68.6)
rounds("the loss at 2^64 batches of 32, as in the margins", log2(3) + 64 + log2(32), 70.6)
for model, gap, left in zip(("core-SVP", "gates", "quantum gates"), gaps, (18, 11, -4)):
    over("linear rule, %s, %.2f less the loss" % (model, gap), gap - loss, 60)
    x = gap - 2 * loss
    show("root rule, %s, whole bits left after twice the loss" % model, "%.2f" % x, "%d" % left, x // 1 == left)

print("2. nunatak-cores-as-specified.md, after Lemma N4: the cap (f + 1)/(N - f) of one caller, as a share of Q")
cap = lambda n, t: Fraction(t + 1, n - t)
for (n, t), page in (((25, 8), Fraction(9, 17)), ((29, 8), Fraction(3, 7)), ((31, 1), Fraction(1, 15)), ((17, 8), Fraction(1))):
    show("f = %d among %d" % (t, n) + (", the case N = 2f + 1" if n == 2 * t + 1 else ""), cap(n, t), page, cap(n, t) == page)
rounds("sets of 2f + 1 that rotate, 9 of 29", float(29 * cap(29, 8) / 17), 0.73, 2)
least = line("variants/cores_joined_parts.out", r"so they use ([\d.]+) attempts or more in the mean")[0]
for attempts, why in ((least, "the least mean in variants/cores_joined_parts.out"), (8, "as the page rounds")):
    rounds("signatures at Q = 2^64, 8 among 25, %g attempts each (%s)" % (attempts, why), 64 + log2(cap(N, f) / attempts), 60, 0)

print("3. nunatak-cores-as-specified.md, after Proposition 2: blocks of the long streams of one key, 8 among 25, Q = 2^69")
row = next(r for r in NC["ROWS"] if r[0] == "8 among 25, slots")
joined, seeds = 69 + log2(N * cap(N, f)), log2(comb(N - 1, f))
rounds("attempts that the holders join", joined, 72.7)
rounds("seeds that a holder reads", seeds, 19.5)
for exact, form in ((False, "coarse"), (True, "exact")):
    blocks = lambda a: max(log2(sum(x[2] for x in NC["sizes"](NC["batch"](row, exact, a, stages))) / a) for stages in (1, 3, 6))
    under("blocks of a seed for an attempt, by the upper count B', %s form, batches of one" % form, blocks(1), 15)
    show("the same is largest at batches of one, among 1 to 64", "%.2f at 64" % blocks(64), "taken on batches of one", all(blocks(a) <= blocks(1) for a in range(2, 65)))
rounds("blocks in W", joined + seeds + 15, 107.2)
rounds("blocks in the work 3 (f + 2) W of a solver in (b)", joined + seeds + 15 + log2(3 * (f + 2)), 112.1)

print("4. nunatak-cores-lifts.md, after Table 3: the search D Q 2^-225 among challenges, Q = 2^128, four keys on each list")
guess = lambda lists: 2 + lists + log2(sum(comb(N, j) for j in range(f + 1)) + comb(N, 2))
rounds("the factor 4 N_L Lambda at 2^10 lists", guess(10), 32.8)
for D, keys, guessed in ((64, -21, -0.2), (40, -45, -24.2)):
    rounds("D = 2^%d, 2^10 lists, no guess, 2^12 keys" % D, D + CALLS - 225 + 12, keys, 0)
    rounds("D = 2^%d, 2^10 lists, in the guess" % D, D + CALLS - 225 + guess(10), guessed)
cell = r"(-[\d.]+) (-[\d.]+) (-[\d.]+) -[\d.]+"
entries = [x for cells in ("21.2", "31.2") for x in line(TERMS, r"2\^10 \| 2\^%s \| 2\^64 \| %s \| %s \|" % (cells, cell, cell))]
under("largest entry of Table 3 with no guess", max(entries), -21)
over("D = 2^64, 2^20 lists, in the guess", 64 + CALLS - 225 + guess(20), 0)

print("5. nunatak-cores-refresh.md, ML-KEM over tries: 8 among 25, one set-up and 2 N (N - 1) cells for each try, failures at 2^-174.8")
cells = lambda tries: log2((2 * tries + 1) * N * (N - 1))
for tries, count, failed in ((120, 17.1, -157), (3650, 22.1, -152)):
    rounds("cells after %d tries" % tries, cells(tries), count)
    under("failed decapsulations after %d tries" % tries, cells(tries) - 174.8, failed)
depth = 2 * log2(NC["c_d"](64))
rounds("c_D squared at D = 2^64", depth, 8.9)
rounds("bits that 3,650 tries use in the adaptive game of (c)", cells(3650) + depth, 31, 0)
reserve = line("margins/tables.out", r"^\| ML-KEM-1024 \|(?: \+[\d.]+ \|){4} \+([\d.]+) \|$")[0]
rounds("the reserve of ML-KEM-1024 at depth 2^64 (margins/tables.out)", reserve, 31, 0)

print("6. nunatak-cores-resets.md: the search among keys of plain streams, one key, 8 among 25, with c holders corrupted")
stored = line(TERMS, r"8 among 25, slots, coarse .* \| [\d.]+ -[\d.]+ (-[\d.]+) -[\d.]+ \| [\d.]+ -[\d.]+ (-[\d.]+) -[\d.]+ \| [^|]*$")
for case, names, page in zip(("priced", "caps"), (64 + log2(6.5 / 32), joined), stored):
    streams = lambda c: log2(comb(N - c, f - c)) + names + log2(3)      # under the seeds of the sets that hold all c
    term = [add(add(CALLS, streams(0)) + streams(c) - 256, streams(0) - 450) for c in range(f + 1)]
    show("%s, c = 0, rounded up as in %s" % (case, TERMS), NC["up"](term[0]), "%.1f" % page, float(NC["up"](term[0])) == page)
    show("%s, the term falls as c grows" % case, " ".join("%.1f" % x for x in term), "largest at c = 0", term == sorted(term, reverse=True))
    rounds("%s, bits from c = 0 to c = 8" % case, term[0] - term[f], 20, 0)

print("7. lean/GUIDE-moulin.md: the terms on key and masks in gates, under the linear rule and the root rule, at the caps that the claims InNumbers state")
LEAN = "../../lean/"
key, target = (line("margins/tables.out", r"^\| ML-DSA-65, %s \|(?: [\d.]+ \|){5} ([\d.]+) \|" % p)[0] for p in ("MLWE", "SelfTargetMSIS"))
HASH = 18                                                               # gates for a call
for claim, pattern in (("NunatakCores/Statement/Online", r"Q ≤ 2 \^ (\d+) → h ≤ 2 \^ (\d+)"), ("NunatakCores/Entries/Statement", r"Q ≤ 2 \^ (\d+) → h \+ 8 \* m ≤ 2 \^ (\d+)"),
                       ("NunatakCores/Wire/Statement", r"Q ≤ 2 \^ (\d+) → h \+ 4 \* m ≤ 2 \^ (\d+)"), ("NunatakCores/Wire/All/Statement", r"Q ≤ 2 \^ (\d+) → h \+ 16 \* m ≤ 2 \^ (\d+)")):
    Q, h = line(LEAN + claim + ".lean", pattern)
    one = h + HASH - key
    print("   %s: 2^%d attempts, 2^%d calls" % (claim, Q, h))
    rounds("key-only forgery, by MLWE and SelfTargetMSIS", add(one, h + HASH - target), -58, 0)
    over("3 Q terms on the key's instance", log2(3) + Q + one, 0)
    rounds("calls from which they pass 1", key - HASH - log2(3) - Q, 117, 0)
    rounds("attempts from which they pass 1", -one - log2(3), 56, 0)
    own = one - gaps[1]
    rounds("3 Q terms at the masks' width, r = 11", log2(3) + Q + own, -138, 0)
    rounds("the same under the root rule", log2(3) + Q + own / 2, -35, 0)
widths = [line("margins/masks.out", r"hash left alone, %s values: .* gates ([\d.]+), quantum" % w)[0] for w in ("288 and 18", "180 and 27", "126 and 36")]
narrow, wide = min(widths), max(widths)
for claim, pattern in (("NunatakCores/Plain/Statement/Online", r"Q ≤ 2 \^ (\d+) →"), ("HelpersCores/Statement/Signers", r"Q ≤ 2 \^ (\d+) → Qg ≤ 2 \^ 128"),
                       ("HelpersCores/Wire/Statement/Game", r"Q ≤ 2 \^ (\d+) → Qg ≤ 2 \^ 128")):
    Q = line(LEAN + claim + ".lean", pattern)[0]
    print("   %s: 2^%d attempts, the work of 2^%d calls" % (claim, Q, CALLS))
    one = CALLS + HASH - key
    rounds("the stock forger, by MLWE and SelfTargetMSIS", add(one, CALLS + HASH - target), -58, 0)
    over("3 Q terms on the key's instance", log2(3) + Q + one, 0)
    rounds("3 Q terms at the narrowest of the specified widths", log2(3) + Q + one - narrow, -61, 0)
    over("the same under the root rule, at the widest", log2(3) + Q + (one - wide) / 2, 0)

print("all figures are met" if not bad else "a check of the figures failed")
sys.exit(1 if bad else 0)
