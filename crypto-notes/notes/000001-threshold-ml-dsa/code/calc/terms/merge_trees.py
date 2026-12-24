#!/usr/bin/env python3
"""python3 merge_trees.py

Figures of four pages that no other script prints: proofs/adaptive-mobile.md (receipts, erasure by a key),
proofs/moulin-engine-modules.md (products), proofs/moulin-engine-sizes.md (losses) and proofs/moulin-forms-steps.md (the audit at its cap).
Sizes, chances and losses are base-2 logarithms. Only the standard library is used."""
import re
import sys
from importlib import import_module
from math import exp, log2, pi, sin, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CALC / "moulin"))
bad = 0


def check(name, ok):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name)


def add(*xs):
    top = max(xs)
    return top + log2(sum(2.0 ** (x - top) for x in xs))


print("adaptive-mobile.md, false receipts, by Theorem 3 of quantum-lift.md")
places = log2(25 * 36525)                      # section 5 of the page: 25 parties, a century of daily refreshes


def receipt(bits, n=None, Q=None, D=None):     # (sqrt((n + N_id) eps) + 2 sqrt(D Q eps))^2, with eps = N_id (2^-512 + 2^-bits)
    eps = places + add(-512, -bits)
    calls = places if n is None else add(n, places)
    return calls + eps if Q is None else 2 * add((calls + eps) / 2, 1 + (D + Q + eps) / 2)


for size, printed in ((64, (-363, -297)), (32, (-108, -42))):
    got = receipt(8 * size, n=128), receipt(8 * size, Q=128, D=64)
    check("2^%.1f places, 2^128 queries, a hash of %d bytes: classical %.1f, in 2^64 layers %.1f; page %d and %d" % (places, size, *got, *printed),
          all(p - 0.5 < g <= p for g, p in zip(got, printed)))

print("adaptive-mobile.md, erasure by destroying a key: the term 2 sqrt(D Q / 2^kappa) at Q = 2^128 and D = 2^64")
for size, printed in ((32, -31), (64, -159)):
    got = 1 + (64 + 128 - 8 * size) / 2
    check("a key of %d bytes: %.1f; page %d" % (size, got, printed), got == printed)

print("moulin-engine-modules.md, section 8: products of elements for one form on a batch of 32")
count, pairs, _ = import_module("engine_layouts").batch(32)
rank, centre, met = [0] * count, [False] * count, [[] for _ in range(count)]
for a, b in pairs:                             # the choice of centres in pairs.rs of prototypes/moulin-modules/modules.patch
    rank[a] += 1 if a == b else 2
    rank[b] += 0 if a == b else 2
for a, b in pairs:
    if a != b and not centre[a] and not centre[b]:
        centre[a if rank[a] > rank[b] else b] = True
    at, other = (b, a) if centre[b] else (a, b)
    met[at].append(other)
alone = sum(m == [k] for k, m in enumerate(met))
shared = [m for k, m in enumerate(met) if m and m != [k]]
others, k1, pieces = sum(map(len, shared)), 64, 64
square = k1 * (k1 + 1) // 2 + k1
total = pieces * (alone * square + len(shared) * k1 * k1 + others * k1)
check("a matrix by a vector %d, a pair %d, a square alone %d; page 4,096, 64 and 2,144" % (k1 * k1, k1, square), (k1 * k1, square) == (4096, 2144))
check("%d pairs: %d squares alone, %d others around %d ciphertexts; page 120, 56 and 21" % (len(pairs), alone, others, len(shared)),
      (alone, others, len(shared)) == (120, 56, 21) and max(map(len, shared)) <= 5)   # a turn of the prototype serves five pairs
check("all 64 pieces: %s products; page 2.2e7" % format(total, ","), round(total / 1e6) == 22)
string = float(re.search(r"samples ([\d.]+) GB", (CALC / "moulin/engine_modules.out").read_text())[1])
check("four expansions of %.2f GB (moulin/engine_modules.out): %.1f GB; page about 14" % (string, 4 * string), round(4 * string) == 14)

print("moulin-engine-sizes.md, section 6: losses at Q_c = 2^22 + 1 and Q_run = Q_one = 2^64")
QC, RUN = 2**22 + 1, 2**64
for row, k2, trap, printed in ((2, 16, 12, (94, 34, 100.0)), (4, 38, 14, (94, 36, 101.3))):   # ranks of Table 1, Trap of Table 3
    got = log2(256 * QC * RUN), trap + log2(QC + 1), log2(256 * (4 * k2 + 1) * (QC + 1) * RUN)
    check("row %d, escrow: static %.2f and %.2f, adaptive (Theorem 3) %.2f; page %d, %d and %.1f" % (row, *got, *printed),
          [round(x, 1) for x in got] == list(printed))
check("row 4, first problem: static %.2f, adaptive %.2f; page 65.6 and 66" % (log2(3 * RUN), log2(4 * RUN)), round(log2(3 * RUN), 1) == 65.6 and 4 * RUN == 2**66)
check("control: row 3 gives %.2f, the 102.0 of Table F2 of block-sessions-lifts.md" % log2(256 * 257 * (QC + 1) * RUN), round(log2(256 * 257 * (QC + 1) * RUN), 1) == 102.0)

print("moulin-forms-steps.md, Lemma 1: the audit at K_a (2f + 1) = 155,000")
q = 8380417
bound = lambda size: sqrt(16.054 * 2816 * size)      # B_a, section 7.2 of specs/moulin-majority.md
closed = lambda x: (0.0871 + x) / (0.2026 - 0.811 * x)


def row_passes(b):                             # the kernel's mean over its least value, term by term
    n, t = int(q // (4 * b)), pi * b / q
    return (1 + 2 * sum((1 - j / n) * exp(-32 * (pi * j * b / q) ** 2) for j in range(1, n))) / (sin(n * t) ** 2 / sin(t) ** 2 / n)


top = bound(155000)
check("B_a is %.1f, under 83,710, and q/100 is %.1f" % (top, q / 100), top < 83710 < q / 100)
check("B_a / q at K_a = 60 and f = 63 is %.5f, under 1/400" % (bound(60 * 127) / q), bound(60 * 127) / q < 1 / 400)
check("the closed form at 1/100 is %.4f / %.5f = %.5f, under 1/2" % (0.0871 + 0.01, 0.2026 - 0.00811, closed(0.01)), closed(0.01) < 0.5)
rows = [(row_passes(b), closed(b / q)) for size in range(1000, 155001, 1000) for b in [bound(size)]]
check("the sum itself lies under the closed form on a grid of sizes up to the cap, and is %.3f at the cap" % rows[-1][0], all(x < y for x, y in rows))
check("control: at twice the cap the closed form is %.3f, over 1/2" % closed(bound(310000) / q), closed(bound(310000) / q) > 0.5)
sys.exit(1 if bad else 0)
