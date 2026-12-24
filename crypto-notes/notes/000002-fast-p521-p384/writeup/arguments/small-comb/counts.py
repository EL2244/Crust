#!/usr/bin/env python3
"""counts.py LISTING: multiplications in the bytecode programs of the C and Rust implementations (squarings included), their layouts and table sizes,
and the count of a run-time comb with one sign per base for other numbers of bases."""
import sys
from layouts import small, go, teeth

programs, name, turns = {}, None, 1
for line in open(sys.argv[1]):
    w = line.split()
    if line.startswith("P-"): name = (int(w[0][2:5]), w[2]); programs[name] = dict(plane=0, loop=0, rest=0)
    elif name and w[0] == "REPEAT": turns = int(w[1])
    elif name and w[0] == "NEXT": turns = 1
    elif name and w[0] == "TWICE": programs[name]["plane"] += 8 * int(w[1])
    elif name and w[0] in ("MUL", "MULBY", "SQR"): programs[name]["loop" if turns > 1 else "rest"] += turns * int(w[1])
total = lambda bits, *names: sum(sum(programs[bits, n].values()) for n in names)

print("multiplications in the programs of the portable backend, without the inversions")
for bits in (384, 521):
    p = lambda n, part: programs[bits, n][part]
    ecdh = total(bits, "ON_CURVE", "ONCE_COMB", "ECDH")
    print("  P-%d ECDH %d, %.1f per bit: entry and test %d, doublings %d, exit and table %d, column steps %d, end %d"
          % (bits, ecdh, ecdh / bits, p("ON_CURVE", "rest"), p("ONCE_COMB", "plane"), p("ONCE_COMB", "rest"), p("ECDH", "loop"), p("ECDH", "rest")))
    print("  P-%d key generation %d, signing %d, ECDH with stored tables %d"
          % (bits, total(bits, "PUBLIC_KEY"), total(bits, "SIGN"), total(bits, "ECDH_PREPARED")))
    print("  P-%d verification %d, with per-key tables %d"
          % (bits, total(bits, "ON_CURVE", "ONCE_COMB", "ONCE_BOTH_SUM", "COMPARE"), total(bits, "PREPARED_SUM", "COMPARE")))

# A level of k pairs as in chords of formulas.c, with the differences if both, and e further points or powers carried along.
cofactors = lambda m: 3 * m - 5 if m > 1 else 0
def level(k, both, e):
    w = k * (1 + both)
    return cofactors(k) + (w if k > 1 else 0) + (w + 1) + (k + 1 + e) + (w + e) + w
leave, common = lambda m: 9 * m, lambda m: cofactors(m) + 2 + 4 * m
print("a sum and a difference in a wide level: %d; the random scale as one more point of common: %d" % (level(9, 1, 0) - level(8, 1, 0), common(8) - common(7)))

def table(t):
    """two halves grown side by side, one tooth a level, then all sums and differences of the halves; start and powers carried"""
    hi, lo, cost = (t + 1) // 2, t // 2, 0
    for v in range(1, hi):
        idle = 1 << lo - 1 if v >= lo else 0
        cost += level((1 << v - 1) * (2 if v < lo else 1), 1, (hi - 1 - v) + max(lo - 1 - v, 0) + idle + 2)
    return cost + level(1 << t - 2, 1, 2)
print("one table, t bases, steps 2R + T of 17: multiplications, and rounds with four multiplications to a round outside the loops")
for bits in (384, 521):
    for t in range(4, 9):
        c = -(-bits // t)
        rest = 12 + leave(t + 1) + common(t + 2) + table(t) + 3
        if t == 6: assert rest + 8 * c * (t - 1) + 17 * c == total(bits, "ON_CURVE", "ONCE_COMB", "ECDH")
        print("  P-%d, %d bases, %d columns, %d points (table %d): %d, %d rounds"
              % (bits, t, c, 1 << t - 1, table(t), rest + 8 * c * (t - 1) + 17 * c, 2 * c * (t - 1) + 5 * c + -(-rest // 4)))
step = 4 + level(2, 0, 1) + level(1, 0, 1)
print("two tables of eight points, eight bases, steps (R + A) + (R + B) of %d" % step)
for bits in (384, 521):
    c = -(-bits // 8)
    tables = level(4, 1, 1) + level(8, 1, 1)     # pairs of bases, then sums and differences of the pairs
    print("  P-%d, %d columns: %d" % (bits, c, 12 + 8 * 7 * c + leave(8) + common(9) + tables + level(1, 0, 1) + step * (c - 1) + 3))

print("layouts of the programs: columns x tables, teeth of a table, how the columns are joined or where the steps begin, points and KiB without the start")
for code, rows in (("C and Rust", small()), ("Go", go())):
    for bits, field, use, c, m, join, shift, entry in rows:
        t = teeth(bits, c, m, shift)
        points = sum(1 << v - 1 for v in t)
        print("  %s, P-%d, %s, %s: %d x %d, %s, %s, %d, %.1f" % (
            code, bits, field, use, c, m, min(t) if min(t) == max(t) else "%d or %d" % (min(t), max(t)), join, points, points * entry / 128))
