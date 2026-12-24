#!/usr/bin/env python3
"""Levels, moduli, rings, tables and work of other forms of Graupel's generator (security/generator.md, Table 3 and the text around it).

Run: python3 code/calc/security/generator-forms.py   (numpy; seconds)
No such form is specified, so all is a count by rules. A digit modulo 769 goes in ten levels. A level takes the bits of a level of the
look-ups, and 4.8 more for each further power of the prime above 769. Levels keep the size that they have at degree 61,440, so moduli
are least figures. A ring bears the bits a dimension that Graupel's ring bears. Work is that of _generator_work.py, and is rough: the
removal of a digit is priced as one odd look-up for each of the eight outputs, the keys below level 29 are derived as they are now,
and a ring of twice the degree serves twice the attempts.
"""
import contextlib
import io
import runpy
from math import ceil, gcd, log2
from pathlib import Path

from _generator_work import *

P = 769
print(control())
print("modulus %.1f bits; a level of the look-ups %.1f; a further power %.1f" % (MODULUS, LEVEL, POWER))
depth, lift = ceil(log2(3 * 31 + 30)), sum(BITS[9:18])
assert abs(depth * (LEVEL + 3 * POWER) / lift - 1) < 0.1 and abs(depth * LEVEL / lift - 1) > 0.1
print("the rule on the lift of the maps, %d products deep at the fourth power: %.0f bits for the %.0f of q_9 to q_17; control, no bits for powers: %.0f, which is off as it must be"
      % (depth, depth * (LEVEL + 3 * POWER), lift, depth * LEVEL))
largest = max(sum(gcd(a, m) == 1 for a in range(m)) for m in range(1, P * P) if (P * P - 1) % m == 0 and m > (P * P - 1) // 8)
bears = largest * MODULUS / DEGREE
print("slots of degree 2: the conductor divides %d, the largest degree is %d, and it bears %.0f bits" % (P * P - 1, largest, bears))
digit = ceil(log2(P))
show = lambda name, levels, bits: print("%s: %d levels, %.0f bits, degree %.0f, %s" % (name, levels, bits, bits * DEGREE / MODULUS, "inside the largest ring" if bits <= bears else "beyond the largest ring"))
for e in (2, 3, 4, 10):
    show("top digit modulo 769^%d" % e, 29 + digit * (e - 1), MODULUS + sum(digit * (LEVEL + POWER * i) for i in range(1, e)) + POWER * (e - 1))
with contextlib.redirect_stdout(io.StringIO()):
    gaps = runpy.run_path(str(Path(__file__).with_name("generator-gaps.py")))
for n in (gaps["need"](gaps["o"], 0), gaps["need"](gaps["o"], -128)):  # inner products stand beside the chain, so a layer adds its look-up alone
    show("chain of %d look-ups" % n, 29 + digit * (n - 1), MODULUS + (n - 1) * digit * LEVEL)

print("== modulo 769^2 at degree %d" % largest)
start = max(i for i, c in enumerate(CALLS) if c["op"] == "rescale" and c["lvl"] == "28") + 1
odd = CALLS[start:next(i for i, c in enumerate(CALLS) if c["op"] == "widen")]
transform = (8 + 2 + 4 + 6 + 10) / (8 + 4 + 6 + 10)                   # eight stages in X and dense axes, with one more axis for zeta_3
widest = lambda k: max(sum(BITS[a:b]) for a, b in zip(SHAPE(k)[0], SHAPE(k)[0][1:] + (29,)))
tops = lambda bits, s: {k: digits(bits, widest(k) + (s - 5) * SPECIAL) for k in model["dealt"] if counts.SHAPES[k][1] == 29}


def table(bits, s, n, seeds):
    row = lambda level, special, n=n: n * (sum(map(ceil, bits[:level])) + 30 * special) // 8
    low = sum(len(v[3]) * row(v[1], v[2]) for k, v in counts.SHAPES.items() if k in model["dealt"] and v[1] < 29) + 5 * row(8, 0) + row(6, 0)
    return 32 + 4 * row(6, 0, 15360) + 20 * row(6, 2, 15360) + low + sum(map(len, tops(bits, s).values())) * row(len(bits), s) + seeds * row(len(bits), 0)


assert table(BITS[:29], 5, DEGREE, 3) == 268738592 != table(BITS[:29], 5, DEGREE, 2)
print("the count of bytes gives the specified table, 268,738,592; control, two seed rows: %d, which is off as it must be" % table(BITS[:29], 5, DEGREE, 2))
bits = BITS[:28] + [LEVEL + POWER] * digit + [BITS[28] + POWER]
rest = raw(BLOCK, transform) * ROW / raw(BLOCK) - seconds(CALLS[:start], SHAPE, transform)
for s in (5, 10, 15):
    top = tops(bits, s)

    def raised(c, rows=48):
        c, drop = dict(c, lvl=int(c["lvl"]) + digit), int(c.get("drop", 0))
        if "key" in c:
            c["sp"] = special(bits, top[c["key"]], s, c["lvl"] + drop, drop)
        if c["op"] == "lin" and c["in"].count(",") == 47:
            c["in"] = ",".join(c["in"].split(",")[:rows])
        return c

    work = [(seconds([raised(c, rows) for c in CALLS[:start]] + [raised(c) for c in odd] * 8, lambda k: (top[k], s), transform) + rest) / ROW for rows in (30, 32)]
    print("%d special primes: %.0f bits, table %.0f MB with two seed rows, work an attempt %.2f at n = 480 and %.2f at n = 512" % (s, sum(bits) + s * SPECIAL, table(bits, s, largest, 2) / 1e6, *work))
