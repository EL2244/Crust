"""Numbers for proofs/lower-bounds/robust.md, sections 3 to 6.

Run:  python3 robust.py              prints the tables and checks each printed figure
      python3 robust.py --controls   changes constants of the model; each check must then fail
"""
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def ctl(true, wrong):
    return wrong if CONTROLS else true


print("1. Sessions that open before one ends, under ROAST's rule, at N = 3f + 1")


def forced(f, rounds):
    """The largest product of at most f radices r >= 2 with sum(r - 1) <= R and sum(r) + f - j <= N."""
    room = min(rounds, 3 * f + 1 - f)  # sum(r) + f - j <= N says sum(r - 1) <= N - f

    @lru_cache(None)
    def best(levels, left):
        return max([1] + [(x + 1) * best(levels - 1, left - x) for x in range(1, left + 1)]) if levels else 1

    return best(ctl(f, f // 2), room)  # the smallest radix of a best choice is far below N - 2f + 1 here


rows = [(8, 12), (8, 19), (33, 19)]
for f, r in rows:
    print(f"   N = {3 * f + 1}, {r} rounds: at least {forced(f, r):,}, at most {comb(f + min(r, 2 * f + 1), f):,} on lists of 2f + 1")
check("1,296 and 8,748 sessions at 25 parties, 524,288 at 100", [forced(*x) for x in rows] == [1296, 8748, 524288])
check("at most 125,970 and 1,081,575 at 25 parties, on lists of 17",
      (comb(ctl(8, 9) + 12, 12), comb(8 + 17, 8)) == (125970, 1081575))

print("\n2. Blocks lost with no clock, at N = 3f + 1")


def loss(f, saved):
    n = 3 * f + ctl(1, 9)
    return sum(f + 1 - j - Fraction(saved * (f - j), n - j) for j in range(f))


for f in (8, 33):
    print(f"   N = {3 * f + 1}: all free parties {f * (f + 3) // 2}, any rule at least {float(loss(f, 2)):.2f}, one rule at most {float(loss(f, 1)):.2f} if the cheaters start in a uniform order")
check("44 and 594 blocks for lists of all free parties",
      [sum(f + ctl(1, 2) - j for j in range(f)) for f in (8, 33)] == [44, 594])
check("at least 40.7 at 25 parties, and at most 42.4 in a uniform order", 40.7 <= loss(8, 2) < 40.8 and 42.3 < loss(8, 1) <= 42.4)
check("at least 581 at 100 parties", 581 <= loss(33, 2) < 582)
check("all but 2f/3 of f(f + 3)/2, for f up to 200",
      all(loss(f, ctl(2, 9)) >= Fraction(f * (f + 3), 2) - Fraction(2 * f, 3) for f in range(1, 201)))
f, m = 8, ctl(17, 25)
check("a random value costs 2.67 field elements when f of 25 parties owe answers",
      round((2 * f - 1) / (m - f) + (2 * f + 1) / m, 2) == 2.67)

print("\n3. Values on one polynomial beside s silent parties")


def slots(n, s, f):
    return (n - s - 2 * f + ctl(1, 3)) // 2


print(f"   N = 25, f = 8: {[slots(25, s, 8) for s in range(9)]} for s = 0 to 8")
check("five values with all live, one beside 8 silent, nine if those are the faulty ones",
      (slots(25, 0, 8), slots(25, 8, 8), slots(25, 8, 0)) == (5, 1, 9))
check("for N <= 3f an engine bears fewer than f of the N - f live parties",
      all((n - f - ctl(1, -1)) // 2 < f for f in range(1, 60) for n in range(f + 1, 3 * f + 1)))

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
