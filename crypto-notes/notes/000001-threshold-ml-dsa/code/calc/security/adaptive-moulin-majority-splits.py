"""The search for the survivors in majority Moulin's first check, counted over the splits of the dealers between one stored table
and the lists that each search walks (security/adaptive-attacks-majority.md, section 2).

Run: python3 adaptive-moulin-majority-splits.py

The table holds the products of all sets of low to high dealers among the first a. A search walks the sets that complete
them to f + 1 among the other dealers. A covered set fits three coordinates with chance P^-3, and a run needs a search with chance M / P.
"""
from math import comb, log2

P, M = 16476570255361, 2236416


def counts(f, a, low, high):
    n = 2 * f + 1
    table = sum(comb(a, k) for k in range(low, high + 1))
    walked = sum(comb(n - a, f + 1 - k) for k in range(low, high + 1))
    covered = sum(comb(a, k) * comb(n - a, f + 1 - k) for k in range(low, high + 1))
    runs = P ** 4 / (covered * M)
    return runs + table + P ** 3 / covered * walked, runs, table, covered / comb(n, f)


def splits(f, memory=2 ** 66):
    n = 2 * f + 1
    every = ((counts(f, a, low, high), a, low, high) for a in range(1, n) for low in range(max(0, a - f), min(a, f + 1) + 1)
             for high in range(low, min(a, f + 1) + 1))
    return [x for x in every if x[0][2] <= memory]


def show(name, x):
    (steps, runs, table, share), a, low, high = x
    print("%s; %.1f %.1f %.1f; %.2f; %d, %d to %d" % (name, log2(steps), log2(runs), log2(table), share, a, low, high))


print("case; log2 of steps, runs and table; share of the sets covered; dealers in the table, sizes of its sets")
show("f = 33, fewest steps", min(splits(33)))
show("f = 42, fewest steps", min(splits(42)))
last = splits(63)
print("f = 63, fewest steps; %.1f" % log2(min(last)[0][0]))
show("f = 63, fewest runs within 2^67 steps", min((x for x in last if x[0][0] <= 2 ** 67), key=lambda x: x[0][1]))
show("f = 63, fewest steps on nine tenths of the sets", min(x for x in last if x[0][3] >= 0.9))
print("control: all sizes cover all sets:", counts(63, 64, 1, 64)[3] == 1, "; one size covers all sets:", counts(63, 64, 32, 32)[3] == 1)
