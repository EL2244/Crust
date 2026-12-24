#!/usr/bin/env python3
"""How far the bounds of Theorems 2 and 4 and Proposition 15 reach, and the circuit's hashing with SHAKE256.

The losses come from rows.out, the block sizes from sizes.out and the loops per signature from signer/rates.out."""

import os
from math import ceil, comb, log2
from scipy.optimize import brentq
from sets import SETS, MORE

KEYS, ACTIONS, SEED = 30, 42.5, 256  # log2 of the keys and of the actions; bits of a seed
here = os.path.dirname(os.path.abspath(__file__))


def tables(name):
    """For each set, its rows in a saved output, in order."""
    rows = {}
    for r in (line.replace("|", " ").split() for line in open(os.path.join(here, name))):
        if r and r[0].isdigit():
            rows.setdefault(int(r[0]), []).append(r)
    return rows


rows, sizes, rates = map(tables, ("rows.out", "sizes.out", "signer/rates.out"))
bits = {i: log2(comb(s[0], s[1])) + s[1] for i, s in SETS.items()}
lists = {i: log2(s[10] * float(rates[i][0][4]) * s[9]) for i, s in SETS.items()}  # list queries in one call

print("Guessing gives eps_ST = (2q)^2/|C| for q quantum queries and q/|C| for classical ones.")
print("set; log2 q at which Theorem 2 reaches 1 with 2^30 keys, quantum and classical;")
print("the same for Theorem 4 over 2^42.5 actions, quantum; bits of its term for a repeated challenge;")
print("log2 of the classical queries that guess a challenge")
for i in SETS:
    loss2, loss4, repeat = float(rows[i][0][-3]), float(rows[i][1][1]), float(rows[i][1][3])
    room2, room4 = bits[i] - KEYS - loss2, bits[i] - ACTIONS - loss4
    figures = (room2 / 2 - 1, room2, room4 / 2 - 1, repeat - ACTIONS, bits[i] - 2)
    print(i, "| %.1f %.1f | %.1f | %.1f | %.1f" % figures)
print("log2 q at which N q^2 / 2^256 reaches 1 with 2^30 seeds: %.1f" % ((SEED - KEYS) / 2))

print()
print("set; log2 of the list queries of 2^42.5 spends signed once, and of the bound of Theorem 4 at these alone")
for i in SETS:
    queries = ACTIONS + lists[i]
    print(i, "| %.1f %.1f" % (queries, ACTIONS + float(rows[i][1][1]) + queries - bits[i]))

print()
print("set; least and greatest block size of Theorems 2 and 4, their quantum core-SVP bits, and half of these;")
print("log2 of the list queries in one call, and in 2^64 calls;")
print("block size of Proposition 15, its classical bits, and log2 Q at which the bound reaches 1/2")
for i in SETS:
    s = list(map(int, sizes[i][0]))
    used, b = (s[1], s[3], s[5], s[7]), s[6]
    ends = min(used), max(used)
    bound = lambda x: 17 * 2 ** (x - bits[i]) + (34 * 2 ** (2 * x - 0.292 * b)) ** 0.5 - 0.5
    print(
        i,
        "| %d %d, %.1f %.1f, %.1f %.1f" % (*ends, *(0.265 * e for e in ends), *(0.265 * e / 2 for e in ends)),
        "| %.1f %.1f" % (lists[i], lists[i] + 64),
        "| %d %.1f %.1f" % (b, 0.292 * b, brentq(bound, 1, 200)),
    )

tree = lambda n: ceil(n / 64) + ceil(n / 1024) - 1  # BLAKE3 calls, as in bytes.py
sponge = lambda n: n // 136 + 1  # SHAKE256 permutations for an input of n bytes and a short output
print()
print("set; SHAKE256 permutations for t, tau, tag, derived tag with the signer's prefixes, and their sum;")
print("the sum in BLAKE3 calls' worth, at 38,400 and 10,416 AND gates;")
print("BLAKE3 calls for tau packed in base J_r, and at fixed width")
for i, (d, k, l1, lk, l2, q, *_) in SETS.items():
    dl, g = MORE[i][1], MORE[i][6] // 8
    n, prefix = l2 * d, g + 8
    tau = (((q // dl) ** n - 1).bit_length() + 7) // 8
    tag = 136 * ceil((prefix + 8 + 2 * g) / 136) + g + 34
    calls = [sponge(x) for x in (prefix + n * ceil(log2(q)) // 8, prefix + tau, tag, prefix + 2 * g)]
    wide = n * ceil(log2(q // dl)) // 8
    print(i, "|", *calls, sum(calls), "| %.0f |" % (sum(calls) * 38400 / 10416), tree(tau), tree(wide))
