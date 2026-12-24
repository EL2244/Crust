#!/usr/bin/env python3
"""Work of the Lean solvers for helped Gyre on their list of nonces, as the definitions evaluate, and their terms at the counts of the Lean figures.

Run: python3 gyre-helped-work.py
It serves ideas/methods/formal-methods.md, proofs/gyre-helped.md and lean/GUIDE-moulin.md. Bare.late (lean/GyreHelped/Engine/Statement/Bare.lean) keeps one record for each nonce
handed off, and Late.find searches them from the oldest at each hand-off, each round and each call of G at a new point.
A step is one comparison of names. The table of G, a map written by update, is read in one step, and one line walks it as a chain. The prices of MLWE-65 and of the masks' instance are the stored ones of margins/tables.out, in gates.
The last lines read the terms of MLWE by the linear rule of security/margins.md, at the counts of Links.Witness.total and of Engine.Lazy.SolverFigures.
"""
from math import log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
row = lambda start: next(l for l in (CALC / "margins/tables.out").read_text().splitlines() if l.startswith(start)).split("|")
PRICE = float(row("| ML-DSA-65, MLWE |")[7])      # the column Gates
MASKS = float(row("| Gyre's masks | 1,280")[6])   # the same column
CALL = 18              # log2 of the gates for a call of a hash, in this cost model
PER_SIGNATURE = 2.5    # log2 of the attempts for a signature
STEP = log2(72)        # gates for a step, as in Table 12 of security/margins.md


def played(n, honest):
    """Comparisons in a run of n attempts, each with a hand-off and rounds 1 and 2 of the honest signers."""
    handed, steps = [], 0
    def find(name):
        nonlocal steps
        for record in handed:
            steps += 1
            if record == name: return
    for name in range(n):
        find(name)
        handed.append(name)
        for _ in range(2 * honest): find(name)
    return steps


formula = lambda n, honest: n * (n - 1) // 2 + honest * n * (n + 1)
assert all(played(n, h) == formula(n, h) for n in (1, 7, 60) for h in (1, 13))

n = 64 + PER_SIGNATURE
terms = n + log2(3)
print("price 2^%.1f gates, 2^%.1f attempts, 2^%.1f terms of MLWE-65" % (PRICE, n, terms))
for honest in (1, 13):
    c = log2(0.5 + honest)
    print("%2d honest signers: 2^%.1f steps a solver; the terms sum to 2^%.1f at a gate a step and 2^%.1f at 72; they reach 1 at 2^%.1f and 2^%.1f signatures"
          % (honest, 2 * n + c, terms + 2 * n + c - PRICE, terms + 2 * n + c + STEP - PRICE,
             (PRICE - log2(3) - c) / 3 - PER_SIGNATURE, (PRICE - log2(3) - c - STEP) / 3 - PER_SIGNATURE))
print("calls of G on a full list at which the terms of MLWE-65 reach 1: 2^%.1f at a gate a step, 2^%.1f at 72" % (PRICE - terms - n, PRICE - terms - n - STEP))
print("calls of G at which the forger of the stock signer passes this price: 2^%.1f and 2^%.1f" % (PRICE - n, PRICE - n - STEP))
print("the same with the table of G walked, Q (Q - 1) / 2 links for Q new calls: 2^%.1f and 2^%.1f" % ((PRICE + 1) / 2, (PRICE + 1 - STEP) / 2))

total = 67 + log2(3)
own, wide = total + 128 + CALL - PRICE, total + 128 + CALL - MASKS
assert own > 0 > wide + 20
print("2^67 attempts and 2^128 calls, each solver at the work of these calls: the terms for one key sum to 2^%.1f on MLWE-65, where they reach 1 at 2^%.1f calls, and to 2^%.1f at the masks' width (2^%.1f for 2^20 keys)"
      % (own, PRICE - total - CALL, wide, wide + 20))
walk = 128 + 67 + STEP
print("the same with the list searched at each call of G: 2^%.1f gates a solver; the terms sum to 2^%.1f a key at the masks' width (1 from 2^%.1f keys), and the forger of the stock signer has 2^%.1f of the price"
      % (walk, total + walk - MASKS, MASKS - total - walk, walk - PRICE))
print("2^%.1f terms leave each solver 2^%.1f gates on MLWE-65 and 2^%.1f at the masks' width" % (terms, PRICE - terms, MASKS - terms))
for M in (25, 128, 1024):  # batchSize, runSize, perMove and perRound of lean/GyreHelped/Engine/Statement, with 11 coordinates and 814 passes
    cells = 23 * (2**64 * M * 24 * M * M * 2**27 + 2**32 * 2 * M * (8 * (2 * M)**2 * (M + 8) * 2**30 + 3140 * M))
    move = (71 * M + 3) * 23 * ((M + 1) * (3764 + 11 * M) + 11)
    move += 208 * 814 * 814 * (23 * 2816 + 1) + 1 + 23 * (1280 * 814 + 5632 + 128 * 4352 + (M + 1) * (3764 + 11 * M))
    whole, fixed = log2(cells + 2**93 * move + (368 + 14720) * 2**128), log2(cells + 2**72 * M * move)
    assert fixed < PRICE - terms < whole < 142 < MASKS - terms
    print("%4d a side: the count of bits is 2^%.1f at 2^128 calls and 2^93 moves, and 2^%.1f with no call at 2^72 M moves" % (M, whole, fixed))
