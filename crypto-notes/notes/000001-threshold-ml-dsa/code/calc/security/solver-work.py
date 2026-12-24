#!/usr/bin/env python3
"""Where the work of the solvers in Lean's reductions makes a bound trivial, for majority Moulin and Graupel.

Run: python3 solver-work.py

A solver with 2^w steps of its own has advantage up to 2^(w - price) by the linear rule of security/margins.md, with a
step read as one unit of core-SVP. The counts of steps are inputs, from the Lean statements and their headers. All figures are log2.
"""
import importlib
import json
import os
import sys
from math import ceil, log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
model, margins = importlib.import_module("_model"), importlib.import_module("_margins")
PRICES = json.load(open(os.path.join(margins.HERE, "_data", "prices.json")))
KEY = model.key(model.STANDARD["ML-DSA-65"]["mlwe"])
CLASSICAL, QUANTUM = (min(PRICES[m][KEY].values()) for m in ("core-classical", "core-quantum"))
KEYS, POWER, FACTOR = 23, 511 / 512, log2(1.07)  # a key adds 1.07 Y^(511/512): the plain form in moulin-majority.md, section 4

term = lambda y, keys=0: keys + FACTOR + POWER * y  # the sum over 2^keys keys at advantage 2^y
trivial = lambda keys: -(keys + FACTOR) / POWER  # the advantage at which that sum reaches 1
up = lambda x: ceil(10 * x) / 10  # a bound is rounded up
print(f"prices of MLWE-65 in core-SVP: {CLASSICAL:.1f} classical, {QUANTUM:.1f} quantum")

print("1. counted programs of adaptive majority Moulin, two advantages, both at the price of MLWE")
for name, steps in (("six rounds", 134.3), ("three rounds", 133.9), ("helped", 134.0), ("six rounds, 90 moves", 147.7)):
    cells = [up(term(steps + 1 - price, keys)) for price in (CLASSICAL, QUANTUM) for keys in (0, KEYS)]
    print(f"   {name}, {steps} steps: classical {cells[0]:.1f}, 2^23 keys {cells[1]:.1f}; quantum {cells[2]:.1f}, 2^23 keys {cells[3]:.1f}")
print(f"   control, six rounds on bytes at 154.3 steps (the text has -2.5): classical, 2^23 keys {up(term(154.3 + 1 - CLASSICAL, KEYS)):.1f}")
edge = QUANTUM - 1 + trivial(KEYS)
print(f"   the quantum sum over 2^23 keys is trivial from {edge:.1f} steps; between 134.3 steps at 80 moves and 147.7 at 90 a line"
      f" meets this at {80 + 10 * (edge - 134.3) / (147.7 - 134.3):.1f} moves")
room = log2(2 ** edge - 2 ** 134.3) - log2(7)  # r_H W + t_B with r_H about 7: counted-reductions.md
print(f"   at a factor of 7 on a query and 2^13 or 2^18 steps for a permutation: trivial from {room - 13:.1f} or {room - 18:.1f} queries")
searched = margins.CHALLENGE_BITS[6] - 2 + trivial(KEYS)  # 4 D Q / 2^225.35
print(f"   search on the challenge, 4 D Q over the challenges: trivial from {searched / 2:.1f} queries in full depth at one call for each query,"
      f" and from {(searched - 4) / 2:.1f} at four calls in four times the layers")  # a query program of 2 calls makes 4 queries
print(f"   control, the same at depth 32 (moulin-majority.md has 168 and 164): {searched - 32:.1f} and {searched - 36:.1f}")
for left in (-16, -9):
    steps = (left - KEYS - FACTOR) / POWER - 1 + CLASSICAL
    print(f"   a classical sum of {left} takes {steps:.1f} steps, where the quantum sum is {term(steps + 1 - QUANTUM, KEYS):+.1f}")

print("2. sealed majority Moulin on bytes, adaptive: 177.1 steps at 59, cubic in the steps, and 47 for a call on streams")
for name, room in (("classical", CLASSICAL + trivial(KEYS)), ("quantum", QUANTUM + trivial(KEYS)), ("quantum, work done twice", QUANTUM - 1 + trivial(KEYS))):
    print(f"   {name}: trivial from {59 - (177.1 - room) / 3:.1f} steps or {room - 47:.1f} calls")

print("3. sealed layer on a real KEM: search on coins, 4 D Q n / 2^256 at n = 2^59 starts")
for depth in (32, 64):  # a 2q-wise independent function takes 2q products, and a call computes and uncomputes it
    print(f"   depth {depth}: {2 + depth + 128 + 59 - 256} at 128 queries; with 4 q^2 products in place of Q, trivial from {(256 - 59 - depth - 4) / 2:.1f} queries")

print("4. adaptive Graupel, quantum form: tests at 64 moves, cubic in the moves; 75.4 tests and 105.6 bytes for a call")
for tests in (189.2, 200):  # the least count and the largest
    print(f"   {tests} tests: past the price from {64 - (tests - QUANTUM) / 3:.1f} moves")
print(f"   past the price from {QUANTUM - 75.4:.1f} calls, {QUANTUM - 105.6:.1f} in bytes; classical {CLASSICAL - 75.4:.1f} and {CLASSICAL - 105.6:.1f}")
