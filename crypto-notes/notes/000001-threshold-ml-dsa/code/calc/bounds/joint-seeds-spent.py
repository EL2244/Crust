"""What circuits would spend on a pair, against Theorem 4 (proofs/lower-bounds/joint-seeds.md, section 4, remarks 2 to 4).

Run: python3 joint-seeds-spent.py

A count on ideal calls, per coordinate: a pair makes one OLE for a square and two for a product, at log2 of the modulus each. Tags,
checks and spare values are left out. Gyre's parts are those of specs/gyre.md, A.3 and A.5, and Moulin's those of
specs/moulin-signing.md, 4.1, at the small set for the standard key. The variance form takes the posterior as Gaussian.
"""
import importlib
import math
import re
import sys
from pathlib import Path

import numpy as np

from _joint_seeds import N, Q, gyre_nonce, pair

CALC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CALC / "moulin"))
moulin = importlib.import_module("_moulin")
SECOND = 1536
down = lambda x, digits=1: math.floor(10 ** digits * x) / 10 ** digits
oles = lambda part: part[0] + 2 * part[1]

# Two parties, a carry on the top b of 20 bits: one bit OT at the first place, two at each other, 23 to move the carry modulo q.
b, g = 8, 2 ** 12
calls = 1 + 2 * (b - 1) + math.ceil(math.log2(Q))
lack = N * math.log2((2 ** 20 + g - 1) / 2 ** 20)  # each side sees 2^20 values alike on an arc of 2^20 + g - 1
bound = pair(lack, 2 ** 20 + g - 1) / N
print(f"binary carry on {b} places: {calls} bit OTs at deficit {lack:.2f}; Theorem 4 asks {down(bound)}; ratio {calls / bound:.1f}")

# Gyre: (squares, products) of each part.
bit, trit, product = np.array([1, 0]), np.array([1, 1]), np.array([0, 1])
slot = 23 * bit + 3 * product
first = slot + 6 * bit + 2 * trit
second = slot + bit + 2 * trit + 4 * bit + 24 * product
total = int((N * first + SECOND * second + 14 * slot + 3 * bit + 3 * trit).sum())
stored = int(re.search(r'"total": (\d+)', (CALC / "gyre" / "circuit.out").read_text())[1])
w, lack = gyre_nonce()
bound = pair(lack, w) / N
print(f"Gyre, all parts with spares: {total:,} products, gyre/circuit.py has {stored:,}; control, a trit of one product: {total - 2 * (N + SECOND) - 3:,}")
print(f"Gyre's nonce: {w:,} points, deficit {lack:.3f}")
print(f"  first block: {first[0]} squares and {first[1]} products, {oles(first)} OLEs, {oles(first) * math.log2(Q):.0f} bits;",
      f"Theorem 4 asks {down(bound)}; ratio {oles(first) * math.log2(Q) / bound:.0f}")

# Moulin: 14 signs, 7 bits and one more sign, each from a square, and two products.
block = (14 + 7 + 1) * bit + 2 * product
r = [moulin.VAR / (2 * scale * dither) ** 2 for scale, dither in zip(moulin.SETS["small"]["g"], moulin.dither_width("small"))]
each = [math.log2(1 + x) / 2 for x in r]
mean = (N * each[0] + SECOND * each[1]) / (N + SECOND)
loss = math.exp((N * math.log((r[0] + 2) / (r[0] + 1)) + SECOND * math.log((r[1] + 2) / (r[1] + 1))) / (N + SECOND))
joint = -math.log2(loss - 1) / 2
bits = math.log2(moulin.P)
print(f"Moulin: r = {r[0]:.1f} and {r[1]:.1f}; the variance form asks {down(each[0])} and {down(each[1])}, in the mean {down(mean, 2)}",
      f"({down(joint, 2)} from the entropy of both blocks together)")
print(f"  {block[0]} squares of {bits:.1f} bits, {block[0] * bits:.0f} bits; ratio {block[0] * bits / mean:.0f} ({block[0] * bits / joint:.0f});",
      f"with its {block[1]} products {oles(block)} OLEs, ratio {oles(block) * bits / mean:.0f} ({oles(block) * bits / joint:.0f})")
sys.exit(0 if total == stored else 1)
