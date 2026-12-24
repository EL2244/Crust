"""Numbers for proofs/lower-bounds/robust.md, section 5: one slot beside silent parties, for four lanes in GF(256).

Run:  python3 packing-lanes.py              checks each claim
      python3 packing-lanes.py --controls   puts one lane in the place of four; each check must then fail

A wire that vanishes on f + 1 of the 2f + 1 live points has degree f + 1 and one free factor. Its values at two slots a, b
have the ratio prod (b - x)/(a - x), and both can lie in the lanes V exactly if this ratio is a quotient of two elements of V.
"""
import sys
from itertools import combinations
from math import comb

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def mul(a, b):
    """The product in the field of AES."""
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = (a << 1) ^ (0x11B if a & 0x80 else 0)
        b >>= 1
    return r


POWER = [1]
for _ in range(254):
    POWER.append(mul(POWER[-1], 3))
LOG = {v: i for i, v in enumerate(POWER)}


def div(a, b):
    return POWER[(LOG[a] - LOG[b]) % 255] if a else 0


def span(basis):
    out = {0}
    for b in basis:
        out |= {x ^ b for x in out}
    return out


def reduce(rows):
    """A basis of the span of integers read as vectors over GF(2), by leading bit."""
    base = {}
    for v in rows:
        while v and v.bit_length() in base:
            v ^= base[v.bit_length()]
        if v:
            base[v.bit_length()] = v
    return base


def out_map(image):
    """The linear map on the span of the products of lanes that reads them lane by lane."""
    lanes = len(image)
    base = reduce(mul(x, y) << lanes | (1 << i if i == j else 0) for i, x in enumerate(image) for j, y in enumerate(image))
    assert all(top > lanes for top in base)

    def out(v):
        v <<= lanes
        while v >> lanes:
            v ^= base[v.bit_length()]
        return v

    return out


def lanes_of(basis):
    """The images of the lanes, divided by their sum so that all lanes at 1 give 1."""
    unit = 0
    for b in basis:
        unit ^= b
    return [div(b, unit) for b in basis]


FOUR, ONE = lanes_of([1, 2, 19, 228]), [1]
IMAGE = ONE if CONTROLS else FOUR
V = span(IMAGE)
GOOD = {(LOG[x] - LOG[y]) % 255 for x in V if x for y in V if y}
BAD = set(range(255)) - GOOD

print("1. Lanes and ratios")
out = out_map(IMAGE)
check("1 holds four lanes, and out reads each nonzero value of the lanes as nonzero",
      1 in V and len({out(x) for x in V}) == 16)
print(f"   {len(GOOD)} of 255 ratios are quotients of two values of the lanes")
check("163 ratios serve and 92 do not", (len(GOOD), len(BAD)) == (163, 92))
check("from three slots on, the dimensions leave a wire: 8(k - 1) + lanes k > 8k",
      all(8 * (k - 1) + len(IMAGE) * k > 8 * k for k in range(3, 8)))

print("2. Two slots, any points, f >= 8")


def clique(cap):
    """The largest set of exponents, up to cap, of which any two sum to a ratio that does not serve."""
    near = [sum(1 << b for b in range(255) if b != a and (a + b) % 255 in BAD) for a in range(255)]
    best = 0

    def grow(size, left):
        nonlocal best
        best = max(best, size)
        while left and best < cap and size + bin(left).count("1") > best:
            v = left.bit_length() - 1
            left &= ~(1 << v)
            grow(size + 1, left & near[v])

    grow(0, (1 << 255) - 1)
    return best


# Fix f - 1 live points. Their product is a square, so it shifts the exponents of the other f + 2, which stay distinct.
largest = clique(12)
print(f"   at most {largest} exponents have all their sums of two outside the ratios that serve")
check("among f + 2 >= 10 points two complete a pair of wires", largest == 9)

print("3. Two slots at 0 and 1, all sets of 2f + 1 among 3f + 1 holders that stand from 2 to 16 on, f <= 7")
STEP = {x: (LOG[x ^ 1] - LOG[x]) % 255 for x in range(2, 256)}


def has_pair(live, f):
    return any(sum(STEP[x] for x in part) % 255 in GOOD for part in combinations(live, f + 1))


missed = 0
for f in range(1, 3 if CONTROLS else 8):
    none = sum(not has_pair(live, f) for first in range(2, 17)
               for live in combinations(range(first, first + 3 * f + 1), 2 * f + 1))
    missed += none
    print(f"   f = {f}: {15 * comb(3 * f + 1, f)} sets, {none} with no such pair")
check("each set has f + 1 points that give a pair of wires", missed == 0)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
