"""What premises of proofs/counted-reductions.md (What is trusted) are worth on the factor r_H, and the smaller counts of that file.

Run: python3 counted_factors.py   (under a minute)
The units are the proved bounds in lean/Cost/Statement: lookUnits (Programmed), cellUnits (Nilas), commitUnits (RangeKeys,
Flurry), drawUnits (RangeSeeds) and movedUnits (RangeLists). The adversary's own calls are those of each claim
Factor. r_H = 1 + 2 U / own is taken at its worst over the queries that read a table. What each failure costs is our model:
  Layout. Each unit outside a permutation also pays the step that lays it, once for a query or in both passes. A step is 72 gates,
  as in premise (P1) of proofs/counted-premises.md, whose Lemma 5 bounds the second case by r_H + 18 (r_H - 1).
  Order. The adversary pays one permutation for any block of an answer, and the reduction builds the stream of this block up to it
  (two streams at a border). If the block is picked in superposition, the reduction lays out the whole answer.
  Heap (row 5). The key walks down the tree of the table, two turns for each bit, and each turn reads a pointer of A bits. A bit
  costs A units, as in the hashed copy. A is the logarithm of the cells of the heap, at most one for each of the 2^104 own steps.
  ANDs. In row 5 the tests and picks of the routine take the gates of unit_gates.out. In the other rows all units beside reads and calls
  do, which is an upper end. The read of a table keeps four gates a unit.
Parts 4 to 7 evaluate step bounds, codes and carries of the Lean files that each line names.
"""
import re
import sys
from math import ceil, comb, log2
from pathlib import Path

import numpy as np

BITS = (9, 10, 11, 12, 13)  # the widths b in lean/ShortLived/Statement/Rows.lean
grid = lambda *tops: np.meshgrid(*(np.arange(t + 1) for t in tops), indexing="ij", sparse=True)
one = lambda x: np.maximum(1, x)
blocks = lambda m: np.where(m == 0, 0, (25 * m + 1087) // 1088 + 1)
plain = lambda b, m: (b * m + 1087) // 1088


border = lambda m, n, top, width: (m == 0) | (n == 0) | (m == top) & (n <= -(-1088 // width))  # the depths that one block of an answer can ask for


# A kind of query gives the units outside permutations, the permutations below, the blocks that the adversary absorbs and squeezes, and border.
def look(a, tags=0, read=None):
    n, r = grid(2000, 2050)
    l, out = 8 * n, one((r + 1086) // 1088)
    read = read or (lambda key, r: (key + r + 2 * a + 12) * a)
    return [(read(np.minimum(l, 6656), r) + 3 * l + 3 * r + 256 + tags, (l + 3) // 1088 + out, l // 1088, out, True)]


def cell(a, k, squeezed, e):
    l, m = grid(2400, 1536)
    pad = one(plain(squeezed, m) + e)
    return [((1500 + (squeezed + 3) * m + 2 * a) * a + e * 2**15 * pad + 8 * l + 4 * (squeezed + 3) * m + 2**15,
             2 * ((l + 1040) // 1088) + 1 + pad, (l + 900) // 1088, (512 + k * m + 1087) // 1088, True)]


def commit(a, b, more=0, calls=0):
    m, n = grid(1536, 1536)
    w = 26 * m + (b + 3) * n
    return [((1230 + w + 2 * a) * a + 2**15 * blocks(m) + 4 * w + 2**15 + more, 1 + one(blocks(m) + plain(b, n)) + calls, 0, (512 + 24 * m + b * n + 1087) // 1088, border(m, n, 1536, b))]


def draw(a, more=0, calls=0):
    m, n = grid(1280, 1536)
    out = []
    for o in (0, 17):  # the opening comes after 663 permutations, and costs most if all its entries are read
        w, last = 662 * m + 530 * n + 26 * o, int(blocks(np.int64(o)))
        out.append(((1230 + w + 2 * a) * a + 2**15 * last + 4 * w + 125000 + more, one(plain(640, m) + plain(512, n) + last) + calls, 0,
                    663 if o else one((128 * (m + n) + 960) // 1088), m == 0 if o else border(m, n, 1280, 128)))
    return out


def offer(a, k):
    m, n = grid(1536, 1536)
    return [((1500 + 26 * (m + n) + 2 * a) * a + 2**15 * blocks(m) + 8 * 512 + 104 * (m + n) + 42000,
             1 + one(blocks(m) + plain(23, n)), 0, (512 + 24 * m + k * n + 1087) // 1088, border(m, n, 1536, k))]


ROWS = {
    "5": lambda a: look(a),
    "8": lambda a: look(a, 20) + cell(a, 24, 25, 1) + [x for b in BITS for x in cell(a, b, b, 0)],
    "RangeKeys": lambda a: look(a, 16) + [x for b in BITS for x in commit(a, b)],
    "RangeSeeds": lambda a: look(a, 32) + [x for b in BITS for x in commit(a, b, 16)] + draw(a),
    "RangeLists": lambda a: look(a, 48) + [x for b in BITS for x in commit(a, b, 27300 + 360 * a, 1)] + draw(a, 27300, 1),
    "Flurry": lambda a: look(a, 32) + [x for k in (11, 12, 13, 23) for x in offer(a, k)],
}
STEP = 72  # gates
LEAN = {"5": 54, "8": 147, "RangeKeys": 125, "RangeSeeds": 223, "RangeLists": 247, "Flurry": 156}  # tenths, in the claims Factor


def factor(kinds, g=148000, unit=4, order=True, block=False):
    return max(float(np.max((1 + 2 * (u * (unit / 4) + g * p) / (g * (absorbed + (out if order else 1)))) * (near if block else True))) for u, p, absorbed, out, near in kinds)


up = lambda x: f"{ceil(10 * x) / 10:,.1f}" if x < 100 else f"{ceil(x):,}"
counts = re.findall(r"^([A-E])\..*\| ([\d,]+) \| [\d.]+ \| [\d,]+$", (Path(__file__).parent / "keccak_gates.out").read_text(), re.M)
prices = {name: int(x.replace(",", "")) for name, x in counts}
table = {row: make(73) for row, make in ROWS.items()}
met = all(LEAN[row] - 1 < 10 * factor(k) <= LEAN[row] for row, k in table.items())
passed = all(10 * factor(make(100)) > LEAN[row] for row, make in ROWS.items())
deep = ceil(factor(table["RangeSeeds"], order=False))
held = met and passed and deep <= 4691 < deep + 2
print("ok  " if held else "FAIL", "control: the six factors of Lean return within a tenth at addresses of 73 bits and are passed at 100 bits, and RangeSeeds returns its 4,691")
print(f"1. Row of the page, or file of lean/Cost/Statement | r_H at g = 148,000 | at the g of circuits A and E in keccak_gates.out, {prices['A']:,} and {prices['E']:,} | at g = 2^16 | layout once; in both passes | any block at one permutation, at most; picked in superposition")
for row, k in table.items():
    print(f"   {row} | {up(factor(k))} | {up(factor(k, prices['A']))}; {up(factor(k, prices['E']))} | {up(factor(k, 2**16))} | {up(factor(k, unit=4 + STEP / 2))}; {up(factor(k, unit=4 + STEP))} | {up(factor(k, order=False, block=True))}; {up(factor(k, order=False))}")
print("2. Row 5 on the heap. A | r_H, and bits over the hashed copy | the same if a pointer or word cost A units in all")
base = factor(table["5"])
for A, why in ((104, "own steps"), (78, "the nodes of the table alone, 2^64 paths of 13,316 turns")):
    bit = factor(look(0, read=lambda key, r: (2 * (key + 2) * A + r + 3 * A) * A))
    word = factor(look(0, read=lambda key, r: (2 * (key + 2) + 3) * A + r))
    print(f"   {A} ({why}) | {up(bit)}, {log2(bit / base):.1f} | {up(word)}, {log2(word / base):.1f}")

ratios = {name: float(x) for name, x in re.findall(r"^([a-z 0]+) \|.*\| ([\d.]+); [\d.]+$", (Path(__file__).parent / "unit_gates.out").read_text(), re.M)}


def dearer(test, choose):
    """lookCode in lean/Cost/Proof/Programmed.lean picks between the cell and the call on r wires. Past 832 bytes it also tests the rest for 0, and picks once more."""
    n, r = grid(2000, 2050)
    more = (choose - 1) * r * np.where(8 * n > 6656, 2, 1) + (test - 1) * np.maximum(0, 8 * n - 6656)
    return factor([(u + more, *rest) for u, *rest in look(73)])


top = max(ratios.values())
print(f"3. Row 5 with its tests and picks at the gates of unit_gates.out: r_H {base:.2f} becomes {dearer(ratios['test of a number for 0'], ratios['pick between two branches']):.2f},"
      f" or {dearer(top, top):.2f} at the price of a product; if the read too took 1.5 or 3.3 times its units, {up(factor(look(73), unit=6))} or {up(factor(look(73), unit=13.2))}")
for row, make in ROWS.items():
    ends = [factor([(u + (x - 1) * bare, *rest) for (u, *rest), (bare, *_) in zip(table[row], make(0))]) for x in (ratios["pick between two branches"], top)]
    print(f"   {'row ' * row.isdigit()}{row}, all units beside reads and calls at the price of a pick; of a product: {up(ends[0])}; {up(ends[1])}")

G = 2**13
toll = lambda bits, answer=2050: G * (bits // 1088 + answer // 1088 + 1)
string = lambda n: 8 * n + 2  # the size of a code, by the instances of Data in lean/Cost/Statement/Machine.lean
listed = lambda n, each: n * (each + 1) + 1
pairs = lambda *parts: sum(parts) + len(parts) - 1
number = lambda bits: bits + 1
worst = lambda tags, steps: max(1 + steps(string(n) + tags) / (G * (8 * n // 1088 + 1)) for n in range(2000))
lot = lambda name: pairs(pairs(number(name), number(7), number(13)), listed(17, number(23)))
commitment = pairs(number(1), number(0), pairs(number(1), string(64), number(7)), string(48))
print("4. Classical queries at g = 2^13 steps, by the step bounds Quick and Quickly, over a call of one block")
for name, x in (("row 5, H (Programmed)", worst(4, lambda s: toll(s) + 5 * s + 2**15)),
                ("row 8, any query (Nilas)", worst(4, lambda s: 2 * toll(s + 2**10, 2**16) + 8 * s + 2**16)),
                ("RangeKeys, G", 1 + (lambda s: toll(s + 16) + 6 * s + 2**16 + 64 * G)(pairs(number(1), lot(64))) / G),
                ("RangeSeeds, G_draw", 1 + (lambda s: toll(s + 16) + 6 * s + 2**16 + 16 + 1482 * G)(pairs(number(1), lot(64))) / G),
                ("RangeLists, G_draw", 1 + (lambda s: toll(s + 16) + 8 * s + 2**18 + 1484 * G)(pairs(number(2), lot(512))) / G),
                ("Flurry, a commitment", 1 + (2 * (toll(commitment + 2**10) + 70 * G) + 8 * commitment + 2**16) / G)):
    print(f"   {name}: {x:,.1f}")


def rime(t, n, K):
    """steps at answers 4 in lean/Rime/Counted (Claim, Numbers): SHAKE256 on 135 bytes in the solver of SelfTargetMSIS."""
    long, k = 100 + 4448 * comb(n, t - 1) + 32 * n + 192 * (1023 * t).bit_length() * (K + 4), t - 1
    return 1 + (600032 + (104 + 16 * k) * long + 3020 * k + 517000 + 86 * 1086) / G + 5 + k + (2 + k) * ((8 * long + 1087) // 1088)


print(f"   Rime on stock pieces (K from lean/Rime/Model/Rows.lean), 2 of 2, 3 of 5, 4 of 5 and 5 of 5: {', '.join(up(rime(*x)) for x in ((2, 2, 12), (3, 5, 75), (4, 5, 213), (5, 5, 244)))}")
print(f"   majority Moulin, G in the lattice solvers (calls in lean/MoulinMajority/Counted/ForgeryNumbers.lean): {up(1 + (2952900006 + 17 * 736) / G + 246727)}")

g = 148000
wires = lambda numbers, bits: numbers * (bits + 7)  # Shape.whole of a list: each number of w bits takes w + 5 units, and its node 2
print("5. Long queries, at g = 148,000 units")
for n in (832, 65536):
    again = lambda l, r: up(1 + 2 * ((min(l, 6656) + r + 158) * 73 + g * ((l + 3) // 1088 + 1) + 3 * l + 3 * r + 256) / g)
    print(f"   row 5, {n:,} bytes on a kept prefix at one permutation, if the reduction hashes all again: {again(8 * n, 385)} if 48 bytes of the answer are read, {again(8 * n, 1089)} for a block")
end = lambda g, r: 1 + 2 * ((6656 + r + 158) * 73 + 15200 + g + 3 * r + 1081 + 3 + 1800) / g
print(f"   row 5, an end after six kept blocks (endUnits): {up(end(g, 1089))}, and {up(end(2**16, 1089))} at g = 2^16")
outside = lambda r: (6656 + r + 158) * 73 + 15200 + 3 * r + 1081 + 3 + 1800  # the units of this end outside its permutations
laid = lambda u, p: "; ".join(up(1 + 2 * (u * (1 + x / 4) + g * p) / g) for x in (0, STEP / 2, STEP))
print(f"   row 5 on kept states, with no layout; once; in both passes: an end {laid(outside(1089), 1)} | the worst case of FactorKept, a second block"
      f" squeezed later by the permutation of the next step (stepUnits) {laid(outside(2050) + 3 + 2752, 3)}")
request = pairs(string(64), string(64), string(32), listed(128, 2), listed(128, string(64)), pairs(listed(1536, number(23)), listed(1536, number(23))))
bind = pairs(number(1), number(1), number(3), number(5), request, string(48))
calls = (bind - 1) // 1088 + 1
print(f"   Flurry, bind on a request of 128 parties: {bind:,} bits, {calls} permutations; {1 + 2 * calls} times a call of one block,"
      f" {up(1 + 2 * calls + 2 * (wires(128, 513) + wires(3072, 23) + wires(128, 1) + wires(4, 513)) / g)} with its wires")
key = pairs(string(32), listed(6, listed(5, listed(256, number(23)))), listed(1536, number(23)))
code, real = pairs(number(1), number(1), number(8), number(8), number(64), listed(128, key)), 128 * 1952 // 136 + 1
calls = (code - 1) // 1088 + 1
print(f"   Nilas, a list of 128 keys: {code:,} bits, {calls:,} permutations against {real:,} on keys of 1,952 bytes, {calls / real:.1f} times as many;"
      f" {up(1 + 2 * (calls + 128 * wires(9216, 23) / g) / real)} times a real call")

carry = lambda m: 1088 * m + 1  # tableChain holds the blocks up to the sixth
print("6. A move of a kept state, in wires over the adversary's 1,600 | the reduction alone | with the adversary")
for name, held_wires in (("the state below and the carry after six blocks", 1600 + carry(6)), ("the same with all earlier carries", 1600 + sum(carry(m) for m in range(1, 7)))):
    print(f"   {name}: {held_wires:,} | {held_wires / 1600:.1f} | {1 + held_wires / 1600:.1f}")


def passes(L, a):
    """The mean of the simulated passes in asks (lean/Gyre/Online/Statement.lean), if a pass signs with chance a. A round draws i < L and stops at the first pass that signs."""
    stands = sum((1 - a)**i for i in range(L)) / L
    return sum((1 - (1 - a)**i) / a for i in range(L)) / L / stands


L, g, w = 814, 2**20, 2**20
each, rest = 2**28 + 10 * g, 2**7 * w + 2 * g * ((w + 2**14) // 1088 + 2)
most = max(passes(L, k / 1000) for k in range(1, 1001))
print(f"7. Row 9 (steps in Gyre), 2^64 attempts, L = {L}: passes in the mean {passes(L, 0.195):.0f} at a chance of 0.195 and at most {most:.0f} at any chance;"
      f" steps 2^{64 + log2(208 * L * L * each + rest):.1f} at worst and 2^{64 + log2(most * each + rest):.1f} in the mean")
rate = float(re.search(r'"accept": ([\d.]+)', (Path(__file__).parents[1] / "gyre/circuit.out").read_text())[1])
print(f"   for 2^64 signatures at the pass rate {rate} of gyre/circuit.out: 2^{64 - log2(rate):.1f} attempts, 2^{64 - log2(rate) + log2(208 * L * L * each + rest):.1f} steps at worst")
sys.exit(0 if held else 1)
