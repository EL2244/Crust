"""Terms and counts in six proof pages: robust Serac, Serac on streams, joined variants, resets, the host's count and short shares.

Run: python3 serac_robust.py

Inputs are read from named outputs or stated with their page. Each line checks a figure as its page prints it.
All logarithms are to the base 2.
"""
import re
import sys
from fractions import Fraction as Fr
from math import ceil, comb, floor, log2, pi
from pathlib import Path

CODE = Path(__file__).resolve().parent.parent.parent
bad = False


def check(text, good):
    global bad
    bad |= not good
    print(("ok    " if good else "FAIL  ") + text)


def read(path, pattern):
    return [float(x) for x in re.search(pattern, (CODE / path).read_text(), re.M).groups()]


up = lambda x: ceil(10 * x - 1e-9) / 10  # rounded up to a tenth
lsum = lambda *xs: max(xs) + log2(sum(2.0 ** (x - max(xs)) for x in xs))

print("proofs/serac-robust.md, list masks from AES, 17 of 25, 2^128 calls")
keys = log2(17 * 8) + 62  # the count that the page states
check(f"keys under each seed {keys:.2f}; term for a seed {keys - 128:.2f}; over C(25, 8) seeds {keys - 128 + log2(comb(25, 8)):.2f}",
      (up(keys), up(keys - 128), up(keys - 128 + log2(comb(25, 8)))) == (69.1, -58.9, -38.8))

print("\nproofs/serac-streams.md, part (a) of Theorem 1, 17 of 25, 2^64 batches and 2^65 releases")
caps = (CODE / "serac/runs/stream-caps.txt").read_text()
rows = {name: [list(map(int, s.split())) for s in cells.split("; ")] for name, cells in re.findall(r"^17 25 8 9 \| (.*) \| (.*)$", caps, re.M)}
size = lambda name: sum(b + four / 2 ** 10 + eight / 2 ** 16 for b, four, eight, _ in rows[name])  # main blocks, and one for each refusal in the mean
blocks = log2(comb(25, 8)) + log2(2 ** 64 * max(size(n) for n in rows if n != "release") + 17 * 2 ** 65 * size("release"))
hidden, guess = log2(3 * 2 ** 64 + 2 ** 65), log2(sum(comb(25, j) for j in range(9)))
check(f"blocks of all streams {blocks:.2f}; one key in this time {blocks - 256:.2f}", (up(blocks), up(blocks - 256)) == (103.2, -152.8))
check(f"{hidden:.2f} hidden keys: the term {hidden + blocks - 256:.2f}, with the guess {hidden + blocks - 256 + guess:.2f}",
      (up(hidden + blocks - 256), up(hidden + blocks - 256 + guess)) == (-86.5, -65.7))
plain, = read("calc/variants/serac_streams.out", r"^17 of 25 \| static, 2\^64 .*; (\S+); \S+$")
check(f"at 2^128 calls {hidden + lsum(128, blocks) - 256:.2f}, the term for plain streams in Table 2, {plain}", up(hidden + lsum(128, blocks) - 256) == plain)

print("\nproofs/serac-variants-joined.md, section 5")
refused, = read("calc/variants/serac_programs.out", r"refused: modulo P (\S+),")
check(f"spares of hand pads: 1,536 values a call, 2^128 calls: {log2(1536) + 128 + refused:.1f}", log2(1536) + 128 + refused + 0.05 < -134)
core, top, batch = read("calc/variants/seed_dealt_costs.out", r"keys of 2: base .*? dealt (\S+), \S+, (\S+), \S+, (\d+),")
bits = (128 * (core + 0.05 + top + 0.005) + batch + 0.5) * 8000 / 11 * 25 / 13  # the count of seed_dealt_costs.py, on printed sizes raised by their rounding
square = [log2(2 * comb(13, g) * (g * bits / comb(11, g - 2) / 128) ** 2) - 129 for g in (2, 3, 5)]
check("square term on keys of 2, 3 and 5, a batch: " + ", ".join(f"{s:.2f}" for s in square) + "; 2^62 batches: " + ", ".join(f"{s + 62:.2f}" for s in square),
      [ceil(s) for s in square] == [-85, -88, -93] and [ceil(s + 62) for s in square] == [-23, -26, -31])
check(f"the factor is under 1 + 2 sigma, sigma 1.01 times the term: 2 sigma {1 + log2(1.01) + square[0] + 62:.2f}", 1 + log2(1.01) + max(square) + 62 < -22)

print("\nproofs/resets-short-keys.md, bytes of witnessed gifts in variant B")
gift = lambda asked: (146 + 32 + 33) * asked + 8  # each witness asked gives a tag
taker = lambda nw: 1 + 65 * nw
check(f"one gift among 25: {gift(20) + taker(24)} with 20 asked, {gift(24) + taker(24)} with 24",
      [round((gift(h) + taker(24)) / 1000, 1) for h in (20, 24)] == [5.8, 6.6])
refill = [g * gift(h) + taker(24) for h in (20, 21) for g in (17, 24)]
check("a refill under B2, 17 and 24 givers at h = 20, then 21: " + ", ".join(map(str, refill)), [round(r / 1000) for r in refill] == [73, 103, 77, 108])
check(f"67 of 100, 99 givers, h = 83: {99 * gift(83) + taker(99)}", round((99 * gift(83) + taker(99)) / 1e6, 1) == 1.7)

print("\nproofs/short-keys-count.md, at 2^128 queries, Q_v = Q_t = 2^64, D_q = 2^40, Q_c = 2^80")
classical = 20 + lsum(128 - 254, 2 * 64 - 257, 2 * 128 - 513)  # Lemma E
quantum = log2(25) + lsum(1 + 2 * lsum(1 + (40 + 128) / 2, 81 / 2) - 256, 2 * 64 - 257)  # Lemma E', at up to 2^81 classical calls
row_c = read("calc/short-keys/host_count.out", r"in one machine (\S+), under a key (\S+)")
row_q = read("calc/short-keys/host_count.out", r"one list of 25 +D=2\^40: (\S+) (\S+)")
check(f"EUF+: {classical:.2f} over 2^20 keys, {quantum:.2f} over 25, above both entries of each row",
      (round(classical, 1), round(quantum, 1)) == (-105.8, -80.4) and classical > max(row_c) and quantum > max(row_q))


def keyed(links, equal):
    """The last entry of Table 1 lies between x_C^2 and (root of the entry inside one machine + root of e_C + x_C)^2."""
    x = 1 + (40 + 128 + links - 256) / 2
    return round(2 * x, 1), round(2 * lsum((row_q[0] + 0.05) / 2, lsum(80 + links - 256, 64 - 255, equal) / 2, x), 1)


check(f"inputs that name their link, up to 2^64 identity keys: {keyed(0, 2 * 64 - 256)}", keyed(0, 2 * 64 - 256) == (-86.0, -86.0))
check(f"control: with 25 candidates it is the printed entry {row_q[1]}", keyed(log2(25), 2 * log2(25) - 256) == (row_q[1], row_q[1]))
cap, = read("calc/short-keys/rows.out", r"^17 \[.*\] \d+ \d+ \d+ (\d+)")
writes = int(cap) + 2
check(f"writes of a run at T = 17: {writes}; runs in 300,000 and 1,400,000 writes: {300000 // writes}, {1400000 // writes}",
      (writes, 300000 // writes, 1400000 // writes) == (2359, 127, 593))

print("\nproofs/lower-bounds/short-shares.md, section 5: T of N | Theorem 8 | packing, real | packing, complex | roots of unity, log2, from the page")
cells = [(2, 3, 0.4), (3, 5, 1.9), (7, 10, 6.6), (17, 25, 27.9), (67, 100, 141.3)]
table = [(t * (n - t + 1) / n, t * (n - t + 2) ** 3 / (2 * pi ** 2 * n), t * (n - t + 2) ** 2 / (8 * n)) for t, n, _ in cells]
for (t, n, shamir), (a, b, c) in zip(cells, table):
    print(f"  {t} of {n} | {a:.2f} | {b:.3f} | {c:.2f} | {shamir}")
down = lambda x, d: floor(x * 10 ** d + 1e-9) / 10 ** d
check("real weights pass Theorem 8 in the last four cells, with 1.94, 4.43, 34.4 and 1,455",
      [b > a for a, b, _ in table] == [False] + [True] * 4 and [down(r[1], d) for r, d in zip(table[1:], (2, 2, 1, 0))] == [1.94, 4.43, 34.4, 1455])
check("complex weights pass it in the last two, with 8.5 and 102",
      [c > a for a, _, c in table] == [False] * 3 + [True] * 2 and [down(table[3][2], 1), down(table[4][2], 0)] == [8.5, 102])
check("both lie under each Shamir row, by more than 20 bits in the last two cells",
      all(log2(max(r[1:])) < s for r, (_, _, s) in zip(table, cells)) and all(log2(max(r[1:])) + 20 < s for r, (_, _, s) in list(zip(table, cells))[3:]))

print("\nproofs/lower-bounds/short-shares.md, section 6: ML-DSA-65 (FIPS 204, Table 1), with low bits taken as uniform")
g1, g2, beta = 2 ** 19, (8380417 - 1) // 32, 196
tries = [float(1 / (Fr(2 * (g1 - m) - 1, 2 * g1) ** 1280 * Fr(2 * (g2 - m) - 1, 2 * g2) ** 1536)) for m in (beta, 2 * beta, 4 * beta)]
check("attempts at margins 196, 392 and 784: " + ", ".join(f"{x:.1f}" for x in tries), (round(tries[0], 1), round(tries[1]), round(tries[2], -1)) == (5.1, 26, 680))
check("mean square of a shift with uncorrelated coefficients grows by the squared length of the slack: 2 and 8",
      [sum(c * c for c in slack) for slack in ((1, -1), (2, -2))] == [2, 8])
sys.exit(1 if bad else 0)
