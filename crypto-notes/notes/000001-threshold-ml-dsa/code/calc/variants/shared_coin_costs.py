"""Counts and costs of the engine in proofs/pingo-coin.md.

Run: python3 shared_coin_costs.py              (a few seconds)
     python3 shared_coin_costs.py --controls   adds one carry to each column; the check against the toy's circuit must then fail
"""
import sys
from math import comb

from _shared_coin import TABLES, Key, clear, sizes

EXTRA, ROWS = "--controls" in sys.argv, ((5, 2, 3, 12), (7, 3, 4, 14), (9, 4, 7, 13), (13, 6, 13, 14), (17, 8, 17, 15))


def adder(active):
    total, carries = 0, 0
    for _ in range(12):
        carries = (active + carries) // 2 + EXTRA
        total += carries
    return total


bits = lambda active, n: 2 * (11 + 46 + 4) + (n - 1) + adder(active) + 13
products = lambda active, n: 206 + (n - 1) + adder(active) + 12
values = lambda count: sum(2 * b - 2 for b in sizes(count + 1))
same = []
for t, f, a, n in ROWS:
    log_ = clear(Key(t, 1, b""), 0, 1, (tuple(range(1, a + 1)),), n, 22)[1]
    same.append((len(log_["weight"]), len(log_["left"])) == (bits(a, n), products(a, n)))
print("1. the formulas meet the toy's circuit:", same)
if EXTRA:
    sys.exit(any(same))
assert all(same)
print("2. tables: thresholds in units of 2^-43, in hexadecimal, and aliases")
for thr, to, *_ in TABLES:
    print("  ", " ".join(f"{x:011x}" for x in thr), "|", *to)
print("3. levels for 10, 1,000 and 65,536 coins at 252 and 409 products each: blocks, values sent")
for k in (10, 1000, 2**16):
    print("  ", k, *[(sizes(k * p + 1), values(k * p)) for p in (252, 409)])
print("4. the engine alone: T, f, active, chain | bits | kB sent, received, rounds | with three Echoes and four listed points | "
      "MB of streams of set seeds per attempt")
for pool, rows in ((1000, ROWS), (13, ROWS[:1]), (42, ROWS[-1:])):
    print(f"   a pool of {pool}")
    for t, f, a, n in rows:
        both, rounds = pool * bits(a, n) / 8 + 32 * values(pool * products(a, n)), 25 + len(sizes(pool * products(a, n) + 1))
        forms = ((both + 32 * t, both + 64, rounds + 2), (both + 96 * (t - 1) + 128, both + 96 * (t - 1) + 128 * t, rounds + 4))
        fixed = 32 * (values(pool * products(a, n)) + 1 + t)
        streams = ((94 + n + bits(a, n) + 8 * fixed / pool) * comb(t - 1, f) + 13 * (a - 1) * comb(t - 2, f)) / 8e6
        print(f"   {t}, {f}, {a}, {n} | {bits(a, n)} | " + " | ".join(f"{x / 1000:.1f}, {y / 1000:.1f}, {z}" for x, y, z in forms) + f" | {streams:.2g}")
print("5. blocks of the first-zero rule: count, bits per table, round of the last sum")
for m in range(1, 7):
    room = lambda D: D - m + 2 + sum(D - m + B for B in range(2, m)) + D - 1
    print("  ", m, 43 if m == 1 else 41 + m, 43 if m == 1 else next(D for D in range(3, 50) if room(D) >= 43))
