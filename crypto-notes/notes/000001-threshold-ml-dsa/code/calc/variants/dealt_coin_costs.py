"""Bytes and rounds of the engine for coins on dealt bits (proofs/pingo-wider-check.md, section 3.2), on the counts of proofs/seed-engine-dealt.md, section 6.

Run: python3 dealt_coin_costs.py   (seconds)

Controls: the same counts give the printed price of a gate on pair keys, and the count of _wider_check.py gives the printed price of a coin. Each fails on groups one larger.
"""
import sys
from math import comb

from _dealt_costs import bit, counts, engine
from _wider_check import Design

failed = []


def check(name, ok):
    print("ok  " if ok else "FAIL", name)
    failed.extend([] if ok else [name])


def last_run(T, a): return comb(T - (T - 1) // 2 - 2, a) * 5 / 8


for g, wanted in ((1, True), (2, False)):
    gate, old = [1 + x for x in bit(25, g, 3, 2)[2:]], Design(25, 12, 25, a=g + 3).parts(15, 8, 13)[0]
    check(f"a gate on keys of {g + 1}: {gate[0]:.2f} bits sent, {gate[1]:.2f} received; printed for pair keys 2.46, 2.15", ([round(x, 2) for x in gate] == [2.46, 2.15]) == wanted)
    check(f"the count of _wider_check.py for a coin at a = {g + 3}: {old[0]:.0f}; {old[1]:.0f} bytes; printed at a = 4: 151; 461", ([round(x) for x in old] == [151, 461]) == wanted)
check("402 masked places at 25 active signers and a chain of 15", counts(25, 15)[1] == 402)
print("\nT, active, chain, a | bytes sent; received: an attempt | twins of a block | kB once for a pool of 1,000 | rounds of the engine; of the pool | kB for 1,000 attempts in blocks of 8 | most bytes of a last run | an attempt on lanes")
for T, active, chain, a in [(25, 25, 15, a) for a in (1, 2, 4, 6)] + [(25, 25, 16, 4), (17, 17, 15, 4), (21, 21, 15, 4), (25, 20, 16, 4), (5, 5, 13, 1), (9, 9, 13, 2)]:
    x, twins, pool, rounds = engine(T, active, chain, a, 1000)
    both = [(1000 * u + 125 * v + w) / 1000 for u, v, w in zip(x, twins, pool)]
    lane = engine(T, active, chain, a, 1000, 3)[0]
    print(f"{T}, {active}, {chain}, {a} | {x[0]:.0f}; {x[1]:.0f} | {twins[0]:.0f}; {twins[1]:.0f} | {pool[0] / 1000:.1f}; {pool[1] / 1000:.1f} | {rounds}; {rounds + 4} | {both[0]:.0f}; {both[1]:.0f}"
          f" | {last_run(T, a):.0f} | {lane[0]:.0f}; {lane[1]:.0f}")
print("rounds of a pool at 25 signers for 45, 1,000 and 65,536 attempts:", [engine(25, 25, 15, 4, n)[3] + 4 for n in (45, 1000, 65536)])
print("kB once for a pool of 45 attempts at a = 4:", [round(x / 1000, 1) for x in engine(25, 25, 15, 4, 45)[2]])
sys.exit(bool(failed))
