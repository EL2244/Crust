#!/usr/bin/env python3
"""What the product tree costs, what a block holds, a load of 50,000 payments a second, and the comparison with Tachyon."""
import os
import re
import sys
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/../../../shared/tachyon-sizes")
import tachyon_sizes as tachyon

SLOTS = 1024
ROOM = [512] + [3 * SLOTS * 2**g // 4 for g in range(1, 7)]       # payments that format g holds
rows = [line.split(", ") for line in open(HERE + "/../table.out") if line[0].isdigit() and line.count(", ") == 6]
TOP = {int(r[0]): round(1e3 * float(r[1])) for r in rows}          # payments: bytes
PROOF = [TOP[room] for room in ROOM]                              # bytes, for a full format
PAYMENT, WITH_MEMO, BLOCK = 348, 2_268, 2**21


def proof(n):
    return TOP[n] if n in TOP else next(size for room, size in zip(ROOM, PROOF) if n <= room)


print("Words of 16 bytes in the product tree over 2^n positions: layer j sends two words in each of j rounds and two factors")
for n in (11, 17):
    words = sum(2 * j + 2 for j in range(n))
    print(f"  n = {n}: {words} words, {16 * words / 1e3:.1f} kB")

n = ROOM[-1]
blocks = -(-50_000 * 75 // n)
print(f"50,000 payments a second: {blocks} proofs, {blocks * TOP[n] / 1e6:.0f} MB a block")
wallet = open(HERE + "/../../../shared/wallet-proof/times.out").read()
PAIR = sum(int(b) for b in re.findall(r"^prove: bytes (\d+)", wallet, re.M))            # V and S
print(f"  payments: {50_000 * 75 * PAYMENT / 1e9:.1f} GB a block; wallet proofs: {50_000 * PAIR / 1e9:.1f} GB a second")

print("Payments in 2.1 MB, without and with a memo:", BLOCK // PAYMENT, BLOCK // WITH_MEMO)

print("Proofs and transaction identifiers, kB: Tachyon; tower")
overhead = lambda n: tachyon.block(n, 4) - n * tachyon.body(4)
for n in (910, 7_500):
    print(f"  {n:5} payments: {overhead(n) / 1e3:.0f}; {proof(n) / 1e3:.0f}")
n = ROOM[-1]
while n > 0 and proof(n) < overhead(n):
    n -= 1
print("  the tower's is the shorter from", n + 1, "payments")
print("Whole blocks without memos: ours is the shorter from",
      *(tachyon.draws_level(PROOF[0], PAYMENT, a) for a in (3, 4)), "payments (two and three new notes)")

# A list takes the block proof of the smallest format with room, as timed when full, and its batches by the rule of table.py.
timed = {int(n.replace(",", "")): float(s) for n, s in re.findall(
    r"prover, ([\d,]+) .*\nmedian ([\d.]+) s", open(HERE + "/../../../shared/wallet-proof/batch/times.out").read())}
batch = lambda n: timed[min(size for size in (1, 128, 512, SLOTS) if n <= size)]
SECONDS = {int(r[0]): float(r[2]) for r in rows}
each = {n: 1e3 * (n // SLOTS * batch(SLOTS) + (batch(n % SLOTS) if n % SLOTS else 0)
                  + next(SECONDS[room] for room in ROOM if n <= room)) / n for n in range(1_000, ROOM[-1] + 1)}
low, high = min(each, key=each.get), max(each, key=each.get)
print(f"Lists of 1,000 payments or more, ms a payment: {each[low]:.1f} at {low} to {each[high]:.1f} at {high}")
peaks = [int(k) * 1024 / 1e6 for k in re.findall(r"peak (\d+) kB", wallet)]           # the timer counts units of 1,024 bytes
print(f"Peak memory of a wallet proof, MB: {min(peaks):.0f} to {max(peaks):.0f}")
