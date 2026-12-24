"""Small figures of the main text, A.8, A.9, A.11, B.5 and C.11: what the bounds lose, and what they leave out."""

import random
import re
from math import log2
from pathlib import Path

HERE = Path(__file__).parent
BLOCK, YEAR, BLOCK_PROOF = 75, 365.25 * 86400, 59600  # as in traffic.py

print("a payment's share of the block proof")
for rate in (1, 100):
    print(f"  {rate} a second: {BLOCK_PROOF / (rate * BLOCK):.0f} B")

# Theorem D with S = 1.09 n_A n_1 snd, doubled by Theorem 5: 4S classically, and 2S + 4 sqrt(D S) with D = T.
# The advantage snd is modelled as T over the core-SVP cost, with no time for simulating oracles.
sizes = (HERE / "../../delivery/lwe-diversified-addresses/sizes.out").read_text()


def crossing(term):
    lo, hi = 0.0, 400.0
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if term(2.0**mid) < 1 else (lo, mid)
    return lo


print("the sender term of Theorem 5: log2 of the operations at which it reaches 1")
for name in ("L34", "L35"):
    block = int(re.search(rf"^{name} key \d+ sender (\d+)", sizes, re.M).group(1))
    classical, quantum = 2.0 ** (0.292 * block), 2.0 ** (0.265 * block)
    print(f"  {name}, block size {block}: cost 2^{log2(classical):.1f} classical, 2^{log2(quantum):.1f} quantum")
    for count in (40, 128):
        loss = 1.09 * 2.0**count
        c = crossing(lambda t: 4 * loss * t / classical)
        q = crossing(lambda t: 2 * loss * t / quantum + 4 * (t * loss * t / quantum) ** 0.5)
        print(f"    n_A n_1 = 2^{count}: {c:.1f} classical, {q:.1f} quantum")
print(f"the classical loss for senders in Theorem D, all counts 2^64: 2^{log2(2 * 1.09) + 128:.1f}")

# C.11: each of 13 levels adds 6 T^2 eps.
standard = (HERE / "certificates.out").read_text().split("== counts.out")[1]
johnson = [float(b) for b in re.findall(r"Johnson bound, .* at most ([\d.]+) bits", standard)]
print("quantum bits through the tower from one round error")
for bits in (min(johnson), max(johnson), 132):
    print(f"  {bits} bits: {(bits - log2(13 * 6)) / 2:.2f}")

# A.9: at a new branch, a rise that is not a jump to the new minimum is less than b / 64.
rng, tried, bad = random.Random(1), 0, 0
while tried < 100000:
    low, W = rng.randrange(8, 2 ** rng.randrange(4, 31)), 64 * rng.randrange(1, 2 ** rng.randrange(1, 24))
    old = rng.randrange(8, 2 ** rng.randrange(4, 37))
    top = W * max(a for a in range(36) if low << a < 2**36)
    price = lambda xi: (low << xi // W) * (W + xi % W) // W
    if old <= low or old > price(top):
        continue
    lo, hi = 0, top
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if price(mid) >= old else (mid + 1, hi)
    tried += 1
    bad += 64 * (price(lo) - old) >= old
print(f"changes of branch above the new minimum: {tried}, rises of b/64 or more: {bad}")

# A.11: j sets of four values that agree on n bits. The first stage stores 2^q values. Each later stage
# extends stored sets by Grover searches of sqrt(2^n / stored) queries each, and spends 2^q queries in all.
print("quantum queries to deepen the trie, log2: one set of four, and one set for each batch of a year")
for rate, kappa in ((100, 5), (50000, 8)):
    n, batches = 3 * (kappa + 17), log2(2 * rate * YEAR / 256)
    costs = []
    for j in (0, batches):
        q = (8 * j + 7 * n) / 15
        stored = q
        for _ in range(3):
            stored = q - (n - stored) / 2
        assert abs(stored - j) < 1e-9
        costs.append(q)
    print(f"  {rate} a second, {n} bits, 2^{batches:.1f} batches: {costs[0]:.1f}, {costs[1]:.1f}")

# B.5: Theorem 5 doubles P_d 2^-128, with P_d = 2 n^2 as in zero-knowledge/cell-privacy-theorem/bits.py.
print("the term for a repeated diversifier, log2")
for n in (40, 63):
    print(f"  2^{n} addresses: {1 + (1 + 2 * n) - 128}")
