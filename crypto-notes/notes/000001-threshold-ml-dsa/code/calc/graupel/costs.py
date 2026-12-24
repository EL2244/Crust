"""Bytes and rounds of a signature in Graupel and its variants, and a few counts beside them.

Run: python3 costs.py
The attempts a signature are typed. attempts_finer.py meets them within 0.2%, and gives 2.301 for 2.297 at 128 signers.
Control: the formulas give the bytes of an attempt and of a block in the stored rows of the crate.
With the gate, the digest of 64 bytes is sent once a batch, and with no gate in each session.
A later signature finds the next block ready, so the bytes of a block count as offline, and rounds are those after the message.
"""
import json
from math import comb, log2
from pathlib import Path

CELLS = ((2, 3), (3, 5), (7, 10), (17, 25), (67, 100), (128, 128))
STOCK = dict(zip((2, 3, 7, 17, 67, 128), (1.984, 1.984, 1.984, 1.987, 2.028, 2.297)))
LOPSIDED = {t: a * 0.504802 / 0.560546 for t, a in STOCK.items()}
places = lambda t: 64 if t <= 8 else 86 if t <= 32 else 128
lock = lambda t: -(-11 * places(t) * t // 8)
COIN, FIX = 64 + 48, 64 + 2688


def online(t, k, gate):
    """Bytes after the message for a set of k attempts in parallel."""
    return (32 * (t - 1) if gate else 64) + k * (48 + 6 + lock(t) + 4960)


def later(t, attempts, k, gate=1, extra=0):
    """Bytes online, bytes offline and sets a signature, when each block of seven is spent in sets of k."""
    sets, miss = [k] * (7 // k) + [7 % k] * (7 % k > 0), 1 - 1 / attempts
    signed = sum(1 - miss**s for s in sets)
    return sum(online(t, s, gate) + s * extra for s in sets) / signed, (COIN + 64 * gate + 7 * FIX) / signed, len(sets) / signed


def first(t, attempts, gate=1):
    """Signing bytes that a party sends from a fresh key to its first signature: a block, four of its attempts at once and then the other three, again until one signs."""
    miss = 1 - 1 / attempts
    return (COIN + 64 * gate + 7 * FIX + online(t, 4, gate) + miss**4 * online(t, 3, gate)) / (1 - miss**7)


for name, table, gate in (("stock key, with the gate", STOCK, 1), ("lopsided key, with the gate", LOPSIDED, 1), ("lopsided key, no gate", LOPSIDED, 0)):
    print(name)
    for t, n in CELLS:
        on, off, sets = later(t, table[t], 1, gate)
        print(f"  {t} of {n}: accept {1 / table[t]:.3f}; lock {lock(t)} B; online {on / 1e3:.1f} + offline {off / 1e3:.1f} = {(on + off) / 1e3:.1f} kB;"
              f" rounds {3 * sets:.2f}; first {first(t, table[t], gate) / 1e3:.1f} kB")
stored = [json.loads(line) for line in (Path(__file__).resolve().parents[3] / "benchmarks/rows/graupel.jsonl").open()]
row = lambda what, t: next(r["value"] for r in stored if r["what"] == what and r["setting"].get("t") == t and r["setting"].get("block") == 7)
for t in (2, 3, 7, 17, 67):
    attempt, block = row("bytes-online", t) * row("accept", t), 7 * row("bytes-offline", t) * row("accept", t)
    assert abs(attempt / online(t, 1, 1) - 1) < 1e-4 and abs(block / (COIN + 64 + 7 * FIX) - 1) < 1e-4
    assert abs(attempt / online(t, 1, 0) - 1) > 1e-3 or t == 3

print("attempts in parallel, stock key, 17 of 25")
for k in (1, 2, 3):
    on, off, sets = later(17, STOCK[17], k)
    print(f"  {k}: {(on + off) / 1e3:.1f} kB, {3 * sets:.2f} rounds, {off / (COIN + 64 + 7 * FIX):.3f} blocks a signature")

on, off, sets = later(17, LOPSIDED[17], 2, 0)
print(f"  2, lopsided key, no gate: {(on + off) / 1e3:.1f} kB, {3 * sets:.2f} rounds")

print("two rounds by a garbled table")
P, VALUES, KEY = 769, 24, 27
bits = lambda m, n: -(-n * (m - 1).bit_length() // 8)
garbled = 48 + sum(P * KEY + 22 * bits(P ** (4 - i), VALUES) + 35 * bits(P ** (3 - i), VALUES) for i in (0, 1)) + P * bits(P, VALUES) + P * KEY
print(f"  the table has {garbled} B; a false walk guesses {8 * KEY} bits")
for t in (3, 7, 17, 67, 128):
    guard = 2 ** (6 if t <= 8 else 7 if t <= 32 else 8)
    extra = garbled + bits(guard * P**4, VALUES * t) + 32 * bits(guard * P, VALUES * t) - lock(t)
    for name, table, gate in (("stock", STOCK, 1), ("lopsided, no gate", LOPSIDED, 0)):
        on, off, sets = later(t, table[t], 1, gate, extra)
        print(f"  T = {t}, {name}: {(on + off) / 1e3:.0f} kB, {2 * sets:.2f} rounds")

print("clean signer sets beside f cheaters")
for t, n, cheaters in ((17, 25, (1, 4, 6, 8)), (67, 100, (10, 20, 33))):
    print(f"  {t} of {n}:", ", ".join(f"f = {f}: 2^{log2(comb(n - f, t) / comb(n, t)):.1f}" for f in cheaters))
print(f"  17 of 25 has {comb(25, 17)} sets; with one clean set a search takes {(comb(25, 17) + 1) // 2} runs on average")

print("spare signers at 17 of 25")
for m in (17, 19, 25):
    v = -(-(m + 17) // 2)
    on, off, _ = later(v, STOCK[17], 1)
    print(f"  {m} prepare, {v} sign, {m - v} may drop out, {(on + off) / 1e3:.1f} kB")

print("other sources of a nonce")
top = 61440 * 791 // 8
print(f"  four fresh ciphertexts of {2 * top / 1e6:.1f} MB a block: {4 * 2 * top * STOCK[17] / 7 / 1e6:.1f} MB a signature")
print(f"  products in a look-up grow as the root of the degree: {(65537 / P) ** 0.5:.1f} times at a prime above 2^16")
with_special = 61440 * (791 + 150) // 8
print(f"  linearization at cells of 16 in 768 unknowns: 2^{log2(comb(768 + 16, 16)):.1f} samples")

print("modules of small degree in place of the ring of degree 61,440")
for d in (1024, 256):
    grow = (61440 // d + 1) / 2
    print(f"  degree {d}: table at least {(268738592 + (grow - 1) * 6 * with_special) / 1e6:.0f} MB; a full product {grow * log2(d) / log2(61440):.0f} times the work")

print(f"the 20 rows of the lock take {20 * 15360 * (168 + 60) // 8 / 1e6:.1f} MB")
for t in (17, 128):
    print(f"an empty lock secret passes the trial at T = {t} with chance 2^{log2(276 * 4) - 401**2 / (t * (4.250945**2 + 1 / 12)) * 1.442695:.1f}")
