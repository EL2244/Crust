#!/usr/bin/env python3
"""Counts for the registry design that follow from its formats (Sections 5, 7, 9, 10, 12, 13 and 14)."""
import os, re
from math import ceil, floor, log, log2, perm

EPOCH, ERA, BRIDGED, LIFE = 4096, 126, 3, 512  # blocks, epochs, epochs, blocks
SECONDS = 75 * EPOCH  # per epoch
YEAR = 365.25 * 86400
SCALES = {"S": (100, 21, 14), "L": (50_000, 26, 23)}  # transactions per second, depth of a tile, log2 of the slots in a block
WALLET_PROOF, BLOCK_PROOF = 89_000, 67_316  # leaf_bench.out, block_bench.out
FRAME = 4 + 4 * 2  # the encoding of the crates here: expiry, and four counts


def part(ins=2, outs=2, digest=32, bridge=False):
    """A part without headers and memo: the table of Section 5."""
    effecting = 3 + 10 + digest * outs + 1
    return effecting + 1 + digest + 2 + ins * (digest + 16 + digest * bridge)


def log_bytes(ins=2, outs=2, digest=32):
    return 20 + 8 * ins + (2 * digest + 1) * (outs - 1)


def bucket(n, inner):
    """Mean keys under one prefix, and bytes with the two neighbors and two whole paths."""
    bits = max(0, floor(log2(n / 64)))
    keys = n / 2 ** (min(bits, 32) if inner else bits)
    depth = ceil(log(n / 2 + 1, 3))  # above this height the siblings are padding
    return keys, 32 * (keys + 2) + 2 * 64 * depth


def schedule(a, w, k):
    """The nodes of a segment with w labels and k lookups, and its length."""
    if w == 0 or k == 0:
        return [], 1
    left, m = schedule(a, w - 1, k)
    right, r = schedule(a + m, w, k - 1)
    return [(a, a + m)] + left + right, m + r


rest = 2 * 16 + log_bytes()
plain, bridged = part() + rest, part(bridge=True) + rest
mean = plain + (bridged - plain) * BRIDGED / ERA
print("A (2,2) part")
print(f"  without headers and memo {part()}, with bridges {part(bridge=True)}; at P2 {part(digest=48)}")
print(f"  headers and log {rest}; in all {plain}, with bridges {bridged}, mean over an era {mean:.1f}")
print(f"  at P2 a log's record {2 * 48 + 1}; in all {part(digest=48) + 2 * 16 + log_bytes(digest=48)}")
for n in (910, 75):
    index = ceil(log2(n) / 8)
    print(f"  in a block of {n}: part {mean:.1f}, transaction {FRAME}, map at most {0.5 + index}, proof {BLOCK_PROOF / n:.1f},"
          f" total {mean + FRAME + 0.5 + index + BLOCK_PROOF / n:.0f}")
print("Opening a channel: blob, and blob with token")
for name, ct in (("ML-KEM-512", 768), ("ML-KEM-768", 1088), ("ML-KEM-1024", 1568)):
    print(f"  {name}: {ct + 32 + 16}, {ct + 32 + 16 + 120}")
print(f"Covering stamp per block: {BLOCK_PROOF / 32:.0f}")
print(f"Wallet proofs at 100 per second: {100 * WALLET_PROOF / 1e6:.1f} MB per second, and {100 * 4.6e-3:.2f} cores at 4.6 ms each")
print(f"A year at scale S: stream {100 * YEAR * (51 + 48.25) / 1e9:.0f} GB, bodies {100 * YEAR * (mean + FRAME) / 1e12:.2f} TB")

print("A day of the stream at full load: " + " / ".join(f"{rate * 86400 * (51 + 48.25) / 1e9:.2f}" for rate, _, _ in SCALES.values())
      + f" GB; a year of block roots {32 * YEAR / 75 / 1e6:.1f} MB")

print("Buckets at full load, over the lengths of the nodes of an era: keys, bytes")
lengths = sorted({b - a for a, b in schedule(0, 4, 5)[0]})
for name, (rate, _, _) in SCALES.items():
    per_epoch = 2 * rate * SECONDS
    v = [(bucket(per_epoch * x, True), x) for x in lengths] + [(bucket(per_epoch * ERA, False), ERA)]
    for word, ((keys, size), x) in (("least", min(v, key=lambda b: b[0][1])), ("most", max(v, key=lambda b: b[0][1])), ("era", v[-1])):
        print(f"  {name} {word}: {x} epochs, {keys:.0f} keys, {size:.0f}")
    over = [x for (keys, _), x in v if keys > 128]
    print(f"  {name} lengths with more than 128 keys: {over}")
    nodes = [bucket(per_epoch * (b - a), True)[1] for a, b in schedule(0, 4, 5)[0]] + [v[-1][0][1]]
    fetches = 32 * YEAR / SECONDS
    print(f"  {name} online with 32 keys: {fetches:.0f} buckets a year, mean over the {len(nodes)} nodes {sum(nodes) / len(nodes):.0f},"
          f" {fetches * sum(nodes) / len(nodes) / 1e6:.1f} MB")
print(f"Epochs per year {YEAR / SECONDS:.1f}; an era {ERA * SECONDS / YEAR * 12:.1f} months; two eras {2 * ERA * SECONDS / YEAR:.2f} years;"
      f" ten intervals {160 * SECONDS / YEAR * 12:.1f} months; 2^25 parts at scale S {2**25 / 100 / 86400:.1f} days, 2^27 parts {2**27 / 100 / 86400:.1f}")

print("An input slot at P2, in BLAKE3 calls of 196 words, at 616 words per call")
print(f"  {616 / 196:.2f} per call: {232 * 616 / 196:.0f} / {273 * 616 / 196:.0f}")

print("Covering a full block range, with three geometries of wallet proofs and two of merges")
weight = 32 * 8**6 + 3 * 8 + 2 * sum(8**l for l in range(2, 7))  # a partly filled merge adds at most 8^level
six = weight // 8**6
print(f"  stamps at level 6: {six}, at level 7: {six // 8 + 2}; cuts: {3 * 4 + 2 * 6 * 3 + 3 * 3}")

print("Tile certificates")
for name, (_, depth, slots) in SCALES.items():
    keys = (ERA * EPOCH + LIFE) * 2**slots + 7 * ERA
    shards = ceil(keys / (8 * ((2 * 3**8 - 1) // 8)))
    print(f"  {name}: fewer than {keys} keys with padding, room for {2 * 3**depth}; log2(N / 2^192) < {log2(2 * 3**depth) - 192:.1f};"
          f" merges of nine over shards of height 8: {ceil(log(shards, 9))} levels")
print(f"  the bound reaches 1/2 at log2 q = {253 / 3:.1f} by rewinding, {(255 - log2(7)) / 2:.1f} with an oracle for h")
shard, low, high = map(int, re.findall(r"^(?:shard|merge to height \d:) (\d+) ms", open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "tile_bench.out")).read(), re.M))
print(f"  microseconds per key, from tile_bench.out: shards {shard * 1e3 / (2 * 3**8):.0f}, with merges {(shard + low / 9 + high / 72) * 1e3 / (2 * 3**8):.0f}")

build = float(re.search(r"([\d.]+) M keys/s", open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "tile_bench.out")).read())[1]) * 1e6
certify = (shard + low / 9 + high / 72) / 1e3 / (2 * 3**8)  # seconds per key
for name, (rate, _, _) in SCALES.items():
    keys = 2 * rate * SECONDS * ERA
    print(f"  {name} an era's tile at full load: {keys:.2e} keys; building {keys / build / 3600:.2f} hours, certifying {keys * certify / 86400:.1f} days"
          f" or {keys * certify / YEAR:.2f} years of one core; cores to finish in 896 blocks {keys * certify / (896 * 75):.1f}")

print("The padded signer: a cap on the tries of eleven searches for heads and one for the digest")
head = 1 / 4 * 12 / 16 * perm(8, 4) / 8**4 * (perm(16, 4) / 16**4) ** 10
mass = [1.0] + [0.0] * 80_000  # the distribution of the number of tries
for p in [head] * 11 + [2**-8]:
    out = [0.0]
    for x in mass[:-1]:
        out.append((1 - p) * out[-1] + p * x)
    mass = out
caps, tail = {}, 0.0
for t in range(len(mass) - 1, 0, -1):
    tail += mass[t]  # the probability of t tries or more
    caps.update({e: t for e in (20, 64) if tail <= 2.0**-e})
print(f"  refusal below 2^-20 at {caps[20]} tries, and below 2^-64 at {caps[64]}; calls in a pass 127953 and {127_953 + caps[64] - caps[20]}")
