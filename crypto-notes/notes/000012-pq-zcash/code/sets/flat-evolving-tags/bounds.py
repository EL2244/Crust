# Random-oracle values against quantum queries, the width of a tile's domain, and the cost of filling one bucket.
from math import log2

E, ARCHIVE_DEPTH = 4096, 13


def tc(q):  # the quantum bound on tag collisions, Section 6
    return 16 / 3 * (q + 2) ** 3 / 2**256 + 2**-510


q, ns = 2**64, 2**40
print("at 2^64 quantum queries, log2 of the bound")
print(f"  collisions: {log2((8 / 3 * q**3 + 4) / 2**256):.2f}")
print(f"  PRF, 2^40 keys: {log2(4 * q**2 / (2**256 // ns) + ns**2 / 2**257):.2f}")
print(f"  tag collisions: {log2(tc(q)):.2f}")
print(f"log2 queries at which the last reaches 1: {(256 - log2(16 / 3)) / 3:.2f}")

epoch_bits = (2 * 3**ARCHIVE_DEPTH - 1).bit_length()
print(f"bits of a name and an identifier at the ranges of Section 1: {1 + 31 + 32}")
print(f"bits of a name when the archive tree is full: {1 + epoch_bits}")
print(f"bits left for the identifier in a 58-bit tweak with 8 bits of labels: {58 - 8 - 1 - epoch_bits}")

SLOTS = 10000
for nb in (15000, 7500000):
    n = nb * E
    prefix = round(log2(n / 64))
    print(f"{nb} entries per block, prefix of {prefix} bits")
    print(f"  log2 hashes for {SLOTS} values in one bucket: {prefix + log2(SLOTS):.2f}")
    print(f"  MB added to an answer: {32 * SLOTS / 1e6:.2f}")
    print(f"  GB of members in a tile: {32 * n / 1e9:.2f}")
