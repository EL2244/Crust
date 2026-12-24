"""Estimates for sixteen checks of a signature built from hash trees, in place of the preimage-proof signature."""
from math import ceil

from borrow import borrow

shapes = borrow("signing/flat-authority-proof/prototype/shapes.py")
R, POLICY, SHARED = 16, 9, 120          # checks; other calls in a check; shared calls


def blocks(check):
    """64 blocks of masks, one public block and the shared calls, rounded up to a multiple of R, then the checks."""
    return -(-(65 + SHARED) // R) * R + (check + POLICY) * R


def level_zero(text):
    v = [int(x) for x in text.split("/")[0].split(",")]
    return v[9] << v[8]


print("The 640-call hypertree signature:", f"{(640 + POLICY) * R + SHARED:,} calls")
for i, name in enumerate("fms"):
    size, text = shapes.best(blocks(640), shapes.lg(blocks(640)) + i, True)
    size16, text16 = shapes.best(blocks(330), shapes.lg(blocks(330)) + i, True)
    print(f"  set {name}: {size / 1e3:.0f} kB against {size16 / 1e3:.0f} kB for A16; "
          f"first code {level_zero(text) / level_zero(text16):.1f} times as long; shape {text}")


def sha256_blocks(size):
    return ceil((size + 9) / 64)


# SLH-DSA-SHA2-128s (FIPS 205), every chain at full length. The block of PK.seed is compressed once.
n, d, height, a, k, chains, steps = 16, 7, 9, 12, 14, 35, 15
one = lambda size: sha256_blocks(22 + size)     # a compressed address, then the input
hashes = k * (1 + a) + 1 + d * (chains * steps + 1 + height)
compressions = (1 + sha256_blocks(3 * n + 2 + 32) + sha256_blocks(2 * n + 32 + 4)
                + k * (one(n) + a * one(2 * n)) + one(k * n)
                + d * (chains * steps * one(n) + one(chains * n) + height * one(2 * n)))
print(f"SLH-DSA-128s: {hashes:,} tree and chain hashes, {compressions:,} compressions; sixteen checks at two calls each: "
      f"{(2 * compressions + POLICY) * R + SHARED:,} calls, against {2**15:,} blocks in the largest hiding shape of this family")
