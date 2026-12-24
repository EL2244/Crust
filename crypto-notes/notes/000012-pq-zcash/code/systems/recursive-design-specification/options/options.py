"""Counts behind Appendices H and I of the specification. Sizes and caps are those of Appendix A."""

import math
import os
import re

BLOCK_SECONDS, EPOCH = 75, 4096
PER_DAY, PER_YEAR = 86400 / BLOCK_SECONDS, 365.25 * 86400 / BLOCK_SECONDS
BODY, GROUP, UNITS = 2272, 2112, 500  # default body, a further group, units in an honest block
# a stamp's count, flag, anchor and length, the proof's hash and first byte
FRAMING = 13 + 32 + 1
# dimension and length of the first code
DRAWS = {"81 kB": (124 * 2**7, 48 * 2**13), "128 kB": (206 * 2**7, 63 * 2**14)}


def read(path, pattern):
    code = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
    return int(re.search(pattern, open(os.path.join(code, path)).read(), re.M).group(1))


def draws(name):
    """Bytes of salts, and of all that one attempt draws: salts, their key, the zone and the mask row."""
    dimension, length = DRAWS[name]
    return 64 * length, 64 * length + 8 * 62 + 8 * 52 * 256 + 24 * dimension


FORMAT, CODING = (
    "recursion/self-verifying-proof-format/levels.out",
    "short-proofs/self-verifying-proof-coding/search.out",
)
VARIANT = {
    "81 kB": (read(FORMAT, r"^Pool m .* acc 55 (\d+)"), read(FORMAT, r"^Seal m .* acc 55 (\d+)")),
    **{
        name: tuple(read(CODING, rf"^{radius} {b},.* accumulator (\d+)") for b in blocks)
        for name, radius, blocks in (
            ("104 kB", "Johnson", (13, 12)),
            ("128 kB", "cube root", (13, 12)),
            ("270 kB", "unique", (14, 13)),
        )
    },
}

print("Variants: stamps in 2^21 bytes (cap 32), room left under 170,000 bytes alone and 64,000 per payment in a pair")
for name, (pool, seal) in VARIANT.items():
    print(f"  {name}: {min(32, 2**21 // (seal + FRAMING))}, {170000 - pool}, {2 * 64000 - pool}")

print("A host that validates")
seal = VARIANT["81 kB"][1] + FRAMING
print(
    f"  block proofs: {PER_DAY:.0f} a day, {seal * PER_DAY / 1e6:.0f} MB a day, {seal * PER_YEAR / 1e9:.0f} GB a year"
)

print("Padding to k groups: bytes of a payment, payments per second at the relay's cap")
for k in (1, 2):
    print(f"  k = {k}: {BODY + (k - 1) * GROUP}, {UNITS / k / BLOCK_SECONDS:.1f}")

print("History")
epochs = PER_YEAR / EPOCH
print(
    f"  epochs a year: {epochs:.1f}; reads for two notes of 1 and 10 years: {2 * round(epochs)}, {2 * round(10 * epochs)}"
)

print("Approvals")
print(
    f"  default life: {56 - 17} to {56 - 10} blocks; dead after {(39 + 100) * BLOCK_SECONDS / 3600:.1f} to {(46 + 100) * BLOCK_SECONDS / 3600:.1f} hours"
)
print(f"  share of the work that mines 10 blocks while the others mine 45: {10 / 55:.2f}")

print("Random bytes of one attempt at a mergeable proof: salts, all")
for name in DRAWS:
    print(f"  {name}: {draws(name)[0]}, {draws(name)[1]}")

print("Lookup tags: probability that two of n addresses share one of 4,096 keys")
print(f"  n = 75: {1 - math.prod(1 - i / 4096 for i in range(75)):.2f}")
