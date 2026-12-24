#!/usr/bin/env python3
"""The time, charge and budget for each key type's signature check (Chapter 6, Appendix E).

Time is counted in BIP 340 checks. A P-521 check takes R of them; pass another R as the argument.
The default is instagibbs's 3.6 times the time per byte (delvingbitcoin.org/t/3338/98), for 132 bytes against 64.
"""

import hashlib
import re
import sys
from math import ceil, comb, log2
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = str(HERE.parent), str(HERE.parent / "shrincs")
import shrincs
from weights import BLOCK, P521, SECP256K1, STATEFUL, STATELESS, hybrid, input_weight, leaf, push, varint, witness

R = float(sys.argv[1]) if len(sys.argv) > 1 else round(3.6 * 132 / 64, 1)
CHARGE = ALLOWANCE = 50  # Taproot's charge per check, and what it adds to the witness size to get a budget
TODAY = BLOCK // CHARGE  # checks in today's worst block

# From the SHRINCS specification: a BIP 340 check in SHA-256 compressions, and each signature's worst count,
# which we also count on our own verifier.
YARDSTICK = 127
COMPRESSIONS = {548: 255, 4619: 509, 5777: 2792}


def counted(depth, context=b""):
    """The size of a signature at this depth, or a stateless one, and the most compressions that our verifier
    makes on it. As in the specification, the block that holds the public seed is not counted."""
    key, count = bytes(range(48)), 0

    def sha256(data):
        nonlocal count
        count += ceil((len(data) + 9) / 64) - data.startswith(key[:16] + bytes(48))
        return hashlib.sha256(data).digest()

    shrincs.sha256 = sha256
    if depth is None:  # all-zero digits leave the most links to hash
        digits = shrincs.wots_tw_message_to_indexes
        shrincs.wots_tw_message_to_indexes = lambda message: digits(bytes(16))
        signature = bytes([255]) + bytes(shrincs.SPHX_SIGNATURE_SIZE)
        shrincs.shrincs_verify(bytes(32), signature, context, key)
        shrincs.wots_tw_message_to_indexes = digits
        return len(signature), count
    for counter in range(2**16):  # the verifier stops early unless the digits have the right sum
        start = bytes([255 - depth]) + bytes(16 + shrincs.leaf_index_size(depth))
        signature, count = start + counter.to_bytes(2) + bytes(shrincs.WOTS_C_CHAINS_SIZE + 16 * depth), 0
        shrincs.shrincs_verify(bytes(32), signature, context, key)
        if count > shrincs.WOTS_C_CONSTANT_SUM:
            return len(signature), count


SHAPES = [*range(1, 256), None]
assert dict(map(counted, (1, 255, None))) == COMPRESSIONS
# A fifth of the length covers every signature, even with the seed's block and the longest context.
LEAST = max(5 * CHARGE * (count + 1) / size for size, count in (counted(d, bytes(255)) for d in SHAPES))
assert LEAST <= YARDSTICK

TIME = {P521: R, SECP256K1: 1, **{mode: COMPRESSIONS[mode[1]] / YARDSTICK for mode in (STATEFUL, STATELESS)}}
PRICE = {P521: round(CHARGE * R), SECP256K1: CHARGE, **{mode: ceil(mode[1] / 5) for mode in (STATEFUL, STATELESS)}}
NAME = {P521: "P-521", SECP256K1: "secp256k1", STATEFUL: "stateful", STATELESS: "stateless"}
ECC = [(P521,), (P521, SECP256K1)]
PQC = [(mode, *rest) for mode in (STATEFUL, STATELESS) for rest in [(), *ECC]]


def total(table, parts):
    return sum(table[part] for part in parts)


def name(parts):
    return f"{' + '.join(NAME[part] for part in parts):31}"


print(f"R = {R}; today's worst block has {TODAY} checks\n")
print("Time for a check, and for a block of one-key inputs over that for a block of Taproot inputs; the charge")
for parts in ECC + PQC:
    time, weight = total(TIME, parts), input_weight(leaf(*hybrid(*parts)))
    print(f"{name(parts)}{time:6.1f}{time * input_weight(witness(64)) / weight:6.1f}{total(PRICE, parts):6}")

print("\nSHRINCS: bytes, compressions, time, compressions per byte, and the charge per byte that covers them")
for size, count in COMPRESSIONS.items():
    print(f"{size:8}{count:8}{count / YARDSTICK:8.1f}{count / size:8.3f}{CHARGE * count / YARDSTICK / size:8.3f}")
assert max(map(counted, SHAPES[:-1]), key=lambda pair: pair[1] / pair[0]) == (548, 255)
print(f"With any context, a fifth of the length suffices while a BIP 340 check takes at least {ceil(LEAST)} compressions")

print("\nA block of shared signatures' records, each with one sighash: weight, number, time over today's")
for mode in STATEFUL, STATELESS:
    size = 1 + mode[0] + 1 + 32 + 2 + mode[1]
    weight, time = varint(size) + size, (COMPRESSIONS[mode[1]] + 2) / YARDSTICK  # hashing the list takes two
    print(f"{NAME[mode]:31}{weight:8}{BLOCK // weight:8}{BLOCK // weight * time / TODAY:6.2f}")

POLICIES = (1, 1), (2, 3), (3, 3), (3, 5)
print("\nIf a SHRINCS byte weighs 1/4: a block of records, and the WU by which stateful + P-521 inputs fall short")
for mode in STATEFUL, STATELESS:
    size = 1 + mode[0] + 1 + 32 + 2 + mode[1]
    weight, time = varint(size) + size - 0.75 * mode[1], (COMPRESSIONS[mode[1]] + 2) / YARDSTICK
    print(f"{NAME[mode]:31}{weight:8.0f}{BLOCK // weight:8.0f}{BLOCK // weight * time / TODAY:6.2f}")
for k, n in POLICIES:
    have = input_weight(leaf(*hybrid(STATEFUL, P521), k=k, n=n)) - 0.75 * k * STATEFUL[1]
    print(f"{k}-of-{n}".ljust(31) + f"{max(0, k * total(PRICE, (STATEFUL, P521)) - have):8.0f}")

for title, budget in ("witness size + 50", lambda size: size + ALLOWANCE), ("input weight", input_weight):
    print(f"\nBudget = {title}. Each entry is: budget, bytes short, largest R that needs no padding")
    print(" " * 31 + "".join(f"{k}-of-{n}".rjust(20) for k, n in POLICIES) + "   further signer: R")
    for parts in ECC + PQC:
        sizes, charge = hybrid(*parts), total(PRICE, parts)

        def largest(per_check):
            return f"{(per_check - charge + PRICE[P521]) / CHARGE:.1f}" if P521 in parts else "any"

        cells = []
        for k, n in POLICIES:
            have = budget(leaf(*sizes, k=k, n=n))
            cells.append(f"{have:8}{max(0, k * charge - have):5}{largest(have / k):>7}")
        signer = leaf(*sizes, k=9, n=9) - leaf(*sizes, k=8, n=8)
        print(name(parts) + "".join(cells) + f"{signer:13}{largest(signer):>7}")

print(f"\nA P-521 key in a tree of one leaf weighs {input_weight(leaf(*P521, depth=0))}")

print("\nThe worst case for P-521 checks: number, and time over today's, in one input and in a block")
by_size = round(CHARGE * P521[1] / SECP256K1[1])
# 998 distinct signatures, each checked against one key by OP_TUCK OP_CHECKSIGVERIFY
distinct = 998 * BLOCK // input_weight(witness(*[P521[1]] * 998, push(1 + P521[0]) + 2 * 998, 33))
for rule, per_input, per_block in (
    (f"Charge {by_size} (by size)", BLOCK // by_size, BLOCK // by_size),
    ("  with the cache", 998, distinct),
    ("  with the cap", 1000, BLOCK // by_size),
    (f"Charge {PRICE[P521]} (by time)", BLOCK // PRICE[P521], BLOCK // PRICE[P521]),
    ("  with the cap", 1000, BLOCK // PRICE[P521]),
):
    print(f"{rule:31}" + "".join(f"{n:8}{n * R / TODAY:6.2f}" for n in (per_input, per_block)))

# Two keys that differ in the unused root accept one stateful signature if their 32 digits, of sum 240, agree.
sums = [1]
for _ in range(shrincs.WOTS_C_CHAIN_COUNT):
    sums = [sum(sums[max(0, s - 15) : s + 1]) for s in range(len(sums) + 15)]
ways = sums[shrincs.WOTS_C_CONSTANT_SUM]
assert sum(sums) == 2**128 and ways == sum((-1) ** j * comb(32, j) * comb(271 - 16 * j, 31) for j in range(16))
print(f"A birthday search for one stateful signature under two keys takes 2^{log2(2**257 / ways) / 2:.1f} tries")
# For a stateless one it is enough that they reach the top layer at one position, with one 128-bit message.
print(f"For one stateless signature it takes 2^{(128 + shrincs.SPHX_XMSS_HEIGHT + 1) / 2:.1f}")

print("\nIf large items cannot be copied: a block's time over today's with no budget, and the R that makes it 1")
for parts in PQC:
    size = hybrid(*parts)[1]
    allowed, time = (varint(size) + size) / CHARGE, total(TIME, parts)
    print(f"{name(parts)}{time / allowed:6.2f}" + (f"{allowed - time + R:7.1f}" if P521 in parts else ""))

print("\nRIPEMD-160 compressions in a script that hashes an item three times in every seven bytes")
for size in 520, hybrid(STATELESS, P521, SECP256K1)[1] + 1:  # the largest signature, with a sighash-type byte
    each = ceil((size + 9) / 64)
    print(f"{size:5}-byte items: {3 * BLOCK // 7} hashes of {each} each")

print("\nOur verifier's R, measured against libsecp256k1 (verify_time.out), and the time saved")
lines = (HERE / "verify_time.out").read_text().splitlines()
times = {line[:38].strip(): float(line[38:].split()[0]) for line in lines[-7:]}
ratio = {method: time / times["Taproot check"] for method, time in times.items()}
for method, r in ratio.items():
    if "challenge" in method:
        print(f"{method:38}{r:6.1f}{1 - r / ratio['521-bit challenge']:6.0%}")
saved = 1 - ratio["256-bit challenge"] / ratio["521-bit challenge, half-size scalars"]
print(f"Against half-size scalars, a 256-bit challenge saves {saved:.0%}")
print(f"A BIP 340 check takes the time of {1 / ratio['SHA-256 compression']:.0f} portable compressions")
print(f"{TODAY} such checks take {TODAY * times['Taproot check'] / 1e6:.1f} s")

print("\nThousands of cycles, from ../frontier/taproot.out")
taproot = (HERE.parent / "frontier/taproot.out").read_text()
clock, time = (float(re.search(pattern, taproot)[1]) for pattern in (r"median ([\d.]+) GHz", r"([\d.]+) microseconds"))
print(f"{'BIP 340 check':38}{clock * time:6.0f}")
