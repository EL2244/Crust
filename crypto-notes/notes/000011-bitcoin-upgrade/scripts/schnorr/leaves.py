#!/usr/bin/env python3
"""Two ways for a badly written key to meet a value that is reserved for upgrades (Chapter 7).

Keys are encoded as in weights.py: a type byte, then the parts. We number the types from 1 and draw the parts at
random. Scripts are decoded as in BIP 342.
"""

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from weights import P521, SECP256K1, STATEFUL

SUCCESS = {80, 98, *range(126, 130), *range(131, 135), 137, 138, 141, 142, *range(149, 154), *range(187, 255)}
CHECKSIG, TRIALS = 0xAC, 100_000
TYPES = {
    "P-521": [P521],
    "P-521 + secp256k1": [P521, SECP256K1],
    "SHRINCS": [STATEFUL],
    "SHRINCS + P-521": [STATEFUL, P521],
    "SHRINCS + P-521 + secp256k1": [STATEFUL, P521, SECP256K1],
}


def decode(script):
    """"passes" at the first OP_SUCCESS, "fails" if a push runs past the end, and otherwise "runs"."""
    i = 0
    while i < len(script):
        opcode, i = script[i], i + 1
        if opcode in SUCCESS:
            return "passes"
        if opcode <= 75:
            i += opcode
        elif opcode <= 78:  # OP_PUSHDATA1, 2 and 4
            width = 2 ** (opcode - 76)
            i += width + int.from_bytes(script[i : i + width], "little")
    return "runs" if i == len(script) else "fails"


assert decode(bytes([2, 80, 80, CHECKSIG])) == "runs" and decode(bytes([1, 80, 80])) == "passes"
assert decode(bytes([80, 76])) == "passes" and decode(bytes([76])) == decode(bytes([76, 2, 0])) == "fails"
assert decode(bytes([77, 1, 0, 80])) == decode(bytes([78, 1, 0, 0, 0, 80])) == decode(bytes([75] + 75 * [80])) == "runs"
assert len(SUCCESS) == 87
print(f"{len(SUCCESS)} of the 256 byte values are OP_SUCCESS.\n")

rng = random.Random(1)
print(f"A key pushed with its length byte alone, in {TRIALS:,} leaves <key> OP_CHECKSIG")
print(f"{'':30}Key bytes   Passes unrun   Fails to decode   Runs")
for number, (name, parts) in enumerate(TYPES.items(), 1):
    counts = dict.fromkeys(["passes", "fails", "runs"], 0)
    for _ in range(TRIALS):
        key = bytes([number])
        for part in parts:
            data = rng.randbytes(part[0])
            key += bytes([data[0] & 3]) + data[1:] if part is P521 else data
        counts[decode(bytes([len(key)]) + key + bytes([CHECKSIG]))] += 1
        assert decode(b"\x4c" * (len(key) > 75) + bytes([len(key)]) + key + bytes([CHECKSIG])) == "runs"
    assert (counts["runs"] == TRIALS) == (len(key) <= 75)
    passes, fails, runs = (100 * count / TRIALS for count in counts.values())
    assert len(key) <= 75 or (85 < passes < 95 and runs < 1)
    print(f"{name:30}{len(key):9}{passes:14.1f}%{fails:17.1f}%{runs:6.1f}%")

bare = {sum(part[0] for part in parts) for parts in TYPES.values()} | {SECP256K1[0]}
typed = {1 + sum(part[0] for part in parts) for parts in TYPES.values()}
assert not bare & typed and not typed & SUCCESS
print(f"\nLengths of keys without a type byte: {sorted(bare)}")
print(f"Lengths of keys with one, all different from those: {sorted(typed)}")
print(f"Lengths that are also OP_SUCCESS: {sorted((bare | typed) & SUCCESS)}")
