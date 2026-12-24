#!/usr/bin/env python3
"""Writes verify.csv and verify_long.csv, test vectors for verifiers of SHRINCS version 0.2.0 (Chapter 14).

The verifier that ../shrincs/reference.py loads confirms every row: the specification's if SHRINCS_BIP
names a checkout of it, and ours otherwise.
The columns are those of the specification's signatures_valid.csv that a verifier uses, then a result
and a comment.

Corrupting a valid signature changes the recomputed root, which hides a missing check. So most
invalid rows are built to pass if the one rule that they break is ignored.
"""

import csv
import hashlib
import sys

sys.dont_write_bytecode = True
from build import ZERO, S, build, flip, pattern, same, stateful, stateless

rows = []


def add(valid, comment, pubkey, message, ctx, signature):
    """Adds one vector, and confirms its result with the verifier."""
    assert S.shrincs_verify(message, signature, ctx, pubkey) == valid, comment
    rows.append([pubkey.hex(), message.hex(), ctx.hex(), signature.hex(), str(valid).upper(), comment])


def row(valid, mode, comment, **options):
    add(valid, f"{mode.__name__}: {comment}", *build(mode, comment, **options))


def write(name):
    with open(name, "w", newline="") as f:
        csv.writer(f, lineterminator="\n").writerows(
            [["pubkey", "message", "ctx", "signature", "result", "comment"]] + rows
        )
    valid = sum(r[4] == "TRUE" for r in rows)
    print(f"{len(rows)} vectors: {valid} valid, {len(rows) - valid} invalid")
    print(f"SHA-256 of {name}:", hashlib.sha256(open(name, "rb").read()).hexdigest())
    rows.clear()


zero = lambda _: ZERO

# Valid
for depth in [1, 2, 7, 8, 9, 16, 17, 24, 25, 31, 32, 33, 40, 41, 48, 49, 56, 57, 63, 64, 65, 127, 128, 255]:
    row(True, stateful, f"depth {depth} and greatest index", depth=depth, index=2 ** min(depth, 64) - 1)
for depth, index in [(1, 0), (9, 0), (64, 0), (33, 2**32), (64, 0x0123456789ABCDEF), (66, 2**63)]:
    row(True, stateful, f"depth {depth} and index {index:#x}", depth=depth, index=index)
for c in [0, 0xFF, 0x100, 0x7FFF, 0x8000, 0xFFFF]:
    row(True, stateful, f"counter {c:#x}", counter=c)
for digit in [0, 15]:
    row(True, stateful, f"first and last digits {digit}", digits_if=lambda d: d[0] == d[31] == digit)
for n in [0, 44, 45, 52, 53, 54, 256, 1024]:  # 75 bytes precede the message in the inner hash
    row(True, stateful, f"message of {n} bytes", message=pattern(n))
for n in [1, 127, 128, 255]:
    row(True, stateful, f"context of {n} bytes", ctx=pattern(n))
row(True, stateful, "zero randomizer", R=ZERO)
row(True, stateful, "sibling equal to the leaf", sibling=same)
row(True, stateful, "equal roots", other=same)
for mode in [stateful, stateless]:
    row(True, mode, "unused root is zero", other=zero)
    row(True, mode, "zero seed and siblings", seed=ZERO, sibling=zero)
for k, n in [(0, 53), (511, 54)]:  # 66 bytes precede the message in the inner hash
    row(
        True,
        stateless,
        f"top and bottom leaves {k} and message of {n} bytes",
        message=pattern(n),
        top=k,
        position_if=lambda _, key: key == k,
    )
for k, n in [(0, 0), (8191, 62)]:
    row(
        True,
        stateless,
        f"FORS index {k} and message of {n} bytes",
        message=pattern(n),
        position_if=lambda fors, _: k in fors,
    )
row(True, stateless, "checksums 160 255 256 257 320", checksums=[160, 255, 256, 257, 320])
row(True, stateless, "context of 255 bytes and message of 256", ctx=pattern(255), message=pattern(256))

# Invalid
for total in [176, 224, 239, 241, 256, 304]:
    row(False, stateful, f"digit sum {total}", total=total)
for depth, index in [(1, 2), (1, 255)] + [(d, 2**d) for d in [7, 9, 31, 33, 63]]:
    row(False, stateful, f"depth {depth} and signed with index {index:#x}", depth=depth, index=index)
for depth in [1, 9, 63]:
    row(
        False,
        stateful,
        f"depth {depth} and unused index bit set after signing",
        depth=depth,
        sig=lambda s: s[:17] + bytes([s[17] | 0x80]) + s[18:],
    )
for depth, width in [(8, 2), (9, 1), (65, 9)]:
    row(False, stateful, f"depth {depth} and index of {width} bytes", depth=depth, width=width)
for depth, nodes in [(2, 1), (1, 2)]:
    row(False, stateful, f"depth {depth} and root reached after {nodes} nodes", depth=depth, nodes=nodes)
row(False, stateful, "depth 0", depth=0, index=0)
row(False, stateful, "empty signature", sig=lambda s: b"")
row(False, stateful, "indicator alone", sig=lambda s: s[:1])
row(False, stateful, "unused node appended", sig=lambda s: s + ZERO)
row(False, stateful, "last byte (zero) removed", depth=2, sibling=zero, sig=lambda s: s[:-1])
row(False, stateful, "counter's high byte changed", sig=lambda s: flip(s, 18))
row(
    False,
    stateful,
    "context of 256 bytes signed as its first 255",
    ctx=pattern(256),
    prefix=b"\0\xff" + pattern(255),
)
row(False, stateful, "context of 256 bytes signed as empty", ctx=pattern(256), prefix=b"\0\0")
row(False, stateful, "key's last byte (zero) removed", root_if=lambda r: r[15] == 0, key=lambda k: k[:47])
row(False, stateful, "empty key", key=lambda k: b"")
row(False, stateless, "last byte (zero) removed", sibling=zero, sig=lambda s: s[:-1])
row(False, stateless, "indicator 254", sig=lambda s: b"\xfe" + s[1:])
row(False, stateless, "indicator removed", sig=lambda s: s[1:])
row(False, stateless, "key's zero stateful root removed", other=zero, key=lambda k: k[:32])
for mode in [stateful, stateless]:
    for i in range(16) if mode is stateful else [0, 15]:
        row(False, mode, f"signed under a root that is wrong in byte {i}", claim=lambda r: flip(r, i))
    row(
        False,
        mode,
        "signed under a root with two errors that cancel under XOR",
        claim=lambda r: flip(r, 3, 11),
    )
    row(
        False,
        mode,
        "signed under a zero root that matches in its first byte",
        root_if=lambda r: r[0] == 0,
        claim=zero,
    )
    row(False, mode, "leads to the other mode's root", swap=True)
    row(False, mode, "byte appended", sig=lambda s: s + b"\0")
    row(False, mode, "byte appended to the key", key=lambda k: k + b"\0")
    row(False, mode, "context of 256 bytes signed with length 0", ctx=pattern(256))
    row(False, mode, "another message", signed=flip(pattern(32), 31))

# These two are aimed at automatic changes in faults.py that pass all the rows above.
row(False, stateless, "signed under a 32-byte FIPS 205 key", other=lambda _: b"")
siblings = iter([ZERO] * 8 + [ZERO[:15]])
row(False, stateless, "signed with a last node of 15 bytes", sibling=lambda _: next(siblings))

# These are aimed at changes in wider.py, or to shrincs.py in faults.py, that pass all the rows above.
row(True, stateless, "zero randomizer", R=ZERO)
row(True, stateless, "equal roots", other=same)
row(True, stateless, "message of 1025 bytes", message=pattern(1025))
row(False, stateful, "depth 9 and digit sum 239", depth=9, index=300, total=239)
row(False, stateful, "depth 65 and digit sum 241", depth=65, index=2**40, total=241)
row(False, stateful, "counter 0 and digit sum 241", counter=0, total=241)
row(False, stateful, "depth 9 and signed with index 0x400", depth=9, index=0x400)
row(False, stateless, "unused node appended", sig=lambda s: s + ZERO)
row(False, stateless, "root reached after 8 nodes", nodes=8)
row(False, stateless, "signed under a 49-byte key", other=lambda _: pattern(17))
for i in [5, 10]:
    row(False, stateless, f"signed under a root that is wrong in byte {i}", claim=lambda r: flip(r, i))
for n in [16, 256]:
    row(False, stateful, f"{n} bytes appended to the key", key=lambda k: k + bytes(n))
for mode in [stateful, stateless]:
    row(False, mode, "byte 1 appended", sig=lambda s: s + b"\1")
    row(
        False,
        mode,
        "context of 256 bytes signed with a two-byte length",
        ctx=pattern(256),
        prefix=b"\1\0" + pattern(256),
    )
    row(
        False,
        mode,
        "signed under a root with two errors that cancel under addition",
        root_if=lambda r: r[7] < 255 and r[15] > 0,
        claim=lambda r: r[:7] + bytes([r[7] + 1]) + r[8:15] + bytes([r[15] - 1]),
    )

# A verifier whose root computation returns zeros on failure would accept these.
for comment, signature in [
    ("stateful: zero key and wrong digit sum", b"\xfe" + bytes(547)),
    ("stateful: zero key and index out of range", b"\xfe" + ZERO + b"\x02" + bytes(530)),
    ("stateful: zero key and wrong length", b"\xfe" + bytes(548)),
    ("stateless: zero key and wrong length", b"\xff" + bytes(5775)),
]:
    add(False, comment, bytes(48), pattern(32), b"", signature)
write("verify.csv")

# A verifier that keeps lengths in 16 bits gets these wrong.
LONG = 2**16
for mode in [stateful, stateless]:
    row(True, mode, f"message of {LONG} bytes", message=pattern(LONG))
    row(False, mode, f"{LONG} bytes appended", sig=lambda s: s + bytes(LONG))
    row(False, mode, f"{LONG} bytes appended to the key", key=lambda k: k + bytes(LONG))
    row(False, mode, f"context of {LONG} bytes signed with length 0", ctx=pattern(LONG))
    row(False, mode, f"context of {LONG} bytes signed as empty", ctx=pattern(LONG), prefix=b"\0\0")
write("verify_long.csv")
