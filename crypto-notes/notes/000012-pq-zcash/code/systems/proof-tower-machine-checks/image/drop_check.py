#!/usr/bin/env python3
"""drop_check.py IN OUT WHERE N : removes one check from a program of the block proof (section 2 of a circuit file).

The checks are the rows that test a sum of products for zero, other than those that belong to a division or a path step.
N counts them from the first, or from the last if it is negative. WHERE is rows (the slots are cleared, and the op list
tests an empty row), ops (the op is removed, and the row stays), or both.
"""
import struct
import sys

OP_WORDS = {1: 4, 2: 5, 4: 5, 5: 6, 6: 9, 7: 4}
OWN_ROWS = {4: 1, 5: 2}
NONE = 2 ** 32 - 1


def split(b):
    h = list(struct.unpack_from("<64I", b))
    sizes = [2048 * h[7], 16 * h[12], 8 * h[8], 12 * h[9], 4 * h[10] + 4, 8 * h[11], 4 * h[5], 4 * h[5], 4 * h[5], 4 * h[6],
             4 * h[15], 4 * h[14], 4096 * h[0], 40 * h[18], 12 * h[19], 4096]
    o, sec = 256, []
    for n in sizes:
        sec.append(bytearray(b[o:o + n]))
        o += n + -n % 64
    return h, sec


def checks(op):
    """The places in the op list of the checks that have a product."""
    i = skip = 0
    while op[i]:
        if skip:
            skip -= 1
        elif op[i] == 2 and op[i + 3] == NONE and op[i + 2]:
            yield i
        skip += OWN_ROWS.get(op[i], 0)
        i += OP_WORDS[op[i]]


def main(src, dst, where, n):
    h, sec = split(open(src, "rb").read())
    op = list(struct.unpack(f"<{h[15]}I", sec[10]))
    found = list(checks(op))
    i = found[int(n)]
    slot, length = op[i + 1], op[i + 2]
    if where != "ops":
        for s in sec[6:9]:
            s[4 * slot:4 * (slot + length)] = bytes(4 * length)
    if where != "rows":
        del op[i:i + 5]
        h[15] -= 5
        sec[10] = struct.pack(f"<{h[15]}I", *op)
    print(f"check {int(n) % len(found)} of {len(found)}, {length} products, dropped from {where}")
    open(dst, "wb").write(struct.pack("<64I", *h) + b"".join(bytes(s) + bytes(-len(s) % 64) for s in sec))


if __name__ == "__main__":
    main(*sys.argv[1:])
