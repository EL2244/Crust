#!/usr/bin/env python3
"""bounds.py STATEMENT INDEX OUT [GROUP=BOUND ..] : the statement with a full table of anchors, a bound for each group and the mark.

INDEX holds the number of each group's anchor. The bounds lie 0, 100 or 2,000 above it, in turn, unless they are given.
"""
import hashlib
import struct
import sys

FULL = 1 << 13


def main(statement, index, out, *given):
    b = open(statement, "rb").read()
    n, nt = struct.unpack_from("<2Q", b)
    items, table = b[16:16 + 32 * n], b[16 + 32 * n:16 + 32 * (n + nt)]
    table += b"".join(hashlib.sha256(b"later anchor %d" % i).digest() for i in range(nt, FULL))
    x = open(index, "rb").read()
    have = len(x) // 8
    u = [min(FULL - 1, struct.unpack_from("<Q", x, 8 * (j % have))[0] + (0, 100, 2000)[j % 3]) for j in range(n // 2)]
    for g in given:
        j, d = g.split("=")
        u[int(j)] = struct.unpack_from("<Q", x, 8 * int(j))[0] + int(d) if d[0] in "+-" else int(d)
    bounds = struct.pack(f"<{len(u)}H", *u)
    tail = table + bounds + bytes(-len(bounds) % 32) + b"\xff" * 32
    open(out, "wb").write(struct.pack("<2Q", n, len(tail) // 32) + items + tail)


if __name__ == "__main__":
    main(*sys.argv[1:])
