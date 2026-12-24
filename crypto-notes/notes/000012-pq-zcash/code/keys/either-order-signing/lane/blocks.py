#!/usr/bin/env python3
"""blocks.py even FILES RECORDS : the value proofs of the first 1,024 pairs, as the file even
blocks.py cells PAYMENTS BATCH N.. : BATCH.cells as a block prover takes it, and statement.N for the first N slots, repeated if need be
blocks.py spoil PAIRS OUT N : changes the byte N places before the end of the first record"""
import struct
import sys


def slurp(path, n=-1):
    with open(path, "rb") as f:
        return f.read(n)


def record(program):
    return struct.unpack_from("<I", slurp(program, 24), 12)[0]


cmd, *a = sys.argv[1:] or [None]
if cmd == "even":
    v, u = record(a[0] + "/V.prog"), record(a[0] + "/union.prog")
    b = slurp(a[1], 1024 * u)
    assert len(b) == 1024 * u, "fewer than 1,024 pairs"
    open("even", "wb").write(b"".join(b[i:i + 32] + b[i + 64:i + 32 + v] for i in range(0, len(b), u)))
elif cmd == "cells":
    items, index, table = (slurp(f"{a[0]}/{x}") for x in ("items", "index", "table"))
    cell = {items[128 * i:128 * i + 32]: items[128 * i + 64:128 * i + 128] + index[8 * i:8 * i + 2] for i in range(len(items) // 128)}
    b = slurp(a[1])
    slots = [b[64 * i:64 * i + 64] for i in range(1024)]
    open(a[1] + ".cells", "wb").write(b + b"".join(cell[s[:32]] for s in slots))
    for n in map(int, a[2:]):
        listed = b"".join(cell[slots[i % 1024][:32]][:32] + slots[i % 1024][32:] for i in range(n))
        open(f"statement.{n}", "wb").write(struct.pack("<2Q", 2 * n, len(table) // 32) + listed + table)
elif cmd == "spoil":
    b = bytearray(slurp(a[0]))
    assert 0 < int(a[2]) <= record("union.prog")
    b[record("union.prog") - int(a[2])] ^= 1
    open(a[1], "wb").write(b)
else:
    sys.exit(__doc__)
