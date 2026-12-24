#!/usr/bin/env python3
"""blocks.py FILES PAYMENTS RECORDS OUT [JOBS] : proves the batches over RECORDS, and writes the statements of blocks.

OUT/batch.K holds batch K as a block prover takes it: items, proof, and for each slot the listed part of V's item, its anchor
and the anchor's number. OUT/statement.N is the statement of the block of the first N payments.
"""
import os
import struct
import subprocess as sp
import sys
from concurrent.futures import ThreadPoolExecutor

PROVE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../shared/wallet-proof/batch/bin/prove")
SLOTS = 1024
SIZES = [1, 16, 32, 64, 75, 128, 512, 910, 1024, 1025, 1536, 3072, 4096, 6144]


def slurp(path):
    with open(path, "rb") as f:
        return f.read()


def main(files, payments, records, out, jobs="2"):
    records, out = os.path.abspath(records), os.path.abspath(out)
    os.makedirs(out, exist_ok=True)
    items, index, listed, table = (slurp(f"{payments}/{x}") for x in ("items", "index", "list", "table"))
    size = struct.unpack_from("<I", slurp(files + "/union.prog"), 12)[0]
    count = os.path.getsize(records) // size
    cell = {items[128 * i:128 * i + 32]: items[128 * i + 64:128 * i + 128] + index[8 * i:8 * i + 2] for i in range(count)}

    def batch(k):
        part, name = f"{out}/records.{k}", f"{out}/batch.{k}"
        with open(records, "rb") as f, open(part, "wb") as g:
            f.seek(size * SLOTS * k)
            g.write(f.read(size * SLOTS))
        line = sp.run([PROVE, "batch.kf", part, name], cwd=files, check=True, capture_output=True, text=True, env=dict(os.environ, SEED=str(k))).stdout
        os.remove(part)
        b = slurp(name)
        with open(name, "ab") as g:
            g.write(b"".join(cell[b[64 * i:64 * i + 32]] for i in range(SLOTS)))
        return f"batch {k}: {line.splitlines()[-1]}"

    with ThreadPoolExecutor(int(jobs)) as pool:
        print("\n".join(pool.map(batch, range(-(-count // SLOTS)))))
    for n in [n for n in SIZES if n <= count]:
        with open(f"{out}/statement.{n}", "wb") as g:
            g.write(struct.pack("<2Q", 2 * n, len(table) // 32) + listed[:64 * n] + table)


if __name__ == "__main__":
    main(*sys.argv[1:])
