#!/usr/bin/env python3
"""hollow.py BIN CIRCUITS PAYMENTS RECORDS WORK : compiles two circuit files with a hollow circuit for S, and proves blocks without signatures.

In the first file the circuit has no constraints, and each item of S is an arbitrary word. In the second it keeps S1 to S3 but for the
signature verifier, and the items are the payments' own. BIN holds the compiled Test.lean and Verify.lean, and RECORDS the proofs of V.
"""
import contextlib
import hashlib
import io
import os
import shutil
import struct
import subprocess as sp
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/image")
import compile as compiler
import hashes
from mutants import keep_rows
from pack import slurp, spill

COUNT, MESSAGE, OUT = 16, 2, 18


def table(item, blocks, words):
    """All zero but block 0, whose message holds 1, the item and the type, and whose call is switched off: its state starts at zero."""
    message = struct.pack("<Q", 1) + item + struct.pack("<3Q", 10, 0, 0)
    iv, hashes.IV = hashes.IV, (0,) * 8
    out = struct.pack("<8I", *hashes.compress((0,) * 8, message, 0, 0, 0))
    hashes.IV = iv
    t = bytearray(8 * blocks * words)
    t[8 * MESSAGE:8 * MESSAGE + 64], t[8 * OUT:8 * OUT + 32] = message, out
    return bytes(t)


def empty(circuits, payments):
    """Runs in the work folder; leaves S.circ and S.tables there, and returns the items."""
    keep_rows("S.circ", lambda _: False)
    head = struct.unpack_from("<8Q", slurp("S.circ"))
    items = [hashlib.sha256(b"no signature %d" % i).digest() for i in range(COUNT)]
    spill("S.tables", b"".join(table(y, head[2] - head[1], head[3]) for y in items))
    return items


def unsigned(circuits, payments):
    head = struct.unpack_from("<8Q", slurp("S.circ"))
    first, own, *_ = slurp(circuits + "/S.txt").split(b"\npart ")
    spill("S.txt", first + b"\npart " + own + b"\n")
    compiler.run(circuits + "/compile", "S.txt", "S", f"blocks={head[2] - head[1]}")
    shutil.copy("S.adv", "adv.S")
    size = os.path.getsize(payments + "/s.vars") // (os.path.getsize(payments + "/items") // 128)
    spill("s.vars", slurp(payments + "/s.vars")[:size * COUNT])
    compiler.run(circuits + "/fill", "S.wit", "S.tables", "s.vars")
    return [slurp(payments + "/items")[128 * i + 32:128 * i + 64] for i in range(COUNT)]


def shell(c, **k):
    return sp.run("ulimit -s 4000000; " + c, shell=True, executable="/bin/bash", capture_output=True, text=True, **k).stdout.strip()


def prove_block(hollow, lean, circuits, payments, records, work):
    items = []
    with contextlib.redirect_stdout(io.StringIO()):
        compiler.main(HERE + "/image/main.txt", circuits, work, lambda s: s == "circuits" and items.extend(hollow(circuits, payments)))
    print(" ", shell(f"{lean}/test image . - okBase headTop checkP flag checkS | tail -n +2").replace("\n", ", "))
    compiler.run(compiler.WALLET + "/bin/prove", "S.circ", slurp("S.shape").decode().strip(), "S.tables", str(COUNT), "S.records")
    nv, ns = (struct.unpack_from("<I", slurp(j + ".prog"), 12)[0] for j in "VS")
    new = slurp("S.records")
    with open(records, "rb") as f:
        old = f.read((nv + ns) * COUNT)
    spill("records", b"".join(old[(nv + ns) * i:][:32] + items[i] + old[(nv + ns) * i + 64:][:nv - 32] + new[ns * i + 32:ns * (i + 1)] for i in range(COUNT)))
    os.makedirs("payments", exist_ok=True)
    for name in "items", "index", "table":
        shutil.copy(f"{payments}/{name}", "payments")
    listed = slurp(payments + "/list")
    spill("payments/list", b"".join(listed[64 * i:64 * i + 32] + items[i] for i in range(COUNT)))
    compiler.run(sys.executable, compiler.CODE + "/systems/tower-specification/proofs/blocks.py", ".", "payments", "records", "blocks")
    block = compiler.TOP + "/bin/block-proof"
    compiler.run(block, "prove", "image", f"blocks/statement.{COUNT}", "block", "blocks/batch.0")
    c = shell(f"PIN=$(cat digest) {block} verify image blocks/statement.{COUNT} block").split(",")[0]
    print(f"  a block of {COUNT} payments with no signature, under the file's own digest: C verifier {c}, Lean's check",
          shell(f"{lean}/verify image", input=f"block blocks/statement.{COUNT} block\n").split()[-1])


def main(*args):
    *paths, work = map(os.path.abspath, args)
    for name, hollow in ("S without constraints", empty), ("S without the signature verifier", unsigned):
        print(name)
        prove_block(hollow, *paths, f"{work}/{hollow.__name__}")


if __name__ == "__main__":
    main(*sys.argv[1:])
