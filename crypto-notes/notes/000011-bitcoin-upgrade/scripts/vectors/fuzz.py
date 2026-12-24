#!/usr/bin/env python3
"""Compares verify.c with the Python verifier on random inputs, under ASan and UBSan (Chapter 14).

Half of the inputs are built to order, at a random position with random lengths, some of them
breaking one rule. The rest are such inputs or rows of verify.csv with a field damaged. verify.c
gets exactly sized buffers and must agree on every input.

    python3 fuzz.py [batches of 1,000]    (about two minutes; needs GCC and OpenSSL)
"""

import collections
import csv
import multiprocessing
import random
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from build import S, build, flip, stateful, stateless

ROWS = [[bytes.fromhex(x) for x in r[:4]] for r in list(csv.reader(open("verify.csv")))[1:]]


def built(r, label):
    """A new key and signature; each rule is broken with a small probability."""
    rarely = lambda odd, usual: odd if r.random() < 0.05 else usual
    options = dict(
        message=r.randbytes(r.choice([0, 32, r.randrange(200), r.randrange(2000)])),
        ctx=r.randbytes(rarely(r.randrange(256, 600), r.choice([0, 255, r.randrange(256)]))),
        swap=rarely(True, False),
        claim=rarely(lambda root, at=r.randrange(16): flip(root, at), lambda root: root),
    )
    if r.random() < 0.3:
        return build(stateless, label, top=r.randrange(512), nodes=rarely(r.choice([8, 10]), 9), **options)
    depth = r.choice([r.randrange(1, 10), r.randrange(1, 70), r.randrange(1, 256)])
    usual = (min(depth, 64) + 7) // 8
    width = rarely(r.randrange(1, 10), usual)
    index = r.getrandbits(min(8 * width, 64, rarely(64, depth)))
    nodes, total = rarely(depth + r.choice([-1, 1]), depth), rarely(240 + r.choice([-16, -1, 1, 16]), 240)
    return build(stateful, label, depth=depth, width=width, index=index, nodes=nodes, total=total, **options)


def damaged(r, row):
    """The row with one field cut, extended, overwritten in part, or taken from a row of verify.csv."""
    row, i = list(row), r.choice([0, 1, 2, 3, 3, 3])
    x, at = row[i], r.randrange(len(row[i]) + 1)
    row[i] = r.choice(
        [
            lambda: x[:at],
            lambda: x[at:],
            lambda: x[: -r.choice([1, 16])],
            lambda: x + bytes(r.choice([1, 16, 256])),
            lambda: x[:at] + r.randbytes(1) + x[at + 1 :],
            lambda: r.randbytes(1) + x[1:],
            lambda: x[:17] + r.randbytes(1) + x[18:],
            lambda: x[:at] + r.choice(ROWS)[i][at:],
            lambda: r.choice(ROWS)[i],
        ]
    )()
    return row


def batch(n):
    r, lines, counts = random.Random(n), ["header"], collections.Counter()
    for i in range(1000):
        row = built(r, f"{n}/{i}") if i % 4 < 3 else r.choice(ROWS)
        if i % 2:
            row = damaged(r, row)
        pubkey, message, ctx, signature = row
        valid = S.shrincs_verify(message, signature, ctx, pubkey)
        counts["damaged" if i % 2 else "built", signature[:1] == b"\xff", valid] += 1
        lines.append(",".join(x.hex() for x in row) + f",{valid},batch {n} input {i}")
    run = subprocess.run(VERIFY, input="\n".join(lines) + "\n", text=True, stdout=subprocess.PIPE)
    assert run.stdout == "1000 vectors pass\n" and not run.returncode, run.stdout
    return counts


with tempfile.TemporaryDirectory() as d:
    VERIFY = d + "/verify"
    flags = "-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -DSLACK=0"
    subprocess.run(["gcc", *flags.split(), "verify.c", "-lcrypto", "-o", VERIFY], check=True)
    for name in ("verify.csv", "verify_long.csv"):
        print(name + ":", subprocess.check_output(VERIFY, stdin=open(name), text=True), end="")
    with multiprocessing.get_context("fork").Pool(4) as pool:
        counts = sum(pool.map(batch, range(int(sys.argv[1]) if sys.argv[1:] else 40), 1), collections.Counter())
assert counts.total() > 0
print(f"The verifiers agree on {counts.total():,} random inputs, and the sanitizers report nothing.")
for kind in ("built", "damaged"):
    for mode, name in enumerate(["stateful", "stateless"]):
        print(f"  {kind}, {name}: {counts[kind, mode, True]:,} valid, {counts[kind, mode, False]:,} invalid")
