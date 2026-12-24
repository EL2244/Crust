#!/usr/bin/env python3
"""compare.py VERIFY FILES RECORDS BLOCKS WORK [JOBS] : runs the C verifiers and Lean's checks on the same honest and altered proofs.

VERIFY is the compiled Verify.lean and FILES the output of image/compile.py. RECORDS and BLOCKS come from wallets.sh and blocks.py in
../tower-specification/proofs. Wallet proofs and batches are also checked in their long forms.
"""
import collections
import os
import random
import struct
import subprocess as sp
import sys
from concurrent.futures import ThreadPoolExecutor

CODE = os.path.normpath(os.path.dirname(os.path.abspath(__file__)) + "/../..")
WALLET, TOP = CODE + "/shared/wallet-proof", CODE + "/short-proofs/short-tower-block/bin/block-proof"
BLOCK_SIZES = [1, 512, 1536, 3072, 6144, 12288, 24576, 49152]  # payments; the 6,144 are repeated to fill longer lists
DISTINCT = 6144
SLOTS, PADS = 1024, 910
rng = random.Random(1)


def slurp(path, at=0, n=-1):
    with open(path, "rb") as f:
        f.seek(at)
        return f.read(n)


def spill(path, data):
    with open(path, "wb") as f:
        f.write(data)
    return path


def flip(b, lo, hi):
    i = rng.randrange(lo, hi)
    return b[:i] + bytes([b[i] ^ 1 << rng.randrange(8)]) + b[i + 1:]


def altered(b, flips, start=0):
    """Bits flipped all over b from start on and near both ends, a word cleared, two words swapped, and other lengths."""
    i, j = (start + 16 * rng.randrange((len(b) - start) // 16) for _ in "ij")
    i, j = min(i, j), max(i, j)
    return ([flip(b, start, len(b)) for _ in range(flips)] + [flip(b, start, start + 64), flip(b, len(b) - 64, len(b))] +
            [b[:i] + bytes(16) + b[i + 16:], b[:i] + b[j:j + 16] + b[i + 16:j] + b[i:i + 16] + b[j + 16:], b[:-1], b + bytes(1)])


def run(*cmd, **k):
    return sp.run(cmd, capture_output=True, text=True, **k)


def main(verify, files, records, blocks, work, jobs="4"):
    verify, files, records, blocks = map(os.path.abspath, (verify, files, records, blocks))
    os.makedirs(work, exist_ok=True)
    os.chdir(work)
    cases = []  # (kind, honest, the C verifier's command, Lean's lines)

    size = {j: struct.unpack_from("<I", slurp(f"{files}/{j}.prog"), 12)[0] for j in "VS"}
    for k in 0, 1, 700:
        r = slurp(records, k * (size["V"] + size["S"]), size["V"] + size["S"])
        proof = {"V": r[:32] + r[64:32 + size["V"]], "S": r[32:64] + r[32 + size["V"]:]}
        for lane, j in enumerate("VS"):
            for n, b in enumerate([proof[j]] + altered(proof[j], 14) + [proof["S"][:32] + proof["V"][32:] if j == "V" else proof["V"]]):
                p = spill(f"{j}.{k}.{n}", b)
                cases.append((j, n == 0, (WALLET + "/bin/check", f"{files}/{j}.prog", p), [f"leaf {lane} {p}", f"long {lane} {p}"]))

    run(WALLET + "/batch/bin/compile", "batch.kf", os.path.abspath("batch.pg"), cwd=files, check=True)
    for k in 0, 1:
        b = slurp(f"{blocks}/batch.{k}")
        front, cells = b[:-66 * SLOTS], b[-66 * SLOTS:]
        for n, x in enumerate([front] + altered(front, 24, 64 * SLOTS) + [flip(front, 0, 64 * SLOTS) for _ in range(4)]):
            items, proof = x[:64 * SLOTS], x[64 * SLOTS:]
            free = lambda m: bytes(rng.randrange(256) for _ in range(m))
            pairs = b"".join(cells[66 * i:66 * i + 64] for i in range(SLOTS))
            long = proof + free(SLOTS // 4) + pairs + free(2 * SLOTS) + free(16 * PADS)
            names = [spill(f"batch.{k}.{n}.{e}", d) for e, d in (("c", x), ("items", items), ("short", proof + cells), ("long", long))]
            cases.append(("batch", n == 0, (WALLET + "/batch/bin/check", "batch.kf", os.path.abspath("batch.pg"), os.path.abspath(names[0])),
                          [f"batch {names[1]} {names[2]}", f"cli {names[1]} {names[3]}"]))

    head = lambda a, t: struct.pack("<2Q", len(a) // 32, len(t) // 32) + a + t
    for payments in BLOCK_SIZES:
        s = slurp(f"{blocks}/statement.{min(payments, DISTINCT)}")
        n = struct.unpack_from("<Q", s)[0]
        items, table = s[16:16 + 32 * n] * -(-payments // DISTINCT), s[16 + 32 * n:]
        s = head(items, table)
        run(TOP, "prove", files + "/image", spill(f"statement.{payments}", s), f"block.{payments}",
            *(f"{blocks}/batch.{i % (DISTINCT // SLOTS)}" for i in range(-(-payments // SLOTS))), env=dict(os.environ, FRESH="compare"), check=True)
        p = slurp(f"block.{payments}")
        other = [head(flip(items, 0, len(items)), table), head(items, flip(table, 0, len(table))), head(items[64:], table), head(items[:-32], table),
                 head(items[64:128] + items[:64] + items[128:], table), head(items[32:64] + items[:32] + items[64:], table),
                 head(bytes(32) + items[32:], table), head(items, table[:-32]), head(items, b""), head(items + items[:64], table)]
        for i, (x, y) in enumerate([(s, p)] + [(s, y) for y in altered(p, 16)] + [(x, p) for x in other if x != s]):
            a, b = spill(f"block.{payments}.{i}.s", x), spill(f"block.{payments}.{i}.p", y)
            cases.append((f"block of {payments}", i == 0, (TOP, "verify", files + "/image", os.path.abspath(a), os.path.abspath(b)), [f"block {a} {b}"]))

    def lean(part):
        text = "".join(l + "\n" for c in part for l in c[3])
        out = run("bash", "-c", f"ulimit -s 4000000; {verify} {files}/image", input=text).stdout
        return dict(l.rsplit(": ", 1) for l in out.splitlines())

    with ThreadPoolExecutor(int(jobs)) as pool:
        c_says = list(pool.map(lambda c: run(*c[2], cwd=files if c[0] == "batch" else None).returncode == 0, cases))
        lean_says = {k: v for d in pool.map(lean, [cases[i::int(jobs)] for i in range(int(jobs))]) for k, v in d.items()}
    count = collections.defaultdict(collections.Counter)
    for (kind, honest, _, lines), c in zip(cases, c_says):
        says = [lean_says[l] == "true" for l in lines]
        count[kind].update(proofs=1, honest=honest, accepted=c, agree=says[0] == c, forms=says[0] == says[-1])
        if says[0] != c or says[0] != says[-1] or c != honest:
            print("note:", lines[0], "C", c, "Lean", says)
    for kind, n in count.items():
        print(f"{kind}: {n['proofs']} proofs, {n['honest']} honest; C accepts {n['accepted']}; Lean's verdict is the same on {n['agree']}"
              + (f"; long and transmitted forms agree on {n['forms']}" if not kind.startswith("block") else ""))
    print(f"all: {len(cases)} proofs, {sum(n['honest'] for n in count.values())} honest, {sum(n['agree'] for n in count.values())} equal verdicts")


if __name__ == "__main__":
    main(*sys.argv[1:])
