#!/usr/bin/env python3
"""block.py IMAGE SPEND R PAYMENTS WORK : authorizes the payments of the folder PAYMENTS (written by plans, at most 1,024 groups), proves their
spends, and makes and checks the batch proof and the block proof, or the seal if IMAGE has two levels.
IMAGE comes from ../circuits/image.py, and SPEND holds V.wit and V.vars. JOBS sets the number of processes, and ROWS the format of the
history proof (4096 or 16384). Records that WORK already holds are kept."""
import os
import struct
import subprocess as sp
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = os.path.normpath(HERE + "/../../..")
WALLET, TOP, CIRCUITS = CODE + "/shared/wallet-proof", CODE + "/short-proofs/short-tower-block", CODE + "/systems/tower-specification/circuits"
image, spend, r, pay, work = [os.path.abspath(a) for a in sys.argv[1:3]] + [sys.argv[3]] + [os.path.abspath(a) for a in sys.argv[4:6]]
jobs = int(os.environ.get("JOBS", os.cpu_count()))
read = lambda f: open(f, "rb").read()


def run(*cmd, cwd=None):
    out = sp.run(cmd, capture_output=True, text=True, cwd=cwd)
    if out.returncode:
        sys.exit(f"{cmd}: {out.stdout}{out.stderr}")
    return out.stdout.strip()


os.makedirs(work, exist_ok=True)
os.chdir(work)
n = len(read(pay + "/index")) // 8
if not os.path.exists("V.rec"):
    run(CIRCUITS + "/history/bin/history" + os.environ.get("ROWS", "4096"), read(image + "/tag.bin")[32:].hex(), "inputs", pay, spend + "/V.vars", str(n), "child.vars")
    run(HERE + "/../circuits/bin/fill", spend + "/V.wit", "V.tab", pay + "/v.vars", "child.vars")
    step, shape = -(-n // jobs), open(image + "/V.shape").read().strip()
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(lambda a: run(WALLET + "/bin/prove", image + "/V.circ", shape, "V.tab", str(min(step, n - a)), f"V.{a}", str(a)), range(0, n, step)))
    open("V.rec", "wb").write(b"".join(read(f"V.{a}") for a in range(0, n, step)))
    run("sh", "-c", "rm V.tab child.vars V.[0-9]*")
if not os.path.exists("S.rec"):
    run(HERE + "/bin/host", "run", image, r, pay + "/plans", "S.rec")
V, S, items, index, table = read("V.rec"), read("S.rec"), read(pay + "/items"), read(pay + "/index"), read(pay + "/table")
v, s, sealed = len(V) // n, len(S) // n, not os.path.exists(image + "/batch.kf")
print(f"groups {n}; upload of a group {v - 32 - 32 * sealed + s - 96} bytes: spend proof {v - 32 - 32 * sealed}, authority side {s - 96}")
if sealed:
    open("records", "wb").write(b"".join(V[v * i:v * i + v] + S[s * i:s * i + s] for i in range(n)))
    run(sys.executable, CODE + "/recursion/masked-wallet-aggregation/circuit/pack.py", image + "/image", "records", ".", str(n), pay + "/table")
    assert read("list")[8:8 + 64 * n] == read(pay + "/list")
    for step in ("admit", "records", "witness"), ("prove", "witness", "seal"), ("verify", "seal"):
        print("seal:", run(HERE + "/bin/seal", step[0], image + "/image", "list", *step[1:]).split(" ms")[0].split(" core")[0])
    sys.exit()
run(WALLET + "/batch/bin/union", "pair", image + "/V.prog", image + "/S.prog", "V.rec", "S.rec", "pairs.rec")
print("batch:", run(WALLET + "/batch/bin/prove", "batch.kf", work + "/pairs.rec", work + "/batch", cwd=image).splitlines()[-1])
batch = read("batch")
cell = {items[128 * i:128 * i + 32]: items[128 * i + 64:128 * i + 128] + index[8 * i:8 * i + 2] for i in range(n)}
open("batch.cells", "wb").write(batch + b"".join(cell[batch[64 * i:64 * i + 32]] for i in range(1024)))
open("statement", "wb").write(struct.pack("<2Q", 2 * n, len(table) // 32) + read(pay + "/list") + table)
print("block:", run(TOP + "/bin/block-proof", "prove", image + "/image", "statement", "block", "batch.cells").split(",")[0])
print("block:", run(TOP + "/bin/block-proof", "verify", image + "/image", "statement", "block").split(",")[0])
