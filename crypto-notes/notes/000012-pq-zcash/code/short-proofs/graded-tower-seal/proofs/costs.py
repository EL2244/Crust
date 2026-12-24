#!/usr/bin/env python3
"""costs.py WORK TOWER CORES GROUPS.. : bytes, times and memory of the block prover for blocks of these sizes.

WORK is the folder of files.sh and proofs.sh, and TOWER is tower (graded) or short. Batches are proved one after another, each
on CORES threads, and then the block proof. Times are medians of three runs, in seconds of elapsed time.
"""
import os
import re
import subprocess as sp
import sys

CODE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
TOP, BATCH = CODE + "/short-proofs/short-tower-block", CODE + "/shared/wallet-proof/batch/bin/prove"
SLOTS = 1024


def run(*cmd, cwd=None):
    r = sp.run(cmd, cwd=cwd, capture_output=True, text=True)
    return r.stdout + r.stderr


def batch(tower, groups, size, out, memo={}):
    """Seconds without and with admission, and GB, for a batch of the first groups."""
    if groups not in memo:
        with open(f"records.{tower}", "rb") as f, open("part", "wb") as g:
            g.write(f.read(size * groups))
        s = run(BATCH, "batch.kf", os.path.abspath("part"), os.path.abspath(out), "3", cwd=tower)
        total, admission, gb = (float(re.search(p, s)[1]) for p in (r"median (\S+) s", r"admission (\S+)", r"memory (\S+) GB"))
        memo[groups] = (total - admission * SLOTS / 1e6, total, gb)
    return memo[groups]


def main(work, tower, cores, *sizes):
    os.chdir(work)
    os.environ.update(OMP_NUM_THREADS=cores, RUNS="3")
    size = int.from_bytes(open(tower + "/union.prog", "rb").read(16)[12:], "little")
    have = len([f for f in os.listdir("blocks." + tower) if f.startswith("batch.")])
    print(f"{tower}, {cores} cores: groups, bytes, batches without and with admission, block proof, sum without and with admission, peak GB, check ms")
    for n in map(int, sizes):
        run(sys.executable, TOP + "/statements.py", f"blocks.{tower}/statement.6144", "statement", f"first:{n}")
        count = -(-n // SLOTS)
        period = min(have, 6)  # longer lists repeat the first 6,144 groups
        parts = [batch(tower, min(SLOTS, n - SLOTS * k), size, "part.out") for k in range(count)]
        s = run(TOP + "/bin/block-proof", "prove", tower + "/image", "statement", "proof", *(f"blocks.{tower}/batch.{k % period}" for k in range(count)))
        runs = sorted((float(m[2]), int(m[1]), float(m[3])) for m in re.finditer(r"(\d+) bytes, (\d+) ms.* (\S+) GB", s))
        ms, length, gb = runs[1]
        check = re.search(r"accepted, (\S+) ms", run(TOP + "/bin/block-proof", "verify", tower + "/image", "statement", "proof", "100"))[1]
        a, b = sum(p[0] for p in parts), sum(p[1] for p in parts)
        print(n, length, *(f"{x:.2f}" for x in (a, b, ms / 1e3, a + ms / 1e3, b + ms / 1e3, max(gb, parts[0][2]))), check, flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
