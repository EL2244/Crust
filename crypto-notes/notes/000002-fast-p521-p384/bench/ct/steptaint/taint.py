#!/usr/bin/env python3
"""Runs taint.c under valgrind on every operation: taint.py ADAPTER[:ARG]... [--only REGEX]
Two members of every class of ../kinds.py are tried.  Exit status 1 if anything is reported.
TAINT_LOADER, if set, goes between valgrind and the program: a dynamic linker with its symbols and its --library-path,
for a valgrind that cannot redirect the system's stripped one (a valgrind from nix on Ubuntu for AArch64)."""
import argparse, os, re, struct, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/..")
import kinds as inputs

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("adapters", nargs="+")
ap.add_argument("--build", default=HERE + "/build")
ap.add_argument("--only", default=".")
ap.add_argument("--workers", type=int, default=4)
a = ap.parse_args()


def run(job):
    adapter, (lib, curve, op, kinds) = job
    data, _ = inputs.table(curve, kinds, 1, f"{lib}.{curve}.{op}")
    n, size = struct.unpack("<II", data[:8])
    keep = [i for i in range(n) if i % inputs.MEMBERS < 2]
    with tempfile.NamedTemporaryFile() as f:
        f.write(struct.pack("<II", len(keep), size) + b"".join(data[8 + i * (size + 1):8 + (i + 1) * (size + 1)] for i in keep))
        f.flush()
        r = subprocess.run(["valgrind", "-q", "--vex-guest-chase=no", "--num-callers=4", "--max-stackframe=300000", *os.environ.get("TAINT_LOADER", "").split(),
                            a.build + "/taint", adapter, curve, op, f.name],
                           capture_output=True, text=True)
    return r.returncode, r.stdout.strip() or f"{lib} {curve} {op}: NOT RUN", r.stderr


jobs = [(adapter, line.split()) for adapter in a.adapters
        for line in subprocess.run([a.build + "/list", adapter], check=True, capture_output=True, text=True).stdout.splitlines()
        if re.search(a.only, line) and re.search("[A-Z]", line.split()[3])]
with ThreadPoolExecutor(a.workers) as pool:
    results = list(pool.map(run, jobs))
for status, out, err in results:
    print(("ok   " if status == 0 else "FAIL ") + out)
    if status:
        print("".join("     " + line for line in err.splitlines(True)[:24]))
print(f"{len(results)} operations, {sum(status != 0 for status, _, _ in results)} with reports")
sys.exit(any(status for status, _, _ in results) or not results)
