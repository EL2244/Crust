#!/usr/bin/env python3
"""Runs steptaint on every operation of the adapters: steptaint.py ADAPTER[:ARG]... [--only REGEX]
The inputs are two random valid records and one of zeros (1, 2, .. for scalars that must not be 0).
Exit status 1 if anything is reported."""
import argparse, os, re, struct, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/..")
import kinds as inputs

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("adapters", nargs="+")
ap.add_argument("--build", default=HERE + "/../build")
ap.add_argument("--only", default=".")
ap.add_argument("--expect", action="store_true", help="the name of an operation begins with the report that it has to get (leaks.c)")
ap.add_argument("--discloses", help="branches at places that match this expression are allowed")
ap.add_argument("--workers", type=int, default=4)
a = ap.parse_args()
PLACE = os.environ.get("STEPTAINT_PLACE")


def run(job):
    adapter, (lib, curve, op, kinds) = job
    data, _ = inputs.table(curve, kinds, 1, f"{lib}.{curve}.{op}")
    size = struct.unpack("<I", data[4:8])[0]
    zeros = bytearray(size + 1)
    for i, k in enumerate(re.sub(r"(\d)(.)", lambda m: m[2] * int(m[1]), kinds)):  # scalars come first
        if k == "N": zeros[inputs.CURVES[curve].size * (i + 1)] = i + 1
    with tempfile.NamedTemporaryFile() as f:
        f.write(struct.pack("<II", 3, size) + data[8:8 + 2 * (size + 1)] + zeros)
        f.flush()
        os.chmod(f.name, 0o644)
        r = subprocess.run([a.build + "/steptaint", adapter, curve, op, f.name], capture_output=True, text=True,
                           env={**os.environ, "STEPTAINT_LOADS": "1"} if a.expect and "loaded_" in op else {**os.environ, "STEPTAINT_DISCLOSES": "1"} if a.discloses else None)
    out = r.stdout if r.returncode in (0, 1) else f"FAIL {lib} {curve} {op}: stopped, status {r.returncode}\n     {r.stderr.strip()}\n"
    if a.discloses:
        out = re.sub(f"branch(?=: .*({a.discloses}))", "discloses", out)
        if "     branch: " in out: r.returncode, out = 1, "FAIL" + out[4:]
    if a.expect:
        kinds, want = re.findall(r"^     (\w+)", out, re.M), op.split("_")[0]
        want = ("branch" if PLACE else "clean") if want == "moved" else want
        if "loaded_" in op:  # loaded_, unloaded_: only this count is asked for
            kinds, want = [k for k in kinds if k == "loaded"], want.replace("unloaded", "clean")
        r.returncode = int(r.returncode not in (0, 1) or (bool(kinds) if want == "clean" else want not in kinds or "rule" in kinds or "another" in kinds))
        out = f"ok   {op}\n" if r.returncode == 0 else "NOT AS EXPECTED\n" + out
    print(out, end="", flush=True)
    return r.returncode, sum(map(int, re.findall(r": (\d+) instructions", out)))


jobs = [(adapter, line.split()) for adapter in a.adapters
        for line in subprocess.run([a.build + "/list", adapter], check=True, capture_output=True, text=True).stdout.splitlines()
        if re.search(a.only, line) and re.search("[A-Z]", line.split()[3])]
with ThreadPoolExecutor(a.workers) as pool:
    results = list(pool.map(run, jobs))
print(f"{len(results)} operations, {sum(n for _, n in results)} instructions a run, {sum(status != 0 for status, _ in results)} {'not as expected' if a.expect else 'with reports'}" + (f", placed {PLACE}" if PLACE else ""))
sys.exit(any(status for status, _ in results) or not results)
