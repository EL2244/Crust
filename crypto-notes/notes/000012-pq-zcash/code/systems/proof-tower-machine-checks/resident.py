#!/usr/bin/env python3
"""resident.py VERIFY FILES RECORDS COMPARE : times the resident form of Lean's check, on the proofs that compare.py leaves in COMPARE."""
import glob
import statistics
import struct
import subprocess as sp
import sys

RUNS = 5


def slurp(path):
    with open(path, "rb") as f:
        return f.read()


def frame(*objects):
    """Each object is (kind, anchors, list, proof)."""
    return struct.pack("<I", len(objects)) + b"".join(struct.pack("<4I", k, nt, len(l), len(p)) + l + p for k, nt, l, p in objects)


def main(verify, files, records, work):
    frames = {}
    for n in sorted(int(p.split(".")[-1]) for p in glob.glob(work + "/statement.*")):
        s = slurp(f"{work}/statement.{n}")
        frames[f"block of {n}"] = frame((0, struct.unpack_from("<Q", s, 8)[0], s[16:], slurp(f"{work}/block.{n}")))
    size = {j: struct.unpack_from("<I", slurp(f"{files}/{j}.prog"), 12)[0] for j in "VS"}
    with open(records, "rb") as f:
        pairs = [f.read(size["V"] + size["S"]) for _ in range(32)]
    wallet = [(2, 0, r[:32], r[64:32 + size["V"]]) for r in pairs]
    frames["one proof of V"] = frame(wallet[0])
    frames["32 proofs of V"] = frame(*wallet)
    frames["junk behind 31 proofs of V"] = frame(*wallet[:31], (2, 0, wallet[31][2], bytes(size["V"] - 32)))
    frames["one proof of V twice"] = frame(wallet[0], wallet[0])
    lines = ""
    for i, b in enumerate(frames.values()):
        open(f"{work}/frame.{i}", "wb").write(b)
        lines += f"frame {work}/frame.{i}\n" * (RUNS + 1)
    r = sp.run([verify, files + "/image"], input=lines, capture_output=True, text=True, check=True)
    verdicts, ms = [l.split()[-1] for l in r.stdout.splitlines()], [int(l.split()[0]) for l in r.stderr.splitlines()]
    print("one core of", next(l.split(":")[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")))
    for i, name in enumerate(frames):
        at = i * (RUNS + 1)
        print(f"{name}: {verdicts[at]}, median of {RUNS} warm runs {statistics.median(ms[at + 1:at + RUNS + 1]) / 1000:.2f} s, first run {ms[at] / 1000:.2f} s")


if __name__ == "__main__":
    main(*sys.argv[1:])
