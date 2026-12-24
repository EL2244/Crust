#!/usr/bin/env python3
"""What majority and packed Moulin would add to each block among 25 validators, and what a newcomer to a chain reads.

Run: python3 beside.py
The first part takes bytes from the stored rows of benchmarks/rows. A validator's share of a signature through a
coordinator is the bytes of the parties that work and of the coordinator, over N. The second part counts blocks and
certificates with the fields of sizes.py.
"""
import contextlib
import io
import json
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROWS = HERE.parents[2] / "benchmarks/rows"
N, RATE = 25, 0.58  # RATE: the share of attempts that pass in the forms of majority Moulin


def load(path):
    with contextlib.redirect_stdout(io.StringIO()):
        return runpy.run_path(str(HERE.parent / path))


def value(name):
    design, _ = name.split("#")
    return next(row["value"] for row in map(json.loads, (ROWS / f"{design}.jsonl").open()) if row["id"] == name)


def check(name, ok, control):
    print("pass" if ok else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    if not ok or control:
        sys.exit(1)


def shared(design, cell, parties, rate):
    """Mean bytes of a validator for one signature, scaled from the sample's pass rate to this rate."""
    row = lambda what: value(f"{design}#{what}-{cell}")
    return (parties * row("bytes-later") + row("coordinator-bytes-later")) / N * row("accept") / rate


print("# A lasting key on each block, kB per validator")
cell = "t17-n25-f8-batch32-sealed1"
heard = value(f"moulin-packed#coordinator-bytes-later-{cell}") / value(f"moulin-packed#in-bytes-later-{cell}")
check("23 parties work in packed Moulin, by what the coordinator sends", round(heard) == 23, round(heard) == 17)
print(f"majority Moulin {shared('moulin-majority', cell, 17, RATE) / 1e3:.0f}")
print(f"packed Moulin {shared('moulin-packed', cell, 23, RATE) / 1e3:.0f}")

sizes = load("chain/sizes.py")
certificate, DIGEST = sizes["cert_message"], sizes["DIGEST"]
print("# A newcomer to 10,000 blocks of 256 bytes, MB")
for name, size in (("lists at 25", sizes["listed"](25, 17)), ("lists at 100", sizes["listed"](100, 67)), ("BLS", 96)):
    read = lambda every: (10_000 * 256 + -(-10_000 // every) * certificate(size, DIGEST)) / 1e6
    print(name, f"one certificate for each block {read(1):.1f}, for each 128 blocks {read(128):.1f}")
