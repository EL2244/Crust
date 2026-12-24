#!/usr/bin/env python3
"""Prints the rows of specs/all-live.md, section 3, as words that stand in a row in tests/unit/signer.rs (tools/reference.py).
It hashes each table of src/tables.rs again, with the package pycryptodomex, and fails unless the digest is the listed one.
Run: python3 pins.py"""
import re
import sys
from pathlib import Path

from Cryptodome.Hash import cSHAKE256

NOTE = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(NOTE / "code" / "calc" / "all-live"))
from _rows import rows

text = (NOTE / "specs" / "all-live.md").read_text()
cells = [[x.strip(" \x60") for x in line.split("|")[1:-1]] for line in re.findall(r"^\| (?:narrow|stock) \|.*$", text, re.M)]
digests = {(x[0], x[1]): x[2] for x in cells if len(x) == 3}
tables = {(r["kind"], "%d of %d" % (r["t"], r["n"])): r["table"] for r in rows()}
for kind, size, v, *numbers, weights, dense, _ in (x for x in cells if len(x) > 3):
    made = cSHAKE256.new(b"".join(x.to_bytes(8, "little") for x in tables[kind, size]), b"all-live/test").read(32).hex()
    assert made == digests[kind, size], (kind, size)
    listed = (weights.split(", ") + ["0"] * 5)[:5] if weights else ["0", "5"]  # the test writes five zeros as [0; 5]
    print("Pieces", kind.title(), *size.split(" of "), v.replace(",", ""), *(x.replace(",", "") for x in numbers), *listed, dense or 0, made)
