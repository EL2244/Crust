#!/usr/bin/env python3
"""Tests the links to Commonware's source in the files of FILES against the published crates.

    cargo fetch && python3 cites.py     the lines that each link names must have the hash that cites.txt holds
    python3 cites.py --show             prints the lines too
    python3 cites.py --write            stores the hashes, after the lines of a new link have been read
"""
import hashlib
import os
import pathlib
import re
import sys

FILES = ("specs/commonware-interface.md", "specs/simplex-lists.md", "proofs/own-key-timelock-engine.md")
LINK = re.compile(r"docs\.rs/crate/([a-z0-9-]+)/([0-9.]+)/source/([^\s#)]+)#(\d+)(?:-(\d+))?\)")
home = pathlib.Path(os.environ.get("CARGO_HOME", pathlib.Path.home() / ".cargo"))
here = pathlib.Path(__file__).resolve().parent


def lines(cite, shift=0):
    crate, version, path, first, last = cite
    (root,) = list(home.glob(f"registry/src/*/{crate}-{version}"))[:1]
    return (root / path).read_text().splitlines()[int(first) - 1 + shift:int(last or first) + shift]


def row(cite, shift=0):
    crate, version, path, first, last = cite
    digest = hashlib.sha256("\n".join(lines(cite, shift)).encode()).hexdigest()[:12]
    return f"{crate}-{version}/{path}:{first}-{last or first} {digest}"


cites = sorted(set(LINK.findall("\n".join((here.parent / name).read_text() for name in FILES))))
if "--write" in sys.argv:
    (here / "cites.txt").write_text("".join(row(cite) + "\n" for cite in cites))
if "--show" in sys.argv:
    for cite in cites:
        print("--- " + row(cite), *lines(cite), sep="\n")
stored = set((here / "cites.txt").read_text().splitlines())
bad = sorted({row(cite) for cite in cites} ^ stored)
moved = sum(row(cite, 1) in stored for cite in cites)  # control: other lines must have other hashes
print(*bad, f"{len(cites)} places, {len(bad)} differences; {moved} still hold one line further down", sep="\n")
sys.exit(1 if bad or not cites or moved else 0)
