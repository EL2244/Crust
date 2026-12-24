#!/usr/bin/env python3
"""flat-copies.py [--check]  writes the proofs that three builds of one source share.

The crate aggregate-flat-verify has three builds. A proof whose text serves more than one of them is written once, in
Refine/Flat/Proof/Same or Refine/Flat203/Proof/Same, and copied with the names of the other build. A first line
"-- builds: A B" names the folders that take a copy; with no such line, all later builds do. The statement of the
registered form, Refine/Flat203/Statement/Registered.lean, is copied in the same way."""
import re
import sys
from pathlib import Path

REFINE = Path(__file__).resolve().parent.parent / "Refine"
BUILDS = {"Flat": "", "Flat203": "_203", "FlatRegistered": "_registered"}
MARK = "-- Copied by test/flat-copies.py. Do not edit.\n"
if sys.argv[1:] not in ([], ["--check"]):
    sys.exit(__doc__)
bad, copies = False, set()
for i, source in enumerate(BUILDS):
    for f in sorted((REFINE / source / "Proof" / "Same").glob("*.lean")) + sorted((REFINE / source / "Statement").glob("Registered*.lean")):
        text = f.read_text()
        if text.startswith(MARK):
            continue
        named = re.match(r"-- builds:(.*)\n", text)
        for to in named[1].split() if named else list(BUILDS)[i + 1 :]:
            out = text[named.end() :] if named else text
            out = re.sub(rf"Refine\.{source}\.(Code|Listed|Proof\.Own|Proof\.Same|Statement\.Suite|Statement\.Registered\w*)\b", rf"Refine.{to}.\1", out)
            out = re.sub(rf"Rust\.FlatVerify{source[4:]}\.", f"Rust.FlatVerify{to[4:]}.", out)
            out = re.sub(rf"([aA]ggregate_flat_verify){BUILDS[source]}(?!_)", rf"\g<1>{BUILDS[to]}", out)
            g = REFINE / to / f.relative_to(REFINE / source)
            if g in copies or g.exists() and not g.read_text().startswith(MARK):
                sys.exit(f"{g} is no copy, or has two sources, and is left as it is")
            copies.add(g)
            if not g.exists() or g.read_text() != MARK + out:
                bad = True
                if "--check" in sys.argv:
                    print(f"{g} differs")
                else:
                    g.parent.mkdir(parents=True, exist_ok=True)
                    g.write_text(MARK + out)
strays = [g for to in BUILDS for g in sorted((REFINE / to).rglob("*.lean")) if g not in copies and g.read_text().startswith(MARK)]
for g in strays:
    print(f"{g} is marked as a copy and has no source")
if not copies:
    print("no source was found")
sys.exit(bool(strays) or not copies or bad and "--check" in sys.argv)
