#!/usr/bin/env python3
"""Writes lean/Sylvanite/Proof/Leak/Bounds/SUITE from the files of V192T, but for those whose statements depend on the suite."""
import json, pathlib
ROOT = next(p for p in pathlib.Path(__file__).resolve().parents if (p / "params").is_dir()); B = ROOT / "lean/Sylvanite/Proof/Leak/Bounds"
OWN = "GuessSharp OmuFast OmuServe Guesser".split()
for s in json.load(open(ROOT / "params/suites.json"))["suites"]:
    for f in (B / "V192T").glob("*.lean"):
        if f.stem not in OWN: (B / s["name"] / f.name).write_text(f.read_text().replace("V192T", s["name"]))
