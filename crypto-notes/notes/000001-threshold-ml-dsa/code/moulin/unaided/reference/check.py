#!/usr/bin/env python3
"""Unaided Moulin: a second program, written from specs/moulin-unaided.md, its engine and moulin-block.md.

Run: python3 check.py FILE   for a vector file of the table below. It forms each line and exits 0 if all agree, in order.
It needs numpy, mpmath, a hashlib on OpenSSL 3, cc for the ring products in ring.c, and cryptography for ML-KEM keys, decapsulation and ML-DSA-87 keys.
No value is taken from the file: all follow from the inputs that vectors/README.md names.
A block takes about ten minutes and 9 GB of memory on the lattice engine, and under a minute and 4.5 GB on the plain one. Each other file takes under two minutes and 1 GB.

It plays all parties and the coordinator in one process, and not in constant time. All are honest,
so the checks that it holds (C1 and C12 in part, C2 to C11, E1 to E7) are seen to fail only at C10. It reads back no stored share, and has no rule on old shares. A consent to a message names no sharing, so C12 compares none with that of the batch.
C1 of a batch reads only the first byte of the kind and of n_a, and a task too short to read ends the program with an error.
It is independent of the sources of the crates, with two limits: a few constants, which the texts also give, are copied from the vector files, and the six values of C9 follow the crate.
The layout of a block and the mixer follow calc/moulin/block.py and moulin/lines/vectors/make.py in form.
The form in three rounds (moulin/three.py) serves the plays of calc/security/randomness-moulin-unaided-three-rounds.py, and no vector file judges it.
"""
import importlib
import sys
from pathlib import Path

# The crate, seen from this one, and the name of the file.
FILES = {
    "../mpc/engine": "engine.single",
    "../mpc/engine-run": "engine.run",
    "../mpc/engine-run-long": "engine.long_run",
    "../mpc/engine-carried": "engine.carried",
    "../unaided/layouts": "layouts.layouts",
    "../unaided/programs": "programs.lines",
    "../unaided/sessions": "sessions.lines",
    "../unaided/runs": "runs.on_plain",
    "../unaided/varied-run": "runs.varied",
    "../unaided/lattice-run": "runs.on_lattice",
    "../unaided/carried-run": "runs.by_carries",
    "../block/block": "block.maps",
    "../block/run": "block.on_plain",
    "../block/wide-run": "block.wide",
    "../block/lattice-run": "block.on_lattice",
}

if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve()
    name = "../" + path.parts[-3] + "/" + path.stem
    module, function = FILES[name].split(".")
    made = [f"{a}: {b}".rstrip() for a, b in getattr(importlib.import_module("lines." + module), function)()]
    given = [line.rstrip() for line in path.read_text().splitlines()]
    off = [a.split(":")[0] for a, b in zip(given, made) if a != b]
    print(f"{name}: {min(len(given), len(made)) - len(off)} of {max(len(given), len(made))} lines agree", *off, sep="\n")
    sys.exit(1 if off or len(given) != len(made) else 0)
