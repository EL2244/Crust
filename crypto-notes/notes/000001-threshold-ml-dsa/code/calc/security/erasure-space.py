#!/usr/bin/env python3
"""Exhaustive search of the rule on cut writes of shares, on the disk of one host.

Run: python3 erasure-space.py

It needs a C compiler, four cores and 3 GB, and takes three to five minutes. The model is _erasure-space.c, whose first lines
explain a case. It plays rule S0 and section 12 of specs/moulin-majority.md, sections 1 and 9 of specs/moulin-unaided.md,
section 9 of specs/graupel-keygen.md with rule N0 of proofs/graupel-erasure.md, and B.1 and B.6 of specs/gyre.md, in the terms
of proofs/erasure-hosts.md. Exit code 0 if each outcome is the wanted one.

Model. A host has one or two places and up to four blocks. The adversary picks each word, file and proof and its time, the
blocks that a store takes among those that the rule allows, and all faults: a crash between acts or inside a write, a power
cut, and a load, write, erasure or flush that fails. No count bounds the acts or the faults. A place of unaided Moulin that
was drawn for a resharing holds up to two names, and a seed of Gyre up to two space notes.

Left out: other hosts, runs and values; key files and proofs that fail to load; counters; shares of another key at one
place; the store of Graupel's dealer. Keys, seeds, records and entries lie in space of their own and are written in place.

GONE: a place at which a step, a start or a give-up has ended holds a run, or a secret byte in what reads show or on disk.
KEPT: a part of the kit of a share that was stored whole, or another part of the host, is changed with no file, proof or
word of removal for its place.
UP: with one part or block bad for good and no other fault, the host crashes at a start, or on a file or proof that it
was handed before.
ENDS: with no bad part, a start with no fault leaves a noted place below a held file, or after it a proof, or a give-up
of a seed with no name, leaves a place of Gyre.
In a schedule p0 is a place.
"""
import re
import subprocess
import sys
import tempfile
from multiprocessing.pool import ThreadPool

RULE = [  # design, places, blocks, blocks of one store, settings
    "majority R 2 2 bad side files", "majority G 3 2 bad side files", "majority RR 3 1", "majority RG 2 1 side", "majority RG 3 2", "majority RR 4 2",
    "majority RG 2 1 bad-block",
    "unaided R 4 2", "unaided R 2 1 bad side files", "unaided G 3 2 bad side files", "unaided RG 2 1", "unaided GG 3 2", "unaided GG 1 1 bad-block",
    "graupel R 3 2 bad side files remove", "graupel G 3 2 bad side files remove", "graupel RG 2 1 side", "graupel RG 3 2 remove", "graupel RG 2 1 bad-block",
    "gyre R 3 2 bad side", "gyre R 4 2", "gyre RR 2 1", "gyre RR 3 2", "gyre RR 2 1 shared side", "gyre RR 1 1 shared bad",
]
ONE = {"majority": "majority R 2 2", "unaided": "unaided R 4 2", "graupel": "graupel R 2 2", "gyre": "gyre R 3 2"}
MADE = {"majority": "majority G 2 2", "unaided": "unaided G 2 2", "graupel": "graupel G 2 2"}
TWO = {"majority": "majority RG 2 1", "unaided": "unaided GG 2 1", "graupel": "graupel RG 2 1", "gyre": "gyre RR 2 1"}
ALL, FILES = list(ONE), list(MADE)
CONTROLS = [  # the clause that is dropped, the claim that breaks, the cases, the designs
    ("entry-after-share", "GONE", ONE, ALL), ("entry-not-durable", "GONE", ONE, ALL), ("part-of-space", "GONE", ONE, ALL),
    ("entry-torn", "ENDS", ONE, ALL), ("entry-torn", "KEPT", ONE, ["unaided"]), ("record-after-share", "GONE", MADE, FILES),
    ("entry-goes-first", "GONE", ONE, ALL), ("free-once-clear", "KEPT", TWO, ALL), ("free-while-entry-fails", "KEPT", TWO, ALL),
    ("entry-alone-is-no-share", "GONE", ONE, FILES), ("failing-entry-is-absent", "KEPT", ONE, FILES),
    ("record-goes-past-entry", "GONE", ONE, ["majority", "graupel", "gyre"]), ("failing-entry-is-absent", "GONE", ONE, ["unaided"]),
    ("past-failing-binding", "GONE", ONE, ["majority"]), ("past-failing-erasure", "GONE", ONE, ALL),
    ("start-does-not-repeat", "ENDS", ONE, FILES), ("start-does-not-finish", "GONE", ONE, ["gyre"]),
    ("no-flush-of-parts", "KEPT", ONE, ALL), ("no-flush-of-removals", "GONE", ONE, ALL), ("no-flush-of-removals", "KEPT", TWO, ALL),
    ("flush-at-start-only failing-flush-crashes", "GONE", ONE, ALL), ("flush-at-start-only failing-flush-crashes", "KEPT", ONE, ALL),
    ("no-flush-after-failure", "GONE", ONE, FILES), ("no-flush-after-failure", "KEPT", TWO, ALL),
    ("bad failing-flush-crashes", "UP", ONE, ALL), ("bad crash-at-start", "UP", ONE, ALL), ("bad crash-on-later-file", "UP", ONE, ALL),
    ("bad files lower-file-crashes", "UP", ONE, FILES), ("bad files held-file-written-again", "UP", ONE, FILES),
    ("erasure-not-durable", "GONE", ONE, ALL), ("failed-store-goes-on", "ENDS", ONE, ["gyre"]), ("act-torn", "ENDS", ONE, ["gyre"]),
    ("note-overwritten", "GONE", ONE, ["gyre"]), ("space-by-label", "KEPT", TWO, ["gyre"]), ("side side-in-noted-space", "KEPT", ONE, ["gyre"]),
    ("space-before-seeds", "ENDS", ONE, ["gyre"]), ("note-is-a-name", "ENDS", ONE, ["gyre"]), ("ended-at-act", "GONE", ONE, ["gyre"]),
    ("failing-seed-is-gone", "KEPT", ONE, ["gyre"]), ("bad failing-act-crashes", "UP", ONE, ["gyre"]),
    ("bad note-removal-crashes", "UP", ONE, ["gyre"]),
]
OTHER = ["gyre R 3 2 bad side cut-space-before-seeds", "gyre RR 2 1 cut-space-before-seeds"]
KEPT = "GONE kept, KEPT kept, UP kept, ENDS kept"
PARTS = [
    ("1. The rule", [(c, KEPT) for c in RULE]),
    ("2. Controls: each drops or changes one clause of the rule",
     [(f"{cases[d]} {w} only:{b}", b + " broken") for w, b, cases, designs in CONTROLS for d in designs]),
    ("3. Another order in Gyre: the space of cut stores is cleared before the seeds go", [(c, KEPT) for c in OTHER]),
]
with tempfile.TemporaryDirectory() as folder:
    subprocess.run(["cc", "-O2", "-w", "-o", folder + "/search", "_erasure-space.c"], check=True)
    run = lambda c: subprocess.run([folder + "/search", *c.split()], capture_output=True, text=True).stdout
    queue = sorted((c for _, cases in PARTS for c, _ in cases), key=lambda c: ("only" in c, -len(c.split()[1])))  # long cases first
    got = dict(zip(queue, ThreadPool(4).imap(run, queue)))
    bad = 0
    for title, cases in PARTS:
        print(f"\n{title}")
        for case, want in cases:
            first, *rest = got[case].splitlines() or ["no output"]
            ok = first.startswith(want + ", ")
            bad += not ok
            print(f"{case}: {first.replace(KEPT, 'all kept')}" + ("" if ok else f" NOT AS WANTED ({want})"), *rest, sep="\n")
        counts = [int(m[1]) for c, _ in cases if (m := re.search(r"(\d+) states", got[c]))]
        print(f"{len(cases)} cases, {sum(counts)} states, the largest {max(counts)}")
    print(f"\n{bad} not as wanted")
    sys.exit(bad > 0)
