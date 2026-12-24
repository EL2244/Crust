#!/usr/bin/env python3
"""Majority Moulin: a second program, in Go, written from specs/moulin-majority.md, moulin-packed.md, moulin-signing.md and
moulin-majority-bytes.md. The files helped*.go add helped Moulin, from moulin-helped.md and moulin-helped-bytes.md.

Run: python3 check.py FILE   for a file of ../vectors or of ../../helped/vectors (elsewhere: --helped FILE). It builds the program, plays the worlds of section 12 of the file on
bytes that make FILE, and exits 0 if all lines agree. It needs Go 1.27 and no module beyond its standard library. The
refusals take about ten core-minutes, ends.txt about thirty and each other file under one, with 1.3 GB of memory for a world
(2.3 GB in helped Moulin, whose worlds are those of section 8 of its file on bytes).

The program plays all parties and the coordinator in one process, and not in constant time. Go's own ML-DSA verifier
checks each signature on a message with a context. It is independent of the sources of the crates but for keyfile.go, which
follows the crate. refuse.go and ends.go only change messages and read answers, and the tests that give the answers come from the texts.
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

WORLDS = ["vectors", "wide", "extra", "even"]
# The runs that make a file, and whether its lines are the values of a run or its messages.
FILES = {
    "messages.txt": ([("plain", w) for w in WORLDS], False),
    "messages-sealed.txt": ([("sealed", w) for w in WORLDS], False),
    "runs.txt": ([("plain", "vectors")], True),
    "sealed.txt": ([("sealed", "vectors")], True),
    "key-file.txt": ([("plain", "key file")], None),
}
HELPED = {
    "runs.txt": ([("plain", "vectors")], None),
    "sealed.txt": ([("sealed", "vectors")], None),
    "key-file.txt": ([("plain", "key file"), ("sealed", "key file")], None),
    "wide.txt": ([("plain", "wide"), ("sealed", "wide")], None),
}
# Files whose lines are played one by one.
CASES = {"refusals.txt": ("-refuse", "REFUSAL pass"), "ends.txt": ("-ends", "ENDS pass")}


def main():
    file = Path(sys.argv[-1]).resolve()
    helped = ["-helped"] if "--helped" in sys.argv or file.parents[1].name == "helped" else []
    with tempfile.TemporaryDirectory() as folder:
        program = str(Path(folder) / "reference")
        env = dict(os.environ, GOTOOLCHAIN="local", GOPROXY="off", GOFLAGS="-buildvcs=false")
        subprocess.run(["go", "build", "-o", program, "."], cwd=Path(__file__).parent, env=env, check=True)
        run = lambda *words: subprocess.run([program, "-vectors", str(file.parent), *helped, *words], capture_output=True, text=True).stdout.splitlines()
        with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
            if file.name in CASES:
                flag, good = CASES[file.name]
                cases = [line for line in file.read_text().splitlines() if " = " in line and not line.startswith("#")]
                ends = [(out or ["no answer"])[-1] for out in pool.map(lambda case: run(flag, case), cases)]
                wrong = [f"{case}: {end}" for case, end in zip(cases, ends) if not end.startswith(good)]
                count = len(cases)
            else:
                runs, values = (HELPED if helped else FILES)[file.name]
                outs = list(pool.map(lambda r: run("-form", r[0], "-world", r[1]), runs))
                wrong = [f"{r}: the run did not end" for r, out in zip(runs, outs) if not out or not out[-1].startswith("WORLD")]
                mine = lambda line: values is None or line[5:].startswith("value ") == values
                lines = [line for out in outs for line in out if line.startswith(("pass ", "FAIL ")) and mine(line)]
                wrong += [line for line in lines if line.startswith("FAIL")]
                count = len(lines)
    print(*wrong[:20], f"{count - len(wrong)} of {count} agree", sep="\n")
    return 1 if wrong or not count else 0


if __name__ == "__main__":
    sys.exit(main())
