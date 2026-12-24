#!/usr/bin/env python3
r"""planted_faults.py TEST: plants each fault of planted_faults.tsv in a copy of node/, and expects TEST to fail on it.
Each command first runs with nothing planted, in a build of the same kind, and must pass.

Run in the build directory, by tests.sh. A row has the test with its arguments, a file, a text that occurs once in
that file and the text put in its place, with \n for a new line. JOBS sets the number of faults tried at a time.
"""

import os
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
test = sys.argv[1]
rows = [line.rstrip("\n").split("\t") for line in open(os.path.join(HERE, "planted_faults.tsv"))]
rows = [[x.replace("\\n", "\n") if r[1] != "field_asm.h" else x for x in r] for r in rows if r[0].split()[0] == test]
FLAGS = "-O2 -march=native -DFASTMUL -w -fno-strict-aliasing -Inode"
LIBRARIES = "../slot-kem/target/release/libslot_kem.a -lcrypto -lgmpxx -lgmp -lpthread -ldl"


def caught(numbered):
    n, (command, name, old, new) = numbered
    work = f"fault_{test}_{n}"
    shutil.rmtree(work, ignore_errors=True)
    shutil.copytree("node", work + "/node")
    path = f"{work}/node/{name}"
    text = open(path).read()
    assert old == new or text.count(old) == 1, f"fault {n}: the text occurs {text.count(old)} times in {name}"
    open(path, "w").write(text.replace(old, new))
    steps = []
    for k in ("kernels", "mask_kernels"):
        changed = name in (k + ".cpp", "field_asm.h")
        steps.append(f"clang++ {FLAGS} -c node/{k}.cpp" if changed else f"cp ../{k}.o .")
    same = name.endswith(".cpp")  # the test's own object does not change
    steps.append(f"cp ../{test}.o ." if same else f"g++ -std=gnu++17 {FLAGS} -DREAL -c {HERE}/{test}.cpp")
    steps.append(f"g++ {test}.o kernels.o mask_kernels.o {LIBRARIES} -o {test}")
    subprocess.run(" && ".join(steps), shell=True, cwd=work, check=True)
    run = subprocess.run("./" + command, shell=True, cwd=work, capture_output=True, timeout=3600)
    shutil.rmtree(work)
    return run.returncode != 0


subprocess.run(f"g++ -std=gnu++17 {FLAGS} -DREAL -c {HERE}/{test}.cpp", shell=True, check=True)
with ThreadPoolExecutor(int(os.environ.get("JOBS", 4))) as pool:
    controls = [(command, name, "", "") for command, name in sorted({(r[0], r[1]) for r in rows})]
    if any(pool.map(caught, enumerate(controls, 100))):
        sys.exit("a run with nothing planted fails")
    results = list(pool.map(caught, enumerate(rows, 1)))
print(f"{len(controls)} runs with nothing planted pass")
for n, ok in enumerate(results, 1):
    if not ok:
        print(f"missed: planted fault {n}")
print(f"{sum(results)} of {len(results)} planted faults are caught")
sys.exit(not all(results))
