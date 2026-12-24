"""Runs open.c on the Cortex-M4 emulator, and compares its openings with binder.py."""

import os
import random
import sys

import numpy as np

os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "../../shared/device-kit")
import kit
from binder import SETS, open_

MEAN_TRIES = [349, 1017, 985]  # from counts.out
R, RUNS = random.Random(1), 100
for s, mean_tries in zip(SETS, MEAN_TRIES):
    flags = '-O2 -DK=%d -DV=%d -DW=%d -DN=%d -DSET=\\"%d,%d,%d,%d\\"' % (*s, *s)
    elf = kit.bare(f"build/open{s.k}.elf", ["open.c"], flags)
    cycles, tries = [], []
    for _ in range(RUNS):
        P, ls, m = R.randbytes(32), R.randbytes(32), R.randbytes(32)
        run = kit.em.run(elf, kit.request(1, ls, m, aux=P))
        assert run["cnt"][1:] == [0, 32 * s.v]
        assert run["out"][: 32 * s.v] == b"".join(open_(s, P, ls, m))
        marks = dict(run["marks"])
        cycles.append(marks[99] - marks[0])
        tries.append(run["cnt"][0])
    per_try, fixed = np.polyfit(tries, cycles, 1)
    print(
        f"set {s.k}: {RUNS} openings equal the reference's;"
        f" {fixed / 1e6:.2f} million cycles and {per_try:.0f} per try,"
        f" {(fixed + per_try * mean_tries) / 1e6:.2f} million at {mean_tries} tries;"
        f" flash {run['flash']} bytes, RAM {run['ram'] + run['stack']} bytes"
    )
