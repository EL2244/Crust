#!/usr/bin/env python3
"""Rime: at which reply a host may take back the raise of its count of runs.
Run: python3 rime-count-taken-back.py      (it imports code/rime/reference)

Two honest parties at 2 of 2, a cap of four runs on one description, and 64 starts. The coordinator reads the key from the
entries of round 4. If the hash of the key does not begin with four zero bits, it cuts the last byte of each reply 4, so
that (V2) fails. A host raises its count before reply 1, and takes the raise back if (V2) fails at reply 1 alone, or at
any reply."""
from multiprocessing import Pool

from _rime_play import *


def play(job):
    anywhere, n = job
    seeds, count = {i: fresh(f"back/{n}/{i}") for i in (1, 2)}, 0
    d = keygen.describe(suites.params(suites.suite_of(1), 2, 2), b"runs", [keygen.identity(s)[0] for s in seeds.values()])
    for run in range(64):
        if count == 4:
            return False, run
        ps, co = {i: keygen.Party(s, d, fresh(f"back/{n}/{i}/{run}")) for i, s in seeds.items()}, keygen.Coordinator(d)
        ms, count = {i: p.message() for i, p in ps.items()}, count + 1
        for k in range(1, 5):
            rs = co.replies(ms)
            cut = k == 4 and core.num(fips.shake256(keygen.group(co.d, co.views[4], co.public).pk).read(1)) % 16 != 0
            try:
                ms = {i: p.step(rs[i][:-1] if cut else rs[i]) for i, p in ps.items()}
            except Abort:
                count -= cut and anywhere
                break
        else:
            return bool(co.recovery_data(ms)), run + 1
    return False, 64


if __name__ == "__main__":
    print("the raise is taken back | plays of 12 that end on a key with four chosen bits | most runs that showed a key")
    with Pool(6) as pool:
        for anywhere, words in ((True, "at (V2) of any reply"), (False, "control, at (V2) of reply 1 alone")):
            got = pool.map(play, [(anywhere, n) for n in range(12)], 1)
            print(words, "|", sum(g[0] for g in got), "|", max(g[1] for g in got))
