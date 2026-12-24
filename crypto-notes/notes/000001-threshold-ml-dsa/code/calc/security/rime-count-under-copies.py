#!/usr/bin/env python3
"""Rime: what keeps the count of runs when runs can be copied (Theorem 5').
Run: python3 rime-count-under-copies.py      (it imports code/rime/reference)

Bound sessions at 2 of 2. Party 2 and the coordinator are corrupt. The host of party 1 has a cap of four runs and a store that
lies outside the image of the machine. A candidate is a run on new bytes that is not copied before it signs in round 2. The
adversary wants a key whose hash begins with four zero bits, certified by a run that is never copied, and ends each candidate
that shows another key. Between candidates it makes one move to lower the count:
  resume: it resumes a run that it saved between the raise and the test (V2) of reply 1, on a reply that is cut short;
  again:  it serves the bytes of the last candidate again, and gives this run a reply that is cut short."""
import copy
from multiprocessing import Pool

from _rime_play import *

CAP, STARTS = 4, 64


class Store:
    def __init__(self, kind): self.kind, self.n, self.ids = kind, 0, set()

    def raised(self, name):
        """Tests the cap and raises, in one act. Gives what the act keeps in memory."""
        if "set" in self.kind and name in self.ids:
            return False
        core.require((len(self.ids) if "set" in self.kind else self.n) < CAP, "cap")
        self.n += 1
        self.ids.add(name)
        return True

    def back(self, name, inserted):
        if self.kind == "counter":
            self.n -= 1
        if self.kind == "set" and inserted or self.kind == "set, any act removes":
            self.ids.discard(name)


def first_reply(store, run, reply, inserted=None):
    """The host's act at reply 1, from the raise on or from a copy that was saved after it."""
    name = run.mine[0][:32]
    if store.kind == "counter, tested first":  # (V2) reads public bytes, so the host tests it and never lowers the count
        probe = copy.copy(run)
        probe.views, probe.entries, probe.message = list(run.views), dict(run.entries), lambda: b""
        probe.step(reply)
    inserted = store.raised(name) if inserted is None else inserted
    try:
        return run.step(reply)
    except Abort:
        store.back(name, inserted)
        raise


def play(job):
    kind, move, n = job
    seeds, store, signed = {i: fresh(f"keep/{n}/{i}") for i in (1, 2)}, Store(kind), 0
    d = keygen.describe(suites.params(suites.suite_of(129), 2, 2), b"runs", [keygen.identity(s)[0] for s in seeds.values()])

    def begin(label):
        ps, co = {i: keygen.Party(s, d, fresh(f"keep/{n}/{i}/{label}")) for i, s in seeds.items()}, keygen.Coordinator(d)
        return ps, co, co.replies({i: p.message() for i, p in ps.items()})

    def spoil(run, reply, inserted=None):
        try:
            first_reply(store, run, reply[:-1], inserted)
        except Abort:
            pass

    if move == "resume" and kind != "counter, tested first":
        ps, _, rs = begin("saved")
        saved = ps[1], rs[1], store.raised(ps[1].mine[0][:32])
        spoil(copy.deepcopy(saved[0]), *saved[1:])
    for label in range(STARTS):
        ps, co, rs = begin(label)
        if move == "false replies":
            spoil(ps[1], rs[1])
            continue
        try:
            ms = {1: first_reply(store, ps[1], rs[1]), 2: ps[2].step(rs[2])}
        except Abort:
            return False, signed
        signed += 1
        try:
            for k in (2, 3, 4):
                rs = co.replies(ms)
                core.require(k < 4 or core.num(fips.shake256(keygen.group(co.d, co.views[4], co.public).pk).read(1)) % 16 == 0, "cut")
                ms = {i: p.step(rs[i]) for i, p in ps.items()}
            return bool(co.recovery_data(ms)), signed
        except Abort:
            pass
        if move == "resume" and kind != "counter, tested first":
            spoil(copy.deepcopy(saved[0]), *saved[1:])
        if move == "again":
            ps, _, rs = begin(label)
            spoil(ps[1], rs[1])
    return (len(store.ids) if "set" in kind else store.n) < CAP if move == "false replies" else False, signed


if __name__ == "__main__":
    kinds = ("counter", "set", "set, any act removes", "counter, never lowered", "counter, tested first")
    print("the keeper | the move | plays of 12 that end on a key with four chosen bits | most candidates that signed")
    with Pool(6) as pool:
        for kind in kinds:
            for move in ("none", "resume", "again"):
                got = pool.map(play, [(kind, move, n) for n in range(12)], 1)
                print(kind, "|", move, "|", sum(g[0] for g in got), "|", max(g[1] for g in got), flush=True)
        print("\nprogress: room is left under the cap after 64 starts that get a false reply 1")
        for kind, got in zip(kinds, pool.map(play, [(kind, "false replies", 0) for kind in kinds], 1)):
            print(kind, "|", got[0])
