#!/usr/bin/env python3
"""Rime with keys from seeds: a committee that the adversary holds publishes the gid of a protected key and asks for a repair.
Run: python3 second-committees-rime-repair.py      (it imports code/rime/reference)

One machine stands, on two seeds, at place 2 of a protected 3 of 5 (parties 4 and 5 corrupt) and at place 2 of a second
committee in the same suite, whose other places the adversary holds. The owner of place 1 of the second committee
confirms a device of its own, over a channel that authenticates it. The owner of place 1 of the protected key asks nothing."""
from _rime_play import *

key, other = born(11, 3, 5), born(11, 3, 5, label="second")
g, P, IDS = key.g, key.P, keygen.seed_ids(key.g)
assert g.d.pid != other.g.d.pid


class Host:
    """The machine's two processes, found by gid, and its record of the name that each group has published."""

    def __init__(self, rule):
        self.rule, self.published, self.words = rule, {}, set()
        self.proc = {k.g.gid: (k.seeds[2], k.shares[2]) for k in (key, other)}

    def pid_of(self, gid): return self.proc[gid][1].g.d.pid

    def take(self, pid, gid):
        if self.rule != "records a name only after Recover under its description" or self.pid_of(gid) == pid:
            self.published[pid] = gid

    def confirm(self, pid, p, ek):
        """The owner of place p of the description pid confirms ek. The host takes gid from its own record."""
        self.words.add((pid, self.published[pid], p, ek))

    def help(self, gid, p, ek):
        seed, share = self.proc[gid]
        pid = self.pid_of(gid)
        named = lambda w: w[0] == pid or self.rule != "compares the description of the confirmation"
        admits = lambda gid, p, ek: self.published[pid] == gid and any(w[1:] == (gid, p, ek) and named(w) for w in self.words)
        try:
            return repair.assist(seed, share, p, ek, admits)
        except Abort:
            return b""


def play(rule, asker):
    h = Host(rule)
    h.take(g.d.pid, g.gid), h.take(other.g.d.pid, other.g.gid), h.take(other.g.d.pid, g.gid)
    ek, dk = repair.device_keys(fresh("device"), g.gid, 1)
    h.confirm(asker, 1, ek)
    m = h.help(g.gid, 1, ek)
    seeds = {U: x for i in (4, 5) for U, x in key.shares[i].seeds.items()}
    if m:
        x = repair.wrap(fips.kem_decaps(dk, m[2:1570]), g.gid, 2, 1, m[2:1570], m[1570:])
        seeds |= dict(zip(core.common(P, 2, 1), split(x, 32)))
    return bool(m), signs_alone(g, sum(core.piece(P, x, g.sid, U)[:P.n1] for U, x in seeds.items()))


for rule in ("takes gid from its record of the published name", "records a name only after Recover under its description",
             "compares the description of the confirmation"):
    (sent, won), (honest, _) = play(rule, other.g.d.pid), play(rule, g.d.pid)
    print(f"a host that {rule}: a message leaves: {sent}; the adversary signs alone under the protected key: {won}; "
          f"control, the true owner is helped: {honest}")
