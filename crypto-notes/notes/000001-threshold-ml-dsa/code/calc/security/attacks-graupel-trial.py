"""Graupel: four failures of the lock that tests do not see, or seldom see.

Run: python3 attacks-graupel-trial.py   (about a minute)
The trial is that of Table A in proofs/graupel-variants.md, for N = T = 3, on the rows, shares, noise and pads of
_graupel.py on the whole ring. Its coin is a fresh string, and its marks are left out. Each party tests the list that it
gets and stores its hash, which enters bid, the one value that reads sid. After a trial that passes, the coordinator
alone runs batches, where a response counts as read if the true test rejects the attempt and it equals y + c s1.
"""
from multiprocessing import Pool

from _graupel_lock import *

S = [1, 2, 3]


def matrices(sid):
    return [(uniform(G("trial", sid, j), P, 1024) - 384).reshape(1, 4, 256) for j in range(5)]


def entry(p, sid):
    """The 120 values of party p: noisy shares of 24 values of B g_j / P for each j, under a pad."""
    R, p.b = p.R, dict(S=S, fresh=p.source(48))
    d = R.digits(constant(R, P**3))
    cts = [R.switch(j, d, p.loaded.rows["lock"]) for j in range(5)]
    src = Hash("trial-halves", *[pack_q(R.co(c[1])) for c in cts])
    y = np.concatenate([crt(lock_map(R, [p.share(c)], [B], 24)) for c, B in zip(cts, matrices(sid))])
    return (noisy(p.draw("trial", 0, sid, src), "lock", y) + p.pad("pad-trial", sid, 0, src, LOCK_MOD, 120)) % LOCK_MOD


def large(total):
    """Two or more sums of each group lie over 400 from zero."""
    return bool(((np.abs(centred(total, LOCK_MOD)) > 400).reshape(5, 24).sum(axis=1) >= 2).all())


class Stored:
    """The evaluator of a party that has stored the hash of a list."""

    def __init__(self, ev, stored):
        self.ev, self.stored = ev, stored

    def evaluate(self, name):
        B = self.ev.evaluate(name)
        return dict(B, hash=Hash("tried", self.stored, B["hash"]))

    def __getattr__(self, name):
        return getattr(self.ev, name)


def split_views(deal, parties):
    """Parties hold unequal values of bid. The coordinator names to each its own. Gives the check that stops the session."""
    co = Coordinator(deal.group)
    three = prepare(co, parties)[2]
    co.request(range(7), b"", b"later")
    try:
        each(parties, "R2", co.after_R1({i: p.R1(three[i][:64] + bytes(range(7)), b"", b"later") for i, p in parties.items()}))
    except Refuse as stop:
        return str(stop)


def trial(case):
    def alter(secret):
        secret["g"][4] *= case in ("sound", "leaked")
    deal, sid, rng = lean(Deal(3, 3, "trial", alter=alter)), seed("coin of the trial", 64), np.random.default_rng(1)
    parties = {i: deal.party(i) for i in S}
    entries = {i: entry(p, sid) for i, p in parties.items()}
    if case == "cheater":  # party 3 adds the term of a secret of its own
        own = rng.integers(0, 2, 960) - rng.integers(0, 2, 960)
        entries[3][96:] = (entries[3][96:] + np.rint(term(lock_rows(matrices(sid)[4], 60, 24), own, 4, 0)).astype(np.int64)) % LOCK_MOD
    lists = {i: dict(entries) for i in S}
    if case in ("altered", "unhashed"):  # each party finds its own entry, and a made-up one at the next place
        for i in S:
            lists[i][i % 3 + 1] = rng.integers(0, LOCK_MOD, 120)
    if case == "common":  # all get one list, with a made-up entry at the first place
        lists = dict.fromkeys(S, {**entries, 1: rng.integers(0, LOCK_MOD, 120)})
    if case == "summed":  # parties read a sum alone, and the coordinator makes it up
        lists = dict.fromkeys(S, {0: rng.integers(0, LOCK_MOD, 120)})
    for i, p in parties.items():
        if case != "summed" and (lists[i][i] != entries[i]).any() or not large(sum(lists[i].values())):
            return False, (0, 0), None
        if case != "unhashed":
            p.loaded = copy.copy(deal.loaded)
            p.loaded.ev = Stored(deal.loaded.ev, Hash("trial-list", sid, *[pack(x, LOCK_MOD) for x in lists[i].values()]))
    if case == "altered":
        return True, (0, 0), split_views(deal, parties)
    return True, later_sessions(deal, parties, {4: deal.secret["g"][4]} if case == "leaked" else {}, lambda v: v), None


class Faulty(Build):
    """A build that loses the term of g_0 when the top digit of v' is among the listed ones."""

    def __init__(self, digits):
        self.digits, self.name = digits, EXACT.name  # its products are the exact ones

    def matrices(self, bid, j, tilde, v, signers, hashed=True):
        B = super().matrices(bid, j, tilde, v, signers, hashed)
        return [0 * B[0]] + B[1:] if digit(v, 3) in self.digits else B


def known_answers(build):
    """60 starts, each with 25 uniform values of v' on a table of six components with public secrets. A start passes if
    LockShare gives the answers of an exact build."""
    deal, rng = Deal(2, 2, "known answers", 6), np.random.default_rng(2)
    parties, co = {i: deal.party(i) for i in (1, 2)}, Coordinator(deal.group)
    prepare(co, parties)
    run_to_R3(co, parties, [0], b"test")
    tested = parties[1].clone()
    tested.build = build
    equal = lambda v: (tested.lock_value(0, v)[0] == parties[1].lock_value(0, v)[0]).all()
    return sum(all(equal(int(v)) for v in rng.integers(0, P4, 25)) for _ in range(60))


def aimed(build):
    """The coordinator reports the top digit 7."""
    deal = lean(Deal(3, 3, "trial"))
    return later_sessions(deal, {i: deal.party(i, build=build) for i in S}, {}, lambda v: with_digits(v, d3=7), 3, build=build)


def call(job):
    return job[0](job[1])


if __name__ == "__main__":
    cases = {"sound": "sound secrets", "empty": "g_4 is empty, all are honest, true lists",
             "altered": "g_4 is empty, all are honest, three lists with a made-up entry",
             "common": "g_4 is empty, all are honest, one list with a made-up entry", "leaked": "g_4 has leaked",
             "summed": "g_4 is empty, and parties read only a sum", "cheater": "g_4 is empty, beside one cheater",
             "unhashed": "g_4 is empty, lists with a made-up entry, and no stored hash"}
    with Pool(4) as pool:
        out = pool.map(call, [(known_answers, Faulty([7])), (known_answers, Faulty(range(P))), (aimed, Faulty([7])), (aimed, EXACT)]
                       + [(trial, x) for x in cases], 1)
    for (case, text), (passed, (rejected, read), stop) in zip(cases.items(), out[4:]):
        then = f"the next session stops at {stop}" if stop else f"{read} of {rejected} rejected responses read"
        control = case in ("sound", "empty", "altered", "common")
        report("control" if control else "play", f"{text}: the trial {'passes, then ' + then if passed else 'refuses'}",
               (read > 0 or passed and not (rejected or stop)) if control else read == rejected > 0)
    assert out[4][0] and not out[5][0] and out[6][0] and not out[7][0]
    report("play", f"all builds have a fault at one top digit: {out[0]} of 60 starts pass 25 known answers, for 60 (1 - 1/P)^25 = "
           f"{60 * (1 - 1 / P)**25:.0f}, and reports with this digit read {out[2][1]} of {out[2][0]} rejected responses", out[0] >= 54 and out[2][1] > 0)
    report("control", f"a fault at each top digit: {out[1]} of 60 starts pass", out[1] > 0)
    report("control", f"exact builds, reports with this digit: {out[3][1]} of {out[3][0]} rejected responses read", out[3][1] > 0)
