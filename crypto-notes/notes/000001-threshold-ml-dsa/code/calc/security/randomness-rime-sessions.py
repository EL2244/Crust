#!/usr/bin/env python3
"""Repeated bytes, snapshots, copies and races in sessions of Rime, with the advice of section 10 of specs/rime.md.
Run: python3 randomness-rime-sessions.py      (it imports code/rime/reference; about five minutes on four cores)

Parties run the reference at ML-DSA-65's sizes, in suite 1 unless a line says otherwise. A host holds one state for each
handle, as the reference does, unless a line says that it files states by handle and step. Links are ideal. In case A
party 1 is hit, and the coordinator and the other T - 1 signers are corrupt. The adversary reads messages and the shares of corrupt
parties. "Key" means that it signed a message that nobody approved, for the verifier of the package cryptography."""
from math import log, sqrt
from statistics import median

from _rime_hosts import *


def case_a(event, seed, options):
    """Two sessions, on two messages. The event strikes party 1 between them or inside the first one."""
    options = dict(options)
    key = born(options.pop("byte", 1), options.pop("T", 2), options.pop("N", 3), seed)
    S = tuple(range(1, key.P.T + 1))
    source = Source(seed, options.pop("generator", False), options.pop("period", 0))
    p, other_salt = processes(key, S, seed, source=source, **options), bytes([event == "restart, another salt"]) * 32
    hit, C = p[1], S[1:]
    handles = {i: x.offer() for i, x in p.items()}
    early = {i: x.snapshot() for i, x in p.items()}
    one = committed(p, handles)
    late = {i: x.snapshot() for i, x in p.items()}
    first = revealed(p, one, b"one")
    a = bare(key, C, first, 1, answered(p, first, [1]))
    if event == "snapshot after Commit":
        for i in S:
            p[i].restore(late[i])
        two = one
    elif event == "snapshot of an offer":
        for i in S:
            p[i].restore(early[i])
        two = committed(p, handles)
    elif event == "snapshot of an idle process":  # It has answered, and it holds the next handle alone.
        assert list(hit.x.states) == [one.after[1]]
        idle = {i: x.snapshot() for i, x in p.items()}
        again = revealed(p, committed(p, one.after), b"one")
        a = bare(key, C, again, 1, answered(p, again, [1]))
        for i in S:
            p[i].restore(idle[i])
        two = committed(p, one.after)
    elif event.startswith("restart"):
        hit.restart()
        for i in C:
            p[i].restore(early[i])
        two = committed(p, handles | {1: hit.offer()}, other_salt)
    else:  # No event. The sessions follow one another on the next handles, and the source may run in a cycle.
        two = committed(p, one.after)
        for _ in range(source.period - 1):
            two = committed(p, two.after)
    second = revealed(p, two, b"two")
    return forges(key, rest(key, C, S), a, bare(key, C, second, 1, answered(p, second, [1])))


class Late(Keeps):
    """Reveal finds its state and leaves it in the table until the end of the step replaces it, so that taking it is not one act."""

    def take(self, r, step):
        s = super().take(r, step)
        if step == sign.REVEAL:
            self.states[s.hd] = s
        return copy.copy(s)


def race(atomic, seed):
    """Case A with no copy. A Reveal on the second message waits for the application. Meanwhile a Reveal on the first
    message and its Sign run on the same handle."""
    key, S, got = born(1, 2, 3, seed), (1, 2), {}
    p = processes(key, S, seed, kind=Keeps if atomic else Late)
    co = committed(p)
    kept, approves = p[2].snapshot(), p[1].approves

    def meanwhile(*ask):
        p[1].approves = approves
        p[2].restore(kept)
        first = revealed(p, co, b"one")
        got.update(bare(key, S[1:], first, 1, answered(p, first, [1])))
        p[2].restore(kept)
        return approves(*ask)

    p[1].approves = meanwhile
    second = revealed(p, co, b"two")
    return forges(key, rest(key, S[1:], S), got, bare(key, S[1:], second, 1, answered(p, second, [1])))


def after_reveal(byte, seed):
    """Copies of party 1 from after Reveal (suite 1), or from after the accept bits (suite 2)."""
    key, S = (born(1, 2, 3, seed), (1, 2)) if byte == 1 else (born(2, 3, 5, seed), (1, 2, 3))
    p = processes(key, S, seed)
    co = revealed(p, committed(p), b"one")
    if byte == 1:
        kept, replies = p[1].snapshot(), set()
        for _ in range(3):
            p[1].restore(kept)
            replies.add(p[1].sign(co.asks[1]))
        p[1].restore(kept)
        other = outcome(p[1].sign, co.asks[1][:-48] + fresh("another seed", 48))
        return f"three copies send {len(replies)} string, and with another seed listed: {other}"
    flags = np.flatnonzero(core.unpack(p[1].sign(co.asks[1]), 1))
    kept, sent = p[1].snapshot(), {}
    def ask(part): return p[1].respond(co.m[1].hd + core.pack(np.isin(np.arange(key.P.K), part), 1))
    for at in range(0, len(flags), 2):
        p[1].restore(kept)
        for k, x in zip(flags[at:at + 4], split(ask(flags[at:at + 4]), 3680)):
            sent.setdefault(int(k), set()).add(x)
    again = outcome(ask, flags[:1])
    p[1].restore(kept)
    return (f"{len(flags)} flags, copies answer {len(sent)} attempts, with {max(map(len, sent.values()))} string for each; "
            f"with no copy a second request is {again}, and one for five is {outcome(ask, flags[:5])}")


class Weak:
    """Its bytes follow from h uniform bits."""

    def __init__(self, name, h): self.name, self.h, self.at = name, h, 0

    def __call__(self, size):
        self.at += 1
        return fresh(core.num(fresh(f"{self.name}/{self.at}", 48)) % 2**self.h, size)


def meet(x, y, most):
    """Asks both processes for offers in turn, and keeps them open until one handle has come from both."""
    seen = set(), set()
    for n in range(1, most + 1):
        for own, other, process in ((*seen, x), (*seen[::-1], y)):
            hd = process.offer()
            if hd in other:
                return n, hd
            own.add(hd)
    return most, None


def weak_count(h, trial):
    share = born(1, 2, 3, "a").shares[1]
    return meet(Process(share, Weak(f"x/{trial}", h)), Process(share, Weak(f"y/{trial}", h)), 2**(h // 2 + 3))[0]


def weak(h, two_tables, seed):
    """Case A. Party 1 runs two processes, or one process with one state for each handle, on a source of h bits."""
    key, S = born(1, 2, 3, seed), (1, 2)
    x, cheat = Process(key.shares[1], Weak(f"{seed}/x", h)), Process(key.shares[2], Source(seed))
    y = Process(key.shares[1], Weak(f"{seed}/y", h))
    y.x.states = y.x.states if two_tables else x.x.states
    hd, seen = meet(x, y, 2**19)[1], []
    if hd is None:
        return "no handle twice in 2 * 2^19 offers"
    for process, message in ((x, b"one"), (y, b"two")):
        p = {1: process, 2: cheat}
        co = revealed(p, committed(p, {1: hd, 2: cheat.offer()}), message)
        seen.append(bare(key, S[1:], co, 1, answered(p, co, [1])))
    return forges(key, rest(key, S[1:], S), *seen)


def weak_chain(h, kind, seed):
    """Case A. One process. The coordinator asks for one Commit after another, with one salt and no approval, and keeps
    the states open until the next handle is one whose state waits for Reveal."""
    key, S = born(1, 2, 3, seed), (1, 2)
    p, waiting, seen = {1: Process(key.shares[1], Weak(seed, h), kind=kind), 2: Process(key.shares[2], Source(seed))}, {}, []
    hd = p[1].offer()
    while hd not in waiting:
        waiting[hd] = p[1].commit(hd + bytes(32))
        hd = waiting[hd][-64:]
    for message in (b"one", b"two"):
        co = sign.Session(key.g, {1: hd, 2: p[2].offer()})
        asks = co.commit_requests(dict.fromkeys(S, bytes(32)))
        co.take_commitments({1: p[1].commit(asks[1]) if seen else waiting[hd], 2: p[2].commit(asks[2])})
        co = revealed(p, co, message)
        seen.append(bare(key, S[1:], co, 1, answered(p, co, [1])))
    return f"{len(waiting)} Commits, " + ("key" if forges(key, rest(key, S[1:], S), *seen) else "no key")


def weak_sessions(h, how, seed):
    """Case A. One process. The coordinator runs whole sessions on one approved message, with one salt, until a handle
    returns on which party 1 has answered. Or it runs one session and then asks for offers until its handle returns."""
    key, S = born(1, 2, 3, seed), (1, 2)
    p, seen = {1: Process(key.shares[1], Weak(seed, h)), 2: Process(key.shares[2], Source(seed))}, {}
    for n in itertools.count(1):
        hd = p[1].offer()
        if how == "offers" and seen and hd not in seen:
            continue
        co = revealed(p, committed(p, {1: hd, 2: p[2].offer()}, fresh(n) if how == "new salts" else bytes(32)), b"one")
        answers = bare(key, S[1:], co, 1, answered(p, co, [1]))
        if hd in seen:
            return f"{n} offers, {len(seen) + 1} sessions, " + ("key" if forges(key, rest(key, S[1:], S), seen[hd], answers) else "no key")
        seen[hd] = answers


def shows(seed):
    """What repeats in the clear after a restart on the same bytes, under one salt."""
    key = born(1, 2, 3, seed)
    x, seen = Process(key.shares[1], Source(seed, generator=True)), []
    for _ in range(2):
        x.restart()
        hd = x.offer()
        seen.append((hd, x.commit(hd + bytes(32))[:64]))
    return f"handle {seen[0][0] == seen[1][0]}, commitment {seen[0][1] == seen[1][1]}"


def restored(trial, how, T=2, N=3):
    """Case B with an honest coordinator. All machines return to a snapshot from before a session and get another message.
    A reader sees the two published signatures and the public key alone."""
    key, S = born(1, T, N, "a"), tuple(range(1, T + 1))
    p = {i: Process(key.shares[i], Source(f"{trial}/{i}", generator=True)) for i in S}
    handles, table, published = {i: x.offer() for i, x in p.items()}, set(), []
    saved = {i: x.snapshot() for i, x in p.items()}
    for message in (b"one", b"two"):
        for i in S:
            p[i].restore(saved[i])
        now = handles
        for s in itertools.count():
            while how == "table" and table & set(now.values()):  # The table outlasts the restore. The coordinator asks for new offers.
                now = {i: x.offer() for i, x in p.items()}
            table |= set(now.values())
            co = sign.Session(key.g, now)
            salts = {i: fresh(f"salt/{trial}/{i}/{s}/{message * (how == 'new salts')}") for i in S}
            now = co.take_commitments({i: p[i].commit(b) for i, b in co.commit_requests(salts).items()})
            asks = co.sign_requests({i: p[i].reveal(b) for i, b in co.reveal_requests(b"", message).items()})
            if sig := co.finish({i: p[i].sign(b) for i, b in asks.items()}):
                break
        assert verifies(key.g, message, sig)
        published.append({0: (fips.sample_in_ball(65, sig[:48]), (2**19 - core.unpack(sig[48:3248], 20)) % q)})
    return forges(key, 0, *published)


if __name__ == "__main__":
    rows = [("a restart on the same bytes, same salt", "restart", {"generator": True}),
            ("the same at 3 of 5", "restart", {"generator": True, "T": 3, "N": 5}),
            ("control: a restart on the same bytes, another salt", "restart, another salt", {"generator": True}),
            ("control: a restart on a sound source", "restart", {}),
            ("a restart on the same bytes, with a true clock in each draw", "restart", {"generator": True, "clock": "draws"}),
            ("a restart on the same bytes, with a true clock in the salt", "restart", {"generator": True, "clock": "salt"}),
            ("a restart on the same bytes, in bound sessions", "restart", {"generator": True, "byte": 129}),
            ("a snapshot after Commit", "snapshot after Commit", {}),
            ("the same at 3 of 5", "snapshot after Commit", {"T": 3, "N": 5}),
            ("a snapshot after Commit, with the hedge", "snapshot after Commit", {"hedge": True}),
            ("a snapshot after Commit, with a true clock in the salt", "snapshot after Commit", {"clock": "salt"}),
            ("a snapshot of an offer, sound source", "snapshot of an offer", {}),
            ("a snapshot of an offer, with the test on a stuck source", "snapshot of an offer", {"guard": True}),
            ("a snapshot of an offer, with the hedge", "snapshot of an offer", {"hedge": True}),
            ("a snapshot of an offer and of a generator, with the hedge", "snapshot of an offer", {"hedge": True, "generator": True}),
            ("a snapshot of an offer, with a true clock in each draw", "snapshot of an offer", {"clock": "draws"}),
            ("a snapshot of an offer, with a true clock in the salt", "snapshot of an offer", {"clock": "salt"}),
            ("a snapshot of an idle process, sound source", "snapshot of an idle process", {}),
            ("a snapshot of an idle process, with the hedge", "snapshot of an idle process", {"hedge": True}),
            ("a snapshot of an idle process, in bound sessions", "snapshot of an idle process", {"byte": 129}),
            ("a snapshot of an idle process and of a generator, in bound sessions", "snapshot of an idle process", {"byte": 129, "generator": True}),
            ("a snapshot after Commit in bound sessions", "snapshot after Commit", {"byte": 129}),
            ("a stuck source, states filed by handle and step", "none", {"period": 1, "kind": BySteps}),
            ("the same with the test on a stuck source", "none", {"period": 1, "kind": BySteps, "guard": True}),
            ("a stuck source, one state for each handle, so the next offer replaces the state", "none", {"period": 1}),
            ("a cycle of two values, with the test on a stuck source", "none", {"period": 2, "guard": True}),
            ("control: no event", "none", {})]
    results = each([(case_a, event, seed, options) for _, event, options in rows for seed in "abc"])
    print("Case A, 2 of 3 unless said, three keys a line.")
    for n, (words, _, _) in enumerate(rows):
        print(f"{words}: {tally(results[3 * n:3 * n + 3])}")
    print("equal in the clear after a restart on the same bytes, under one salt:", outcome(shows, "a"))

    print("\nTwo Reveals race on one state, case A.")
    results = each([(race, atomic, seed) for atomic in (False, True) for seed in "abc"])
    print("the state stays in the table until the end of the step:", tally(results[:3]))
    print("control, it is taken in one act:", tally(results[3:]))

    print("\nCopies from after Reveal.")
    for words, r in zip(2 * ["suite 1, 2 of 3"] + 2 * ["suite 2, 3 of 5"], each([(after_reveal, byte, seed) for byte in (1, 2) for seed in "ab"])):
        print(f"{words}: {r}")

    print("\nA source of h bits. Offers asked of each of two processes until a handle has come from both, median of 60 trials.")
    for h in (16, 24, 32):
        m = median(each([(weak_count, h, trial) for trial in range(60)]))
        print(f"h = {h}: {m:.0f}, by the rule sqrt(ln 2) 2^(h/2): {sqrt(log(2)) * 2**(h // 2):.0f}")
    jobs = [(weak, h, two, seed) for h, two in ((16, True), (24, True), (32, True), (24, False), (384, True)) for seed in "ab"]
    results = each(jobs)
    for n, words in enumerate(("h = 16, two processes, then two sessions", "h = 24, the same", "h = 32, the same", "h = 24, one process, so both offers are one state", "control, h = 384")):
        print(f"{words}: {tally(results[2 * n:2 * n + 2])}")
    for h, kind, words in ((12, BySteps, "states filed by handle and step"), (16, BySteps, "the same"), (12, Keeps, "one state for each handle")):
        print(f"h = {h}, one process, Commits kept open, {words}:", "; ".join(each([(weak_chain, h, kind, seed) for seed in "abcd"])))
    for h, how, words in ((8, "", "whole sessions"), (10, "", "whole sessions"), (8, "new salts", "control, whole sessions on new salts"),
                          (12, "offers", "offers after one session"), (16, "offers", "offers after one session")):
        print(f"h = {h}, one process, one state for each handle, {words}:", "; ".join(each([(weak_sessions, h, how, seed) for seed in "abcd"])))

    print("\nAll machines restored, with an honest coordinator, at 2 of 3. A reader of the two published signatures.")
    results = each([(restored, trial, "same") for trial in range(60)])
    print("salts return with the snapshot:", tally(sorted(results, reverse=True)))
    for how, words in (("table", "the trials that gave the key, with a table of handles at the coordinator"), ("new salts", "control, the same trials with new salts")):
        print(f"{words}:", tally(each([(restored, trial, how) for trial, won in enumerate(results) if won])))
