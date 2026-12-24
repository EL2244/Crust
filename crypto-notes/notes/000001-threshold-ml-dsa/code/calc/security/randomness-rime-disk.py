#!/usr/bin/env python3
"""The store of a host in Rime: a restored disk, replies that are computed again, counts and approvals.
Run: python3 randomness-rime-disk.py      (it imports code/rime/reference; about a minute)

Signers run the reference of suite 1 at 2 of 3, behind a host that keeps words, counts, the published gid and stored
replies as Table C in proofs/rime.md asks, for one requester. Each rule of the host has a name, and a line drops the
rules that it names. The coordinator lies, and where a line says so party 3 is corrupt. A restore
is an event: the disk returns to an earlier copy, and the process starts again on a sound source of fresh bytes."""
import copy

from _rime_play import *

A, B = born(1, 2, 3, run=0), born(1, 2, 3, run=1)      # two keys on one description


class Host:
    """Rules: lasting (counts, uses of words and the published gid lie in a store that no restore sets back), memory (no
    state of a session goes to disk), once (a reply to Commit is never computed again), hedge (seed and fresh bytes enter the
    salt, which section 10 of the specification advises), at bind (a session counts when it binds, signed or not) and gid (words
    are filed by gid)."""

    def __init__(self, i, drop, sessions=99, runs=99):
        self.i, self.drop, self.draws = i, drop, 0
        self.caps = dict(sessions=sessions, runs=runs)
        self.marks, self.disk = dict(gid=A.g.gid, sessions=0, runs=0, used={}), dict(words={}, replies={}, states={})
        self.start()

    def start(self):
        self.signers = {k.g.gid: sign.Signer(keygen.recover(k.seeds[self.i], k.description, k.data)) for k in (A, B)}
        for gid, states in self.disk["states"].items():
            self.signers[gid].states = copy.deepcopy(states)

    def snapshot(self): return copy.deepcopy((self.marks, self.disk))

    def restore(self, old):
        marks, self.disk = copy.deepcopy(old)
        if "lasting" in self.drop:
            self.marks = marks
        self.start()

    def fresh(self, size):
        self.draws += 1
        return fresh(f"host/{self.i}/{self.draws}", size)

    def filed(self, gid, S, ctx, message): return (gid if "gid" not in self.drop else A.g.d.name, S, ctx, message)

    def say(self, gid, S, message, uses=1):
        word = self.filed(gid, S, b"", message)
        self.disk["words"][word] = self.disk["words"].get(word, 0) + uses

    def approves(self, *asked):
        word, marks = self.filed(*asked), self.marks
        if asked[0] != marks["gid"] or marks["used"].get(word, 0) >= self.disk["words"].get(word, 0) or marks["sessions"] >= self.caps["sessions"]:
            return False
        marks["used"][word] = marks["used"].get(word, 0) + 1
        marks["sessions"] += "at bind" not in self.drop
        return True

    def reported(self, signed): self.marks["sessions"] += signed and "at bind" in self.drop

    def ask(self, gid, step, request=b""):
        signer, at = self.signers[gid], (gid, step, request)
        waits = getattr(signer.states.get(request[:64]), "step", 0) == honest.STEPS[step]
        if step != "offer" and not waits and at in self.disk["replies"]:
            if "once" not in self.drop or step != "commit":
                return self.disk["replies"][at]
            signer.keep(Record(hd=request[:64]), sign.COMMIT)      # An offer holds its handle alone, so the request is enough to run Commit again.
        if step == "commit" and "hedge" not in self.drop:
            request = request[:64] + core.HK(b"hedge", [A.seeds[self.i], request[64:], self.fresh(32)], 32)
        reply = {"offer": lambda: signer.offer(self.fresh(48)), "commit": lambda: signer.commit(request, self.fresh(48)),
                 "reveal": lambda: signer.reveal(request, self.approves), "sign": lambda: signer.sign(request)}[step]()
        self.disk["replies"][at] = reply
        if "memory" in self.drop:
            self.disk["states"][gid] = copy.deepcopy(signer.states)
        return reply

    def enters_round_two(self):
        """A run up to the entry of round 2, beside runs of the other parties. True if the entry leaves."""
        runs = {j: keygen.Party(A.seeds[j], A.description, self.fresh(32)) for j in A.seeds}
        runs[self.i].step(keygen.Coordinator(A.description).replies({j: r.message() for j, r in runs.items()})[self.i])
        if self.marks["runs"] >= self.caps["runs"]:
            return False
        self.marks["runs"] += 1
        return True


def commit(key, hosts, handles={}, recorded={}):
    """Offer and Commit, under salts of zero. The coordinator may name a handle again, or list a reply that it has recorded."""
    co = sign.Session(key.g, {i: handles.get(i) or h.ask(key.g.gid, "offer") for i, h in hosts.items()})
    co.replies = {i: recorded.get(i) or hosts[i].ask(key.g.gid, "commit", b) for i, b in co.commit_requests(dict.fromkeys(hosts, bytes(32))).items()}
    co.take_commitments(co.replies)
    return co


def finish(key, hosts, co, message):
    """Reveal and Sign. Gives the replies to Sign, or None if a signer refuses."""
    try:
        opened = {i: hosts[i].ask(key.g.gid, "reveal", b) for i, b in co.reveal_requests(b"", message).items()}
        return {i: hosts[i].ask(key.g.gid, "sign", b) for i, b in co.sign_requests(opened).items()}
    except Abort:
        return None


def signature(key, hosts, message):
    co = commit(key, hosts)
    values = finish(key, hosts, co, message)
    sig = values and co.finish(values)
    return bool(sig) and verifies(key.g, message, sig)


def restored(what, drop):
    """Nobody is corrupt. The disks of both signers return to a copy that was made after the words were given."""
    hosts = {i: Host(i, drop, sessions=2 if what == "sessions" else 99, runs=2) for i in (1, 2)}
    for h in hosts.values():
        h.say(A.g.gid, (1, 2), b"m", 1 if what == "word" else 9)
    old, done = {i: h.snapshot() for i, h in hosts.items()}, 0
    for _ in range(2):
        if what == "key":
            done = signature(A, hosts, b"m")
            for h in hosts.values():
                h.marks["gid"] = B.g.gid      # The group publishes B in place of A.
            assert not signature(A, hosts, b"m")
        else:
            done += sum(hosts[1].enters_round_two() if what == "runs" else signature(A, hosts, b"m") for _ in range(3))
        for i, h in hosts.items():
            h.restore(old[i])
    return done


def two_answers(first, second):
    """Party 3 takes its masks off two replies of party 1. If an attempt has one nonce in both, division gives the key."""
    (a, x), (b, y) = first, second
    if not x or not y:
        return False
    own, (x, y) = {3: A.shares[3]}, (responses(A.P, x[1]), responses(A.P, y[1]))
    for k in x.keys() & y.keys():
        s = divide(unmasked(own, 1, a.S, label(a), k, x[k]) - unmasked(own, 1, b.S, label(b), k, y[k]), a.picks[k].c - b.picks[k].c)
        if s is not None and signs_alone(A.g, s + rest(A, {3}, a.S)):
            return True
    return False


def nonces(how, drop):
    """Party 3 is corrupt. Party 1 has words for two messages, and answers on the first."""
    hosts = {1: Host(1, drop), 3: Host(3, [])}
    for h in hosts.values():
        for message in (b"m", b"n", b"n"):
            h.say(A.g.gid, (1, 3), message)
    co = commit(A, hosts)
    old, hd = hosts[1].snapshot(), {1: co.m[1].hd}
    first = co, finish(A, hosts, co, b"m")
    if how == "repeat":      # The Commit request comes again.
        again = commit(A, hosts, hd)
        return two_answers(first, (again, finish(A, hosts, again, b"n")))
    hosts[1].restore(old)
    again = commit(A, hosts, hd, {1: co.replies[1]})      # the recorded commitment of party 1, on the other message
    if two_answers(first, (again, finish(A, hosts, again, b"n"))):
        return True
    again = commit(A, hosts)      # a new offer under the same salt
    second = again, finish(A, hosts, again, b"n")
    assert second[1]
    return two_answers(first, second)


def unreported(drop):
    """A cap of two sessions. The coordinator reports each session as failed and keeps the signatures."""
    hosts = {i: Host(i, drop, sessions=2) for i in (1, 2)}
    for h in hosts.values():
        h.say(A.g.gid, (1, 2), b"m", 9)
    done = 0
    for _ in range(5):
        done += signature(A, hosts, b"m")
        for h in hosts.values():
            h.reported(False)
    return done


def other_key(drop):
    """The applications approve a message under key A. The group has since published B, and the request names B."""
    hosts = {i: Host(i, drop) for i in (1, 2)}
    for h in hosts.values():
        h.say(A.g.gid, (1, 2), b"m")
        h.marks["gid"] = B.g.gid
    return signature(B, hosts, b"m")


print("move | rules | what is counted | rules dropped | control, all rules")
for words, rule, counted, play, expected in (
        ("three requests, a restore, three more", "lasting", "sessions that sign, cap 2", lambda d: restored("sessions", d), (4, 2)),
        ("the same", "lasting", "sessions that sign on a word for one", lambda d: restored("word", d), (2, 1)),
        ("the same", "lasting", "entries of round 2 that leave, cap 2", lambda d: restored("runs", d), (4, 2)),
        ("B replaces A, then a restore", "lasting", "a signature under A", lambda d: restored("key", d), (True, False)),
        ("a restore to a copy made after Commit, party 3 corrupt", "memory", "the key", lambda d: nonces("restore", d), (True, False)),
        ("the same", "lasting", "the key", lambda d: nonces("restore", d), (False, False)),
        ("the Commit request comes again, party 3 corrupt", "once, hedge", "the key", lambda d: nonces("repeat", d), (True, False)),
        ("the same", "once", "the key", lambda d: nonces("repeat", d), (False, False)),
        ("the same", "hedge", "the key", lambda d: nonces("repeat", d), (False, False)),
        ("each session is reported as failed", "at bind", "sessions that sign, cap 2", unreported, (5, 2)),
        ("a word for A, filed by the name of the group, and a request under B", "gid", "a signature under B", other_key, (True, False))):
    got = play(rule.split(", ")), play([])
    print(words, "|", rule, "|", counted, "|", got[0], "|", got[1])
    assert got == expected
