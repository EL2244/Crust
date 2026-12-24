#!/usr/bin/env python3
"""Glaze in its joined and tossed forms: whole runs and calls.

Run: python3 runs.py FILE   for ../vectors/glaze-joined.txt or glaze-tossed.txt. It forms the lines that need secret draws, the
engine or a deal for N > T, the task of a pool and each line of the call. The programs in specs/reference form the other lines. It exits 0 if all agree.
"""
import hashlib
import os
import sys
from types import SimpleNamespace

import numpy as np

import draws
import keys as K
import sign
import tasks
import whole as W
from lab import OFFLINE, ONLINE, Judge, Meter, digest, seeds
from quartets import listing, padded, pool
from rows import PLAIN, TOSSED, J, le, need
from glaze_joined import P, num, put
from glaze_tossed import LEFT


def key(number, kind):
    """The first deal of the tests, under the matrix of their file."""
    r = J.Row(number, (kind, 192))
    r.kind, r.chain, r.comb, r.v = kind, J.TABLE[number][15], J.TABLE[number][17], 1000 if r.T == r.N else 1856
    if r.T < r.N:
        return K.passing(r, 0)
    pieces, _, pairs, _ = J.deal(r, bytes(32))
    group, S = K.group(r, K.RHO, K.image(r, K.RHO, np.sum(pieces, 0))), tuple(range(r.N))
    return group, [SimpleNamespace(i=i, set=S, row=r, g=group.g, share=x, rest=x, scale=1, kappa=K.check(r, x, 1), pairs=[pairs[min(i, j), max(i, j)] for j in S])
                   for i, x in enumerate(map(np.array, pieces))]


class Table:
    """Stands for a session: it keeps messages and common parts, and view gives the digest after each round."""

    def __init__(s, sid, view): s.sid, s.view, s.sent, s.common = sid, view, [], []
    def final(s): pass

    def turn(s, messages, common):
        s.dg = s.view(len(s.sent), messages)
        s.sent.append(messages)
        s.common.append(common)


class Log(Meter):
    def round(m, parties, requests, step=None):
        m.log = getattr(m, "log", []) + [(requests, super().round(parties, requests, step))]


def block(meter, group, keys, pools, b, fresh, k=None):
    """Commit, and the steps after the message."""
    meter.begin(OFFLINE)
    line = [sign.Block(group, x, p, b) for x, p in zip(keys, pools)]
    one = lambda f, request, fresh: W.round(meter, [line], f, [[request]], fresh)[0]
    desk = sign.Desk(group, pools[0], b, one(sign.Block.commit, sign.commit_request(pools[0], b), fresh("commit")))
    meter.begin(ONLINE)
    pads = one(sign.Block.reveal, desk.reveal_request(), lambda s: b"m")
    desk.take_scores(one(sign.Block.score, desk.score_request(b"m", pads), fresh("score")))
    k = desk.call() if k is None else k
    return None if k is None else W.called(meter, line, desk, k, fresh("prove"), {})


def whole(judge, number, kind, source):
    (group, keys), meter = key(number, kind), Meter(7)
    fresh = lambda what: lambda s: source(what, s.key.i, num(s.pool.sid[:4]) << 24 | s.b, 32)
    for count in range(8):
        meter.begin(OFFLINE)
        pools = pool(meter, group, keys, 2, source, count)
        for b in range(2):
            if signature := block(meter, group, keys, pools, b, fresh):
                judge.line(f"signature of a run at row {number}", digest(signature))
                return judge.line(f"transcript of a run at row {number}", meter.transcript())
    need(False, "no signature")


def stepped(group, keys, pools, b, k=None):
    """Requests and replies by step on the bytes 07, 08 and 09, and the signature."""
    meter = Log(5)
    signature = block(meter, group, keys, pools, b, lambda what: lambda s: bytes([dict(commit=7, score=8, prove=9)[what]]) * 32, k)
    return [x[0] for x in meter.log], [x[1] for x in meter.log], signature


def dealt(group, keys, seed):
    """The dealer of coins of the tests for one quartet, which then puts each E in the middle of the window."""
    r, d, E, mu, strings = group.row, J.H("test-dealer", seed), [], [], []
    sid = d.read(64)
    for _ in range(4):
        d.read(8), d.below(r.comb)
    for p in range(5):
        E.append([d.below(P) for _ in range(4)] if p < 4 else [r.level + r.window // 2 - sum(x) for x in zip(*E)])
        mu.append([d.below(P) for _ in range(4)])
        strings.append(d.read(64))
    s = Table(sid, lambda n, sent: J.D("test-view", sid, b"".join(x[22 * (n == 2):] for x in sent)))
    return listing(s, group, keys, 1, strings, *padded(keys, sid, np.array(E, object), np.array(mu, object)))


def plain(judge):
    _, a, j, j2 = draws.fix(J.context(b"\3" * 64, 2, 5), b"\4" * 32, 9)
    judge.line("direction of attempt 9", digest(a.astype("<i8").tobytes()))
    judge.line("indices of attempt 9", f"{j} {j2}")
    group, keys = key(211, PLAIN)
    judge.line("public key at row 211", digest(group.pk))
    judge.line("kappa of party 0 at row 211", digest(np.array(keys[0].kappa, "<i4").tobytes()))
    judge.line("4096 less t0 at row 211", sign.put((4096 - group.t0).ravel(), 13).hex())
    group, keys = key(207, PLAIN)
    judge.line("pool: task", tasks.joined(group, keys[0].set, 1).hex())
    judge.line("pool: sid", pool(Meter(5), group, keys, 1, seeds("glaze-joined/vectors"), 3)[0].sid.hex())
    pools = dealt(group, keys, hashlib.shake_256(b"harness/seed" + bytes(8) + b"glaze-joined/vectors").digest(32))
    asked, sent, signature = stepped(group, keys, pools, 0)
    judge.line("sid", pools[0].sid.hex())
    for name, x in (("request for Reveal", asked[1][0]), ("request for Score", asked[2][0]), ("replies to Score", b"".join(sent[2]))):
        judge.line(name, x.hex())
    for name, x in (("replies to Commit", sent[0]), ("request for Prove", asked[3][:1]), ("replies to Prove", sent[3]), ("replies to Answer", sent[4]), ("signature of the block", [signature])):
        judge.line(name, digest(b"".join(x)))
    r, d = group.row, J.H("test-coins")
    shares = np.array([[d.below(P) for _ in range(16)] for _ in range(5)], object)
    shares[0, :8] = r.level + r.window // 2 - shares[1:, :8].sum(0)
    s = Table(b"\x11" * 64, lambda n, _: bytes([18 + n // 2]) * 64)
    pools = listing(s, group, keys, 4, [bytes([32 + p]) * 64 for p in range(5)], *padded(keys, s.sid, shares[:, :8], shares[:, 8:]))
    asked, sent, signature = stepped(group, keys, pools, 3, 1)
    total = sum(sign.take(x, 1792, 20) for x in sent[4]) % J.PP
    for name, x in (("list", s.common[0]), ("secrets", s.common[1]), ("toss", pools[0].toss), ("links", s.common[2][:44]), ("ties", b"".join(map(put, pools[0].ties))),
                    ("proof on the key block of party 1", s.sent[2][1][66:]), ("request for Reveal", asked[1][0]), ("request for Score", asked[2][0]),
                    ("replies to Score", b"".join(sent[2])), ("request for Prove", asked[3][0]), ("reply to Prove of party 1", sent[3][1]),
                    ("request for Answer, head and links", asked[4][2][:122]), ("reply to Answer of party 2", sent[4][2]), ("sum of the replies to Answer", sign.put(total, 20))):
        judge.line("call: " + name, x.hex())
    judge.line("call: request for Answer to party 2, first proof", digest(asked[4][2][122:102 + len(sent[3][1])]))
    judge.line("call: signature", digest(signature))


def tossed(judge):
    (group, keys), d = key(207, TOSSED), J.Raw("glaze-tossed/test-call", b"")
    r, s = group.row, Table(b"\x0b" * 64, lambda n, _: bytes([12 + n // 2]) * 64)
    E, mu = [[(r.level + r.window // 2) * (p == 0)] * 4 for p in range(5)], [[d.below(P) for _ in range(4)] for _ in range(5)]
    pools = listing(s, group, keys, 2, [bytes([p + 1]) * 64 for p in range(5)], np.array(E, object), np.array(mu, object))
    asked, sent, signature = stepped(group, keys, pools, 1)
    for name, x in (("sn", group.sn), ("entries of Roots", s.common[0]), ("early secrets", s.common[1]), ("entries of List", s.common[2]), ("toss", pools[0].toss),
                    ("links", s.common[4][:22]), ("ties", b"".join(map(put, pools[0].ties))), ("request for Reveal", asked[1][0]), ("request for Score", asked[2][0]),
                    ("replies to Score", b"".join(sent[2])), ("request for Fix", asked[3][0]), ("request for Call", asked[4][0]), ("request for Open", asked[5][0]),
                    ("reply to Answer of party 2, first 64 values", sent[6][2][:160]), ("reply to Open of party 1", sent[5][1])):
        judge.line("call: " + name, x.hex())
    judge.line("call: attempt", str(num(asked[3][0][12:14])))
    for name, x in (("public key", group.pk), ("request for Answer to party 2", asked[6][2]), ("signature", signature)):
        judge.line("call: " + name, digest(x))


if __name__ == "__main__":
    judge, kind = Judge(sys.argv[1]), TOSSED if "tossed" in os.path.basename(sys.argv[1]) else PLAIN
    (tossed if kind == TOSSED else plain)(judge)
    for number in (207, 211):
        whole(judge, number, kind, seeds("glaze-tossed/vectors" if kind == TOSSED else "glaze-joined/vectors"))
    left = LEFT.replace("\n", " ") if kind == TOSSED else ", ".join(x.rsplit(": ", 1)[0] for x in J.LEFT.replace(",\n", ", ").split("\n"))
    judge.say("each line that the other program leaves out is formed", set(left.split(", ")) <= judge.seen)
    print(judge.bad, "failed")
    sys.exit(int(judge.bad > 0))
