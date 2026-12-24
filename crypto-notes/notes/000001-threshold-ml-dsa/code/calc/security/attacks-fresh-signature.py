"""A cheater signs afresh: coded pushes and one signature for two votes.

Run: python3 attacks-fresh-signature.py   (under a minute)

ML-DSA signatures are not unique, so a cheater can make a second valid one on the same vote. All signatures are ML-DSA-65 under OpenSSL's verifier, at N = 25, f = 8.
A starved peer holds the f + 1 near honest votes, and lacks the f votes of the cheaters.
1. Coded pushes. Each of f holders reads the f missing signatures as f symbols and sends one Reed-Solomon symbol, so f symbols
   rebuild them. The move: each cheater gives each holder another valid signature.
2. One coding node codes its own list. If the peer fills in votes that it holds, one cheater shows the peer another valid signature than the node. Digests of the entries
   turn such a vote into an erasure, and with f symbols the peer needs no vote of a cheater.
3. One signature for two votes, with the toy validators of variants/_cheaper_votes.py. A peer holds a cheater's notarize vote. The cheater finalizes under new openings
   and a new signature, toward the holder alone. The holder's list is valid, and the short form of this vote fails at the peer.
"""
import hashlib
import importlib
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "variants"))
ballot, core = importlib.import_module("_cheaper_votes"), importlib.import_module("_compact_core")  # toys of the folder variants

N, F, P, SIG, USE, VOTE = 25, 8, 65537, 3309, b"vote", b"view 7, block b"
T, rng = N - F, np.random.default_rng(1)
seeds = [rng.bytes(32) for _ in range(T)]  # the signers of the list: f + 1 honest validators, then f cheaters
keys, honest, bad = [core.stock_key(s) for s in seeds], range(F + 1), range(F + 1, T)


def line(kind, text, got, words):
    print(f"{kind:7} | {text} | {words}", flush=True)
    assert bool(got) == (kind == "event")


def sign(i, copy=0): return core.stock_sign(seeds[i], USE, VOTE, rnd=bytes([copy]) * 32)
def symbol(sig): return np.frombuffer(sig + b"\0", "<u2").astype(np.int64)
def passes(i, sym): return (sym < 65536).all() and core.stock_accepts(keys[i], USE, VOTE, sym.astype("<u2").tobytes()[:SIG])


def value(points, at):
    """The polynomial through the points (place, symbol), at another place."""
    out = 0
    for a, y in points.items():
        w = 1
        for b in points:
            w = w if a == b else w * (at - b) * pow(a - b, -1, P) % P
        out = (out + w * y) % P
    return out


votes = {i: sign(i) for i in range(T)}
other = {(i, h): sign(i, h) for i in bad for h in range(1, F + 1)}
assert all(core.stock_accepts(keys[i], USE, VOTE, s) for (i, _), s in other.items()) and len(set(other.values())) == F * F

for afresh in (True, False):
    pushed = {100 + h: value({i: symbol(other[i, h] if afresh else votes[i]) for i in bad}, 100 + h) for h in range(1, F + 1)}
    good = sum(passes(i, value(pushed, i)) for i in bad)
    line("event" if afresh else "control", f"pushes from {F} holders, who got {'another signature each' if afresh else 'the same signatures'}", good < F, f"{good} of {F} rebuilt votes verify")

parity = lambda count: {100 + h: value({i: symbol(votes[i]) for i in range(T)}, 100 + h) for h in range(count)}
for afresh, digests in ((True, False), (False, False), (True, True)):
    held = {**{i: votes[i] for i in honest}, bad[0]: other[bad[0], 1] if afresh else votes[bad[0]]}
    if digests:
        held = {i: s for i, s in held.items() if hashlib.sha3_256(s).digest() == hashlib.sha3_256(votes[i]).digest()}
    count = T - len(held)
    known = {**{i: symbol(s) for i, s in held.items()}, **parity(count)}
    good = sum(passes(i, value(known, i)) for i in bad if i not in held)
    line("event" if afresh and not digests else "control", f"one coding node, a peer that holds {'another' if afresh else 'the same'} signature of one cheater{', with digests of the entries' if digests else ''}", good < count, f"{good} of {count} rebuilt votes verify")
known = {**{i: symbol(votes[i]) for i in honest}, **parity(F)}
good = sum(passes(i, value(known, i)) for i in bad)
line("control", "one coding node, a peer that fills in honest votes alone", good < F, f"{good} of {F} rebuilt votes verify")


def two_votes(afresh):
    n = ballot.World(2)
    n.real = True
    vs = [ballot.Ballot(n, n.rng.bytes(32), corrupt=i == 3) for i in range(4)]
    pks, view, prop = [n.key(v.disk["seed"]) for v in vs], (1, 1), (0, b"p" * 48)
    for i, v in enumerate(vs):
        v.enter(ballot.domain(b"one", pks), pks, i)
    clean = lambda vote: {k: x for k, x in vote.items() if k != "spare"}
    first = [clean(vs[i].cast(kind=ballot.NOT, view=view, proposal=prop)) for i in (1, 2, 3)]
    assert all(v.take_list(kind=ballot.NOT, view=view, proposal=prop, entries=first) for v in vs[:3])
    last = [clean(vs[i].cast(kind=ballot.FIN, view=view, proposal=prop)) for i in (1, 2, 3)]
    if afresh:
        m, x = [n.digest(vs[3].disk["dom"], k, view, prop) for k in (ballot.NOT, ballot.FIN)], [n.rng.bytes(32), n.rng.bytes(32)]
        h = [n.commit(a, b) for a, b in zip(m, x)]
        last[2] = dict(last[2], sig=n.signs(vs[3].disk["seed"], ballot.PAIRS, h[0] + h[1]), x=x[1], h=h[0])
    assert vs[1].take_list(kind=ballot.FIN, view=view, proposal=prop, entries=last)
    if vs[0].short(signer=3, view=view, proposal=prop, x=last[2]["x"]):
        return 32
    assert vs[0].verify(**last[2])
    return sum(len(last[2][k]) for k in ("sig", "x", "h"))


for afresh in (True, False):
    need = two_votes(afresh)
    line("event" if afresh else "control", f"one signature for two votes, the cheater {'signs afresh' if afresh else 'keeps its signature'}", need > SIG, f"the peer lacks {need:,} bytes for its finalize vote")
