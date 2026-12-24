"""Rime on a ramp: a keeper for runs of key generation under copies, as a count and as a journal.

Run: python3 resets-lift-ramp-journal.py   (about twenty seconds)
The model is that of _ramp_copies.py, and the move is part (2) of Proposition 4 of proofs/resets-lift-ramp.md, as resets-lift-ramp-play.py plays it.
The keeper lies outside each image. Under rule (J) the host takes the reply whole, asks the keeper, and only then runs the step.
"""
import copy

import numpy as np

from _mldsa65 import Q, Key, apply, expand_a, message_hash, power2round, report, stock_attempt, verify
from _ramp_copies import *

refusals = set()

class Keeper:
    def __init__(self, kind, cap):
        self.kind, self.cap, self.n, self.j, self.said = kind, cap, 0, {}, []
    def ask(self, rid, r, v):
        if self.kind == "count":
            ok = self.n < self.cap; self.n += ok
        else:
            starts = sum(1 for (_, s) in self.j if s == 0)
            ok = self.j.get((rid, r)) == v if (rid, r) in self.j else (r > 0 or starts < self.cap)
            if ok: self.j[rid, r] = v
        ans = (ok, rid, r, v)
        if ok: self.said.append(ans)
        return ans
    def back(self, rid, r, v):
        if self.kind != "count" and self.j.get((rid, r)) == v: del self.j[rid, r]

class Hosted:
    """A run with its host. bound: the host compares the fields of the answer. inside: the keeper is copied with the image.
    order: the ask comes first, after the step, or after the entry has left."""
    def __init__(self, w, i, fresh, keeper, bound=True, inside=False, order="first"):
        self.order = order
        self.x, self.i, self.k, self.bound, self.inside, self.rid = Run(w, i, fresh), i, keeper, bound, inside, H("id", [fresh])
    def clone(self):
        c = copy.copy(self); c.x = copy.copy(self.x)
        if self.inside: c.k = copy.deepcopy(self.k)
        return c
    def take(self, entries, replay=False):
        r, v = self.x.r, H("reply", [entries or b""])
        if self.k and self.order != "first":
            out = self.x.take(entries)
            need(self.k.ask(self.rid, r, v)[0] or self.order == "sent", "the keeper")
            return out
        if self.k:
            ans = self.k.ask(self.rid, r, v)
            if replay and not ans[0]:  # the network hands over an old answer of this keeper
                ans = [a for a in self.k.said if a[2] == r][0]
            need(ans[0] and (not self.bound or ans[1:] == (self.rid, r, v)), "the keeper")
        old = copy.copy(self.x)
        try:
            return self.x.take(entries)
        except Refused as e:
            if e.args[0] == "(V2)":  # the run comes back
                self.x = old
                if self.k: self.k.back(self.rid, r, v)
            raise

def play(seed, kind=None, at=5, corrupt=(0, 1), repeat=False, keeps=range(10), bound=True, inside=False, replay=False, noise=False, order="first"):
    rng = np.random.default_rng(seed)
    w, good = World(rng), 9
    fresh = [rng.bytes(32) for _ in range(N)]
    ks = [Keeper(kind, 9 * 2**10 if kind == "count" else 2**10) if kind and i in keeps else None for i in range(N)]
    mk = lambda i: Hosted(w, i, fresh[i], ks[i], bound, inside, order)
    runs, log, entries = [mk(i) for i in range(N)], {}, None
    for r in range(1, 9):
        if r == at:
            stored = [x.clone() for x in runs if x.i != good and x.i not in corrupt]
        if noise and r > 1:  # a false reply first, at the run and at two copies of it
            bad = [(entries[0][0], bytes(32))] + entries[1:]
            for x in runs:
                for y in (x.clone(), x, x.clone()):
                    try: y.take(bad); assert False
                    except Refused as e: assert e.args[0] == "(V2)"
        log[r] = entries = [x.take(entries) for x in runs]
    if repeat:
        stored = [mk(x.i) for x in stored]
        for x in stored:
            assert all(x.take(log.get(r - 1)) == log[r][x.i] for r in range(1, at))
    views, rho, salt, shown = public(w, log)
    honest = w.good(record(w, views, rho, salt, shown)[1], 8, log[8])
    held = {**{j: w.identity[j] for j in corrupt}, good: w.identity[good]}
    author, own = min(held), Key(rng)
    own.rho, own.A = rho, expand_a(rho)
    own.t = (apply(own.A, own.s1) + own.s2) % Q
    own.t1 = power2round(own.t)[0]
    rest = [values(o) for j, o in enumerate(shown) if j != author]
    ops = list(shown)
    ops[author] = flat([-sum(x[0] for x in rest) % 1024, (own.t - sum(x[1] for x in rest)) % Q, rng.bytes(32)])
    views, entries = views[:5], log[4]
    for r in range(5, 9):
        view = record(w, views, rho, salt, ops)[1] if r == 8 else views[-1]
        body = lambda j: {5: padded(w, views[4], j, ops[j]), 7: ops[j][-32:]}.get(r, b"")
        new = {j: log[5][j] if r == 5 and j != author else w.sign(k, view, r, j, body(j)) for j, k in held.items()}
        for x in list(stored):
            if r >= at:
                try: new[x.i] = x.take(entries, replay)
                except Refused as e:
                    stored.remove(x); refusals.add(e.args[0])
        entries = [new.get(j, log[r][j]) for j in range(N)]
        views = views + [H("view", [views[-1], r, entries])]
    pk, kid = record(w, views, rho, salt, ops)
    mu, sig = message_hash(pk, b"never approved"), None
    while not sig:
        sig = stock_attempt(own, mu, rng.integers(-(1 << 19) + 1, (1 << 19) + 1, (5, 256)))
    return honest, w.good(kid, 8, entries), verify(pk, b"never approved", sig)

print("10 parties; two corrupt, seven copied, and the last party falls after the first key stands")
print("(the first key is certified; the planted key is certified; the adversary signs under it)")
for kind, text, kw in (
    ("event", "no keeper", {}),
    ("event", "a count of starts and replies, cap 9 x 2^10", dict(kind="count")),
    ("event", "the same, copies from before round 6", dict(kind="count", at=6)),
    ("mend", "the journal at each party", dict(kind="journal")),
    ("mend", "the same, copies from before round 6", dict(kind="journal", at=6)),
    ("mend", "the same, nobody corrupt at the start, nine run again on the same bytes", dict(kind="journal", at=6, corrupt=(), repeat=True)),
    ("mend", "the journal at one copied party alone", dict(kind="journal", keeps=(4,))),
    ("mend", "the journal, with a false reply before each true one, also at copies", dict(kind="journal", noise=True)),
    ("mend", "the journal, old answers replayed, the host compares their fields", dict(kind="journal", replay=True)),
    ("event", "the same, the host reads the yes alone", dict(kind="journal", replay=True, bound=False)),
    ("mend", "the step runs first, and its entry waits for the yes", dict(kind="journal", order="after")),
    ("event", "the entry leaves before the ask", dict(kind="journal", order="sent")),
    ("event", "the journal inside the image", dict(kind="journal", inside=True)),
    ("event", "the journal at the party that falls alone", dict(kind="journal", keeps=(9,)))):
    refusals.clear()
    got = [play(s, **kw) for s in (1, 2, 3)]
    report(kind, f"{text}: {got}" + "".join(f"; refused at {x}" for x in sorted(refusals)), all(g[1] for g in got) if kind == "event" else any(g[1] for g in got), ("key planted", "no certificate"))
    assert all(g[0] and g[2] for g in got)
