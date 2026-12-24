"""Processes of earned_copies_inputs.py: bound sessions and local guards, on the processes of the toys for earned responses."""
from copy import copy
from functools import reduce

import numpy as np

from _inputs_kit import H, flow, rising, step, xor
from _rime_earned_lead import Run
from _rime_earned_members import Groups, Member, Session
from _rime_earned_parties import Process, World
from _rime_earned_public import Z, nonces, num

ZERO = bytes(32)


class Moves:
    """The larger game: a clock, a value outside each process, copies, and the count of Opens with repeats. form is bound, plain, tick, date or value."""
    form, cut, full = "bound", 32, True

    def named(n, *a): return H("handle", *a)[:n.cut].ljust(32, b"0")

    def start(n, i, keys, corrupt=False, bad=None, **how):
        n.stopped = True
        p = super().start(i, keys, corrupt, **how)
        for k in (k for k in keys if "x" in k.store[i]):      # pair keys of a fixed set, from the coins of the game
            drawn = n.__dict__.setdefault("drawn", {})
            p.disk["stores"][k.pk] = dict(k.store[i], pair={l: drawn.setdefault((k.pk, min(i, l), max(i, l)), n.rng.bytes(32)) for l in range(k.row.N)})
        p.__class__ = (Sharer if isinstance(p, Member) else Bound) if n.form == "bound" else Guarded
        p.bad, p.offers, p.hand, p.made, p.read, p.now = bad, set(), [], 0, {}, None
        p.outside = n.rng.bytes(16)
        return p

    def clone(n, p, same=False):
        """A copy of a process with all that it holds. The value outside it is new, unless the premise is broken."""
        q = copy(p)
        q.states = {a: {b: copy(y) if isinstance(y, (set, dict, list, np.ndarray)) else y for b, y in x.items()} for a, x in p.states.items()}
        for a in ("credit", "offers", "hand", "stored", "files", "accounts", "rests", "keys", "read"):
            setattr(q, a, copy(getattr(p, a)))
        q.outside = same if isinstance(same, bytes) else p.outside if same else n.rng.bytes(16)
        n.copies += 0 if p.corrupt or n.form == "value" else sum(x > 0 for x in p.credit.values())
        return q

    def passes(n, i, k): return n.__dict__.setdefault("passed", {}).get((i, k.pk), 0)
    def beyond(n, i, k): return k.row.D * len(n.given(i, k)) > n.passes(i, k) + n.copies * k.row.cap


class Copies(Moves, World): pass
class Shared(Moves, Groups): pass


class Both:
    def draw(s, rises=True):
        s.made += rises
        return s.bad(s.made) if s.bad else s.fresh(48)

    def begin(s, k, drawn, more, **kept):
        """Step 1 of the base, on a token that also hashes more."""
        n, r = s.net, k.row
        tk = H("token", s.disk["stores"][k.pk]["own"], k.gid, s.i, drawn, s.made, s.machine, more)
        sd = [H("seed", w, tk) for w in (1, 2)]
        y, u, index, err = nonces(num(H("nonce", tk)), r.K, k.ahat, Z, r.v1, r.va, r.vw, r.step[-1], r.step[0], r.most, r.most0)
        cm = tuple(n.digest(k, w + 1, s.i, x) for w, x in enumerate(sd))
        s.states[cm[0]] = dict(key=k, account=n.caller, tk=tk, sd=sd, cm=cm, y=y, u=u, index=index, err=err, done={"commit"}, sets={}, kept=set(), picks={}, flags=set(), gone=[], **kept)
        return cm, k.padded(index, s.i, sd)

    def count(s, k):
        if not s.corrupt:
            s.net.passed[s.i, k.pk] = s.net.passes(s.i, k) + k.row.K


class Gates(Both):
    """Bound sessions: handles, the list in token and view, and replies under the tags of all co-signers."""

    def handle(s, gid, drawn):
        hd = s.net.named(s.net.uses("own key in the handle", s.disk["stores"][s.keys[gid].pk]["own"]), gid, s.i, drawn, s.made, s.date, s.machine)
        s.offers.add((hd, gid, s.net.caller))
        return hd

    @step("gid")
    def offer(s, gid):
        s.taken = None
        s.base(gid in s.keys)
        s.admit(s.net.caller)
        s.need(wait_for_a_tick=s.net.date > s.date)
        return s.handle(gid, s.draw(s.keeps("count at Offer") or s.corrupt))

    @step("gid", "hd", "S", "hds")
    def commit(s, gid, hd, S, hds):
        n, s.taken = s.net, None
        held = [x for x in s.offers if x[:2] == (hd, gid)]
        s.base(held)
        s.need(account_of_a_handle=(hd, gid, n.caller) in held)
        if s.keeps("a handle serves once"):
            s.offers.remove((hd, gid, n.caller) if (hd, gid, n.caller) in held else held[0])
        k = s.keys[gid]
        s.base(len(S) == len(hds) == k.row.T and rising(S) and set(S) <= set(range(k.row.N)) and s.i in S and all(len(x) == 32 for x in hds))
        s.need(own_handle=hds[S.index(s.i)] == hd)
        drawn = s.draw()
        return *s.begin(k, drawn, (s.date, n.uses("set in the token", S), n.uses("list in the token", hds)), S0=S, hds=hds), s.handle(gid, drawn)

    def tag(s, k, maker, to, view): return H("tag", s.pair(k, to if maker == s.i else maker), s.net.uses("view in tags", view), s.net.uses("tag roles", (maker, to)))
    def toward(s, st, view): return reduce(xor, (s.tag(st["key"], l, s.i, view) for l in st["S"] if l != s.i), ZERO)

    def gated(s, st, view, body, at):
        if not s.corrupt:
            s.net.__dict__.setdefault("bodies", {})[s.i, view, at] = body
        pad = flow(len(body), "gate", view, s.i, s.net.uses("gate at " + at, s.toward(st, view)))
        return xor(body, pad), {l: s.tag(st["key"], s.i, l, view) for l in st["S"] if l != s.i}

    @step("cm", "list", "total", "fd", "S?")
    def open(s, cm, list, total, fd, S=None):
        st = s.find(cm)
        S = s.own("set from Commit", st["S0"], S)
        s.asked = st["key"], S, None
        sd = Process.open.__wrapped__(s, cm, list, total, fd, S)
        st["vw"] = H("view 1", st["vw"], s.net.uses("list in the view", st["hds"]))
        s.count(st["key"])
        return s.gated(st, st["vw"], sd, "Open")

    @step("cm", "seeds", "named")
    def refine(s, cm, seeds, named):
        out = Process.refine.__wrapped__(s, cm, seeds, named)
        st = s.states[cm]
        r = st["key"].row
        body = bytes(j in out for j in range(r.K)) + b"".join(out.get(j, np.zeros(r.nb)).astype(np.uint16).tobytes() for j in sorted(s.net.uses("filler", st["sets"], out)))
        return s.gated(st, st["vw2"], body, "Refine")

    @step("cm", "ctx", "msg", "live", "fine", "gate")
    def reveal(s, cm, ctx, msg, live, fine, gate):
        n, st = s.net, s.find(cm)
        s.taken = cm
        s.base("vw2" in st)
        s.need(tags_at_Reveal=gate == s.toward(st, st["vw2"]))
        fine = fine * np.isin(range(len(fine)), live)[:, None]      # the request holds a sum for each live attempt and no other
        sd = Process.reveal.__wrapped__(s, cm, ctx, msg, live, fine)[0]
        st["vw3"] = H("view 3", st["vw2"], n.uses("view message", st["mu"]), n.uses("view live", live), n.uses("view fine", fine[live]))
        return s.gated(st, st["vw3"], sd, "Reveal")

    @step("cm", "seeds", "gate")
    def sign(s, cm, seeds, gate):
        st = s.find(cm)
        s.taken, s.named = cm, None
        s.base("vw3" in st)
        s.need(tags_at_Sign=gate == s.toward(st, st["vw3"]))      # in place of the base's test, which is handed the values that it expects
        return Process.sign.__wrapped__(s, cm, seeds, {l: H("tag", s.pair(st["key"], l), st["last"], s.net.uses("tag roles", (l, s.i))) for l in st["S"] if l != s.i})


class Bound(Gates, Process): pass
class Sharer(Gates, Member): pass


class Guarded(Both, Process):
    """The plain form, with no more (plain), a wait for the clock (tick), the clock at each Commit too (date) or a value from outside the process (value)."""

    def find(s, cm):
        st = super().find(cm)
        if s.net.form == "value":
            s.taken = cm
            s.need(value_at_each_step=st["value"] == s.own("value after the state", s.outside, s.read.get(s.now)))
            s.taken = None
        return st

    def books(s, st, gid=None, account=None): return *super().books(st, gid, account), s.net.form == "value" and s.own("credit under the value", st["value"], 0)

    @step("gid")
    def commit(s, gid):
        n, s.taken = s.net, None
        s.base(gid in s.keys)
        s.admit(n.caller)
        more = s.date
        if n.form != "plain":      # a Commit under way at a copy may have tested the clock before it read the value
            s.need(wait_for_a_tick=s.own("clock after the value", n.date > s.date, s.read.pop("clock", None)) if n.form == "value" else n.date > s.date)
        if n.form == "date":
            more = s.date, s.own("date at Commit", n.date, 0)
        if n.form == "value":
            more = s.date, s.own("value in the token", s.outside, 0)
        return s.begin(s.keys[gid], s.draw(), more, value=s.outside)

    @step("cm", "list", "total", "fd")
    def open(s, cm, list, total, fd):
        sd = Process.open.__wrapped__(s, cm, list, total, fd)
        s.count(s.states[cm]["key"])
        return sd


    def queue(s, name, **msg):
        """A request comes in and waits for its state. A step that read the value first would read it now."""
        s.read[H(name, msg)] = s.outside


def noted(name):
    def run(s, **msg):
        s.now = H(name, msg)
        return getattr(Process, name)(s, **msg)
    return run


for name in ("refine", "reveal", "sign", "respond"):
    setattr(Guarded, name, noted(name))


class As:
    """A process that the adversary calls under another account."""

    def __init__(a, p, who): a.__dict__.update(p=p, who=who)
    def __getattr__(a, name):
        f = getattr(a.p, name)
        if not callable(f):
            return f

        def run(**msg):
            old, a.p.net.caller = a.p.net.caller, a.who
            out = f(**msg)
            a.p.net.caller = old
            return out
        return run
    def __setattr__(a, name, x): setattr(a.p, name, x)


class Ghost:
    """What the adversary can play for an honest signer that takes no part: the values and tags that it sent in the run x, or the tags of the other end."""

    def __init__(g, p, x, guess="old", fell=False): g.i, g.p, g.x, g.guess, g.fell, g.files, g.corrupt = p.i, p, x, guess, fell, p.files, True
    def sign(g, **msg): return list(range(g.x.r.K))
    def said(g, at): return g.x.said.get((g.i, at))
    open = refine = reveal = lambda g, **msg: (None, None)


class Lead(Run):
    """The coordinator takes the pads off, with the tags that it holds."""

    def hands(x):
        x.n.caller = x.who
        return [p.hand.pop() if p.hand else p.offer(gid=x.k.gid) for p in x.P]

    def commit(x, to=None, hds=None, only=None):
        x.hds, x.said, x.shown = hds or x.hands(), {}, {}
        x.n.caller = x.who
        out = {p.i: p.commit(**{**dict(gid=x.k.gid, hd=h, S=x.S, hds=x.hds), **(to or {}).get(p.i, {})}) for p, h in zip(x.P, x.hds) if only is None or p.i in only}
        if None in out.values():
            return False
        old = dict(zip(x.S, zip(getattr(x, "cms", ()), getattr(x, "sw", ()))))
        for p in x.P:
            p.hand += [out[p.i][2]] if p.i in out else []
        x.cms, x.sw = map(list, zip(*[out.get(l, old.get(l))[:2] for l in x.S]))
        x.list, x.total = list(x.cms), sum(x.sw) % (16 * x.r.n)
        return True

    def clear(x, out, at, name):
        """The bodies of the replies on the view of the first signer, and the sum of the tags toward each signer."""
        view, tags = x.P[0].states[x.cms[0][0]][name], {p.i: o[1] for p, o in zip(x.P, out)}      # a public value, read in place of a second hash
        for g in (p for p in x.P if isinstance(p, Ghost)):
            tags[g.i] = {l: g.p.tag(x.k, g.i, l, view) if g.fell else tags[l][g.i] if g.guess == "mirror" and tags[l] else (g.said(at) or (0, {}))[1].get(l, ZERO) for l in x.S if l != g.i}
        x.gate = {l: dict(gate=reduce(xor, (tags[a].get(l, ZERO) for a in x.S if a != l), ZERO)) for l in x.S}
        got = [(p.said(at) or [None])[0] if isinstance(p, Ghost) else xor(o[0], flow(len(o[0]), "gate", view, p.i, x.n.uses("gate at " + at, x.gate[p.i]["gate"]))) for p, o in zip(x.P, out)]
        x.said = {**x.said, **{(l, at): (b, tags[l]) for l, b in zip(x.S, got)}}
        x.shown = {**x.shown, at: got[0] == getattr(x.n, "bodies", {}).get((x.S[0], view, at)), at + " length": len(out[0][0])}
        return got

    def seeds(x, out, at, name, w, before):
        got = x.clear(out, at, name)
        return [b if b and x.n.digest(x.k, w, l, b) == c[w - 1] else before(l) for l, b, c in zip(x.S, got, x.list)]

    def known(x, at): return lambda l: getattr(x, "main", x).said.get((l, at), [ZERO])[0] or ZERO

    def open(x, to=None):
        out = x.send("open", to, list=x.list, total=x.total, fd=x.fd)
        x.first = out and x.seeds(out, "Open", "vw", 1, x.known("Open"))
        return out is not None

    def refine(x, to=None):
        out = x.send("refine", to, seeds=x.first, named=x.named)
        if out is None:
            return False
        r, ties, x.fines = x.r, x.k.ties(x.vw, x.first), []
        x.sets = {j: x.k.once(x.k.places, x.file, x.low[j], e, ties[j])[1] for j, e in enumerate(x.named) if e is not None}
        for b in x.clear(out, "Refine", "vw2"):
            b = b or bytes(r.K)
            kept, v = [j for j in range(r.K) if b[j] == 1], np.frombuffer(b[r.K:], np.uint16).reshape(-1, r.nb).astype(np.int64)
            x.fines.append({j: y for j, y in zip(x.n.uses("filler", sorted(x.sets), kept), v) if j in kept})
        x.live, x.fine = sorted(set.intersection(*[set(f) for f in x.fines]) & x.sets.keys()), np.zeros((r.K, r.nb), np.int64)
        for j in x.live:
            x.fine[j] = sum(f[j] for f in x.fines) % r.nd
        return True

    def reveal(x, msg, ctx=b"", to=None):
        out = x.send("reveal", {l: {**x.gate[l], **(to or {}).get(l, {})} for l in x.S}, ctx=ctx, msg=msg, live=x.live, fine=x.fine)
        if out is None:
            return False
        x.mu, x.second, x.last = x.k.mu(ctx, msg), x.seeds(out, "Reveal", "vw3", 2, x.known("Reveal")), x.P[0].states[x.cms[0][0]]["last"]
        return True

    def sign(x, to=None):
        flags = x.send("sign", x.gate, seeds=x.second)
        x.flags = {} if flags is None else {p.i: f for p, f in zip(x.P, flags)}
        x.good = [] if flags is None else sorted(set.intersection(*map(set, flags)))
        return flags is not None


class Among(Lead, Session): pass
