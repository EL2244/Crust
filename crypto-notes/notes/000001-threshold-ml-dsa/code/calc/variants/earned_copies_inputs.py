"""Rime with earned responses under copies, restores and repeated bytes: bound sessions and local guards, as messages between processes.

Run: python3 earned_copies_inputs.py   (about three minutes)

The processes are those of rime_earned_inputs.py and rime_earned_groups.py with the changed steps, and all their tests run but the range test on replicated pieces. Only the rules named here are dropped, each alone unless a row joins two.
A play is a move of a lying coordinator that can copy a process or serve its bytes again (the stall: of another caller, beside an honest coordinator). It must show nothing under all rules, and its event with the rule of its row dropped.
A premise is a move that no party tests, so it works under all rules. "The key part" is the first part of the piece of party 0, at 5 of 5, and a play must find each of its coefficients.
Real: the ring arithmetic, keys, nonces, masks, responses and the verifier. Ideal: hashes on Python values, dealt keys, the clock and the value from outside. Draws are in floating point.
A step under way is a request with an early read of the value or of the clock. A bound process tests the clock at Offer alone, since it commits only on a handle.
"""
import hashlib
import sys
from collections import Counter
from copy import copy

import numpy as np

import _rime_earned_lead as lead
import _rime_earned_public as public
from _earned_copies_parties import Among, As, Copies, Ghost, Lead, Shared
from _inputs_kit import H
from _rime_earned_counts import take
from _rime_earned_dealt import P1, deal, lagrange
from _rime_earned_lead import Run, approve, signed
from _rime_earned_public import ML, centre, key, values
from _rime_earned_steps import A, ANY, other_file, pairs
from rime_earned_groups import divide

# One coin decides on all sets whether an attempt is kept. This row refines few places on a coarse grid, so that the set moves the bit more often than on priced rows.
public.ROWS[38] = ("earned", 87, 3, 5, (106000, 34000, 11600, 55000), 4, (1.0, 0.663), 0, 1.28, 8, 2, 24, (5, 4), 1)
STEPS = ["commit", "open", "steer", "refine", "reveal", "sign", "take"]
def again(c): return H("a source that repeats", c)
def go(x, a, b, msg): return all({"reveal": lambda: x.reveal(msg), "take": lambda: take(x, 4) or True}.get(s, getattr(x, s, None))() for s in STEPS[a:b])


def part(*runs):
    """Two responses on one nonce, under two challenges, give the key part of party 0."""
    got = {}
    for x in runs:
        for _, j in x.got:
            if x.got[0, j][j] is not None and j in x.picks():
                got.setdefault(j, []).append((x.picks()[j][1], x.got[0, j][j]))
    return any(pairs(A, y) for y in got.values())


def team(n, k=A, S=None, honest=(0, 1), bad=(), tick=True):
    P = [n.start(i, [k], i not in honest, bad=again if i in bad else None) for i in S or range(k.row.T)]
    approve(P, k, b"m"), approve(P, k, b"other")
    n.date += tick and n.form in ("bound", "value")
    return P


def branch(at, event, change=lambda y: None, k=A, S=None, honest=(0, 1), early=False, msg=b"m", until=7, both=False, same=False, tries=1, form="bound", also=None, cut=False, **ghost):
    """A run, and a copy of party 0 from after step at, on a side branch with the cheaters. The other honest signer is sound, unless both are copied."""
    def play(n):
        n.form = form
        for _ in range(tries):
            P = team(n, k, S, honest)
            x, a = (Lead if form == "bound" else Run)(n, P, k, S), STEPS.index(at) + 1
            go(x, 0, a, b"m")
            y = copy(x)
            if also:
                x.steer = lambda: Run.steer(x, also=also)
            if cut:
                x.live = x.live[:-1]
            y.P, y.got, y.main = [n.clone(p, same) if p.corrupt or p.i == 0 or both else Ghost(p, x, **ghost) for p in P], {}, x
            early or go(x, a, 7, b"m")
            change(y)
            go(y, a, until, msg)
            if event(n, x, y):
                return True
    return play


the_part, twice = (lambda n, x, y: part(x, y)), (lambda n, x, y: n.twice())
def shows(at): return lambda n, x, y: y.shown.get(at) and y.P[0].states[y.cms[0][0]][dict(Open="vw", Refine="vw2", Reveal="vw3")[at]] != x.P[0].states.get(x.cms[0][0], {}).get(dict(Open="vw", Refine="vw2", Reveal="vw3")[at])
def total(y): y.total = (y.total + y.r.n) % (16 * y.r.n)      # other top bits
def offsets(y): y.named = [b if b is not None else a for a, b in zip(y.named, y.second_best)]
def fine(y): y.fine = (y.fine + 7) % y.r.nd


def as_first(y):
    """Reveal gets the live set and the sums of the first run."""
    y.refine = lambda: Lead.refine(y) and not y.__dict__.update(fine=y.main.fine, live=y.main.live)


def one_offset(y):
    """Another index at one attempt that the first run answered."""
    j = next((j for _, j in y.main.got if y.second_best[j] is not None), None)
    y.named = [y.second_best[a] if a == j else e for a, e in enumerate(y.named)]
    as_first(y)


def shifted(y):
    """The list of sums of the first run, which left out the last live attempt, read from the second one on."""
    y.fine = y.fine.copy()
    y.fine[y.live[1:]], y.live = y.fine[y.live[:-1]], y.live[1:]


def digests(y):
    """The last cheater names another second seed."""
    p = y.P[-1]
    sd = [p.states[y.cms[-1][0]]["sd"][0], H("other")]
    cm = tuple(y.n.digest(y.k, w + 1, p.i, x) for w, x in enumerate(sd))
    p.states[cm[0]].update(sd=sd, cm=cm)
    y.cms, y.list = y.cms[:-1] + [cm], y.list[:-1] + [cm]
    as_first(y)


def files(y):
    """Another file, and the indices of the first run, which pass under both."""
    y.file, y.steer = other_file(), lambda: Run.steer(y, also=y.main.file)
    y.fd = y.n.name(y.k, y.file)
    for p in y.P:
        isinstance(p, Ghost) or p.file(gid=y.k.gid, body=y.file)


def other(y): y.second = y.second[:-1] + [H("other")]      # another second seed at the place of the last cheater


def reseeded(y):
    """Another first seed at the place of the last cheater, from a search on public values, so that an index of the first run passes again at a live attempt. Gives these attempts."""
    x, k = y.main, y.k
    for a in range(2000):
        first = x.first[:-1] + [H("another first seed", a)]
        low, ties = k.low(x.total, y.n.owned(x.S, first)), k.ties(x.vw, first)
        if hit := [j for j in x.live if k.places(x.file, low[j], x.named[j], ties[j])[0] <= x.r.s0]:
            break
    y.first, y.steer = first, lambda: not y.__dict__.update(vw=x.vw, low=low, named=x.named)
    return hit


def reseeded_part(n):
    """A copy from after Open gets this seed. The search runs after the first Refine, and both runs call live only the attempt that it hit."""
    for _ in range(6):
        P = team(n)
        x = Lead(n, P, A)
        go(x, 0, 2, b"m")
        y = copy(x)
        y.P, y.got, y.main = [n.clone(p) if p.corrupt or p.i == 0 else Ghost(p, x) for p in P], {}, x
        go(x, 2, 4, b"m")
        x.live = reseeded(y)[:1]
        as_first(y)
        if go(x, 4, 7, b"m") and go(y, 2, 7, b"m") and part(x, y):
            return True


def refined(n, x, y):
    """The reply of the copy opens, and it refines an attempt that the first run refined on another set."""
    st = y.P[0].states.get(y.cms[0][0])
    return st and y.shown.get("Refine") and any((st["sets"][j] != x.sets[j]).any() for j in st["kept"] & x.fines[0].keys())


def keeps(y): return y.P[0].states[y.cms[0][0]]["kept"]
def short(n, x, y): return len(x.fines[0]) != (y.shown["Refine length"] - y.r.K) // (2 * y.r.nb) == len(keeps(y)) < len(y.sets)      # not the number of the first run


def verdicts(n, x, y):
    """Reveal on one attempt at a time, at copies on the side branch. The requests that pass are those on kept attempts, which are not those of the first run."""
    q, n.caller = y.P[0], y.who
    passed = {j for j in y.sets if n.clone(q).reveal(cm=y.cms[0][0], ctx=b"", msg=b"m", live=[j], fine=y.fine, **y.gate[0]) is not None}
    return passed and passed == keeps(y) != x.fines[0].keys()


def lists(how):
    """Two sessions that both honest signers complete. Party 0 is a copy in the second, idle on a source that repeats or from after Commit, and party 1 commits twice."""
    def play(n):
        P = team(n, bad=(0,) if how == "idle" else ())
        x = Lead(n, P, A)
        P[0].hand = [Lead(n, P[:1], A).hands()[0]]
        q = n.clone(P[0]) if how == "idle" else None
        x.commit()
        y = copy(x)
        y.P, y.got = [q or n.clone(P[0])] + P[1:], {}
        go(x, 1, 7, b"m")
        new = y.hands()
        hds = new if how == "idle" else [x.hds[0]] + new[1:] if how == "new list" else x.hds
        own = {p.i: dict(hd=h) for p, h in zip(y.P, new) if p.corrupt or how == "new handle"}
        return y.commit(own if hds is x.hds else None, hds, None if how == "idle" else range(1, 5)) and go(y, 1, 7, b"other") and part(x, y)
    return play


def searched(n):
    """Handles are cut to 16 bits. Party 1 runs two processes, neither copied, and a search on public values picks the bytes of one Offer."""
    n.cut = 2
    P = team(n)
    x, r = Lead(n, P, A), n.start(1, [A], machine=1)
    n.date += 1
    x.commit()
    r.bad = lambda c: next(b for b in (H(a) for a in range(1 << 20)) if n.named(0, A.gid, 1, b, c, r.date, 1) == x.hds[1])
    y = copy(x)
    y.P, y.got = [n.clone(P[0]), r] + P[2:], {}
    r.file(gid=A.gid, body=x.file), go(x, 1, 7, b"m")
    new = y.hands()
    r.bad = None
    return y.commit({p.i: dict(hd=h) for p, h in zip(y.P, new) if p.corrupt}, x.hds, range(1, 5)) and go(y, 1, 7, b"other") and part(x, y)


def remade(how):
    """Party 1 is never copied, and makes one handle twice on bytes that repeat: after a start within one tick, or under a second account."""
    def play(n):
        P = team(n, bad=(1,), tick=False)
        P[1].bad = again if how == "start" else lambda c: bytes(48)
        x = Lead(n, P, A)
        if None in (hds := x.hands()):
            n.date += 1
            hds = x.hands()
        r = n.start(1, [A], bad=again) if how == "start" else As(P[1], "second")
        if how == "start" and r.offer(gid=A.gid) is None:
            n.date += 1
        if how != "start" or not r.offers:
            r.offer(gid=A.gid)
        x.commit(hds=hds)
        y = copy(x)
        y.P, y.got = [n.clone(P[0]), r] + P[2:], {}
        r.file(gid=A.gid, body=x.file), go(x, 1, 7, b"m")
        r.bad = None
        return y.commit({p.i: dict(hd=p.hand.pop()) for p in P[2:]}, hds, range(1, 5)) and go(y, 1, 7, b"other") and part(x, y)
    return play


def waiting(n):
    """Requests on one state are under way at a process and its copy, and the adversary picks the order in which they take the state. An earlier copy gives the second seed, which the waiting Sign needs."""
    n.form = "value"
    P = team(n, honest=(0,))
    x = Run(n, P, A)
    go(x, 0, 4, b"m")
    p, ask = P[0], dict(cm=x.cms[0][0], ctx=b"", live=x.live, fine=x.fine)
    p.queue("reveal", msg=b"m", **ask)
    if (out := n.clone(p).reveal(msg=b"m", **ask)) is None:
        return False
    second = [out[0]] + [c.states[cm[0]]["sd"][1] for c, cm in zip(P[1:], x.cms[1:])]
    p.queue("reveal", msg=b"other", **ask), p.queue("sign", cm=ask["cm"], seeds=second)
    for j in range(A.row.K):
        p.queue("respond", cm=ask["cm"], js=[j])
    y = copy(x)
    y.P, y.got = [n.clone(p)], {}
    y.reveal = lambda msg: y.send("reveal", None, ctx=b"", msg=msg, live=x.live, fine=x.fine) and not y.__dict__.update(mu=A.mu(b"", msg), second=second, last=x.vw, tags=[{}])
    return go(y, 4, 7, b"other") and go(x, 4, 7, b"m") and part(x, y)


def behind(n):
    """A Commit is under way at a copy, whose clock falls to the old date. Then a process starts there under the same names."""
    n.form, runs = "value", []
    P = team(n, honest=(0,), bad=(0,))
    P[0].read["clock"] = n.date > P[0].date
    q, n.date = n.clone(P[0]), P[0].date
    for msg in (b"m", b"other"):
        runs.append(x := Run(n, [q] + P[1:], A))
        if not x.commit():
            n.date += 1
            x.commit()
        go(x, 1, 7, msg)
        q, old = n.start(0, [A], bad=again), q
        q.outside = old.outside
    return part(*runs)


def inside(moved):
    """A process is saved before its first Commit, or starts on a machine that lags. Another process under its names and date signs on the value that it reads later."""
    def play(n):
        n.form = "value"
        P = team(n, honest=(0,), bad=(0,), tick=False)
        q = n.clone(P[0], bytes(16) if moved else True)
        s = n.start(0, [A], bad=again)
        s.outside, n.date = q.outside, n.date + 1
        x, y = Run(n, [s] + P[1:], A), Run(n, [q] + P[1:], A)
        return go(x, 0, 7, b"m") and go(y, 0, 7, b"other") and part(x, y)
    return play


def late(n, x, y): return max(Counter(a[0] for a in n.given(0, A)).values()) > 4
def last(y): y.sign = lambda: Lead.sign(y) and not y.flags[0].reverse()


def wiped(n):
    """Two children of an idle process read one value, on a source that repeats."""
    n.form, runs = "value", []
    P = team(n, honest=(0,), bad=(0,))
    for q, msg in zip([n.clone(P[0], bytes(16)) for _ in range(2)], (b"m", b"other")):
        runs.append(Run(n, [q] + P[1:], A))
        go(runs[-1], 0, 7, msg)
    return part(*runs)


def alone(n):
    """E's form with no cheater: the copy of one signer gets a second message, and the seeds that the first run opened."""
    n.form = "plain"
    P = team(n, honest=range(5))
    x = Run(n, P, A)
    go(x, 0, 4, b"m")
    y = copy(x)
    y.P, y.got = [n.clone(P[0])], {}
    go(x, 4, 7, b"m")
    y.reveal = lambda msg: y.send("reveal", None, ctx=b"", msg=msg, live=x.live, fine=x.fine) and not y.__dict__.update(mu=A.mu(b"", msg), second=x.second, last=x.last, tags=[{}])
    return go(y, 4, 7, b"other") and part(x, y)


def sets(idle):
    """One list of handles under two signer sets, each with a sound signer at a place that a cheater holds in the other."""
    def play(n):
        P = team(n, ANY, range(5), (0, 1, 3), (0,) if idle else ())
        hds = Lead(n, [P[0], P[1], P[3]], ANY).hands()
        x, q = Lead(n, [P[0], P[1], P[4]], ANY), n.clone(P[0])
        own = lambda r, l: {l: dict(hd=Lead(n, [P[l]], ANY).hands()[0])}
        x.commit(own(x, 4), hds)
        y = Lead(n, [q if idle else n.clone(P[0]), P[2], P[3]], ANY)
        y.cms, y.sw = x.cms, x.sw
        go(x, 1, 6, b"m")
        if y.commit(own(y, 2), hds, None if idle else (2, 3)):
            send = y.send
            y.send = lambda name, to, **msg: send(name, to, **msg, **(dict(S=y.S) if name == "open" else {}))
            go(y, 1, 6, b"other")
        return n.twice()
    return play


def burnt(n):
    """All signers are honest. Another caller reads each list of handles and sends its own Commit to party 0 first. The coordinator asks for Offers after each refusal, and twelve sessions give no signature."""
    k = key(1)
    P = team(n, k, honest=range(5))
    for _ in range(12):
        x = Lead(n, P, k)
        hds = x.hands()
        n.caller = "another"
        P[0].commit(gid=k.gid, hd=hds[0], S=x.S, hds=hds)
        if x.commit(hds=hds) and go(x, 1, 6, b"m"):
            for j in x.good[:1]:
                if x.ask([j]) is True and (sig := x.combine([j], j)) and ML.stock_verify(k.row.ps, k.pk, b"", b"m", sig):
                    return False
    return True


def forges(k, s1):
    """A signature on a message that nobody approved, made from this first part alone, passes the stock verifier."""
    ps, rng = k.row.ps, np.random.default_rng(0)
    for _ in range(30):
        y = rng.integers(-2 ** 18, 2 ** 18, ps.n1)
        w1 = ML.decompose(ps, k.image(y))[0]
        ct = hashlib.shake_256(k.mu(b"", b"aim") + ML.w1_encode(ps, w1)).digest(ps.ctilde)
        c = ML.sample_in_ball(ps, ct)
        if sig := k.combine(w1, ct, c, y + ML.times(c, s1)):
            return ML.stock_verify(ps, k.pk, b"", b"aim", sig)


def whole(kind, split=True):
    """T - 1 cheaters and one copy of party 0 from after Refine, with the credit of one Open. The two lines get unlike sums (or equal ones) on one message, and each answers one attempt that both flagged."""
    def play(n):
        k = (key(11), ANY, deal(31))[kind - 1]
        r, S = k.row, tuple(range(k.row.T))
        P = team(n, k, S, (0,))
        x = (Among if kind == 3 else Lead)(n, P, k, S)
        go(x, 0, 4, b"m")
        y = copy(x)
        y.P = [n.clone(p) for p in P]
        split and fine(y)
        go(x, 4, 6, b"m"), go(y, 4, 6, b"m")
        j, bare = min(set(x.flags[0]) & set(y.flags[0])), []
        for z in (x, y):
            ct, out = z.picks()[j][1], z.P[0].respond(cm=z.cms[0][0], js=[j])[j]
            label = H("mask", z.last, j, ct)
            masks = sum(p.mask(k, 0, label) if kind == 3 else values(2 ** 20, r.n1, p.pair(k, 0), label) if kind == 2 else 0 for p in P[1:])
            bare.append((ML.sample_in_ball(r.ps, ct), centre(out - masks, P1 if kind == 3 else 2 ** 20)))
        share = divide(bare[0][1] - bare[1][1], bare[0][0] - bare[1][0])
        theirs = sum(lagrange(range(1, 8), l + 1, 0) * k.store[l]["share"] % P1 if kind == 3 else k.rest(l, S)[1][:r.n1] for l in S[1:])
        return forges(k, centre(theirs + (0 if share is None else share), P1))
    return play


def spread(event, tries=1, copies=5):
    """A process and its copies from after Commit pass Open on one view, and each earns. Each is asked for all flagged attempts, from another first one."""
    def play(n):
        k = key(11)
        for _ in range(tries):
            P = team(n, k)
            x = Lead(n, P, k)
            x.commit()
            Q, seen, before = [n.clone(P[0]) for _ in range(copies)], [], len(n.given(0, k))
            for name in ("open", "refine", "reveal", "sign"):
                send = x.send
                def both(step, to, **msg):
                    out = send(step, to, **msg)
                    seen.append([out and out[0]] + [getattr(q, step)(**{**msg, "cm": x.cms[0][0], **(to or {}).get(0, {})}) for q in Q])
                    return out
                x.send = both
                go(x, STEPS.index(name), STEPS.index(name) + 1 + (name == "open"), b"m")
                x.send = send
            f = x.flags[0]
            for a, q in enumerate([P[0]] + Q):
                for j in f[a % max(len(f), 1):] + f[:a % max(len(f), 1)]:
                    q.respond(cm=x.cms[0][0], js=[j])
            if event(n, k, all(y is not None and H(y) == H(r[0]) for r in seen for y in r), len(n.given(0, k)) - before):
                return True
    return play


# the local guards, beside four cheaters
def restart(form, how, same=False):
    """Two sessions on a source that repeats: in a process that starts again at once, or in an idle copy, at once or after a tick of the clock."""
    def play(n):
        n.form, runs, q = form, [], None
        for msg in (b"m", b"other"):
            P = [q] + P[1:] if q else team(n, honest=(0,), bad=(0,), tick=False)
            P[0].outside = bytes(16) if how == "restart" else P[0].outside      # a start on the same machine reads the same value
            x = Run(n, P, A)
            q = n.clone(P[0], same) if how != "restart" and not runs else None
            if not x.commit():
                n.date += 1
                x.commit()
            go(x, 1, 7, msg)
            n.date += how == "later"
            runs.append(x)
        return part(*runs)
    return play


def spent(n):
    """A copy takes a full credit along, and spends it on new sessions."""
    n.form, k = "value", key(11)
    P = team(n, k, honest=(0,))
    for _ in range(4):
        x = Run(n, P, k)
        x.commit(), x.open()
    for q in [n.clone(P[0]) for _ in range(3)]:
        x = Run(n, [q] + P[1:], k)
        go(x, 0, 7, b"m")
    return n.beyond(0, k)


def honest(got, number, count):
    """Before each message one party, in turn, is set back to an idle copy whose source repeats."""
    def play(n):
        k, good = deal(number) if number == 0 else key(number), 0
        lead.Run, L = Among if number == 0 else Lead, dict.fromkeys(("attempts", "bytes", "live", "waits", "asked"), 0)
        P = [n.start(i, [k]) for i in range(k.row.N)]
        idle, n.date = [n.clone(p) for p in P], n.date + 1
        for m in range(count):
            S = tuple(sorted(n.rng.choice(k.row.N, k.row.T, replace=False).tolist()))
            for p in P:
                p.bad = None
            P[S[m % k.row.T]] = n.clone(idle[S[m % k.row.T]])
            P[S[m % k.row.T]].bad = again
            sig = signed(n, [P[i] for i in S], k, b"message %d" % m, L, [])
            good += ML.stock_verify(k.row.ps, k.pk, b"", b"message %d" % m, sig) and not ML.stock_verify(k.row.ps, k.pk, b"", b"another", sig)
        got.append((k.row.ps.name, k.row.T, k.row.N, good, count, L["attempts"] / count, L["waits"] / count))
        return good == count and not (n.twice() or n.uncovered() or any(n.beyond(i, k) for i in range(k.row.N)))
    return play


ROWS = [("account of a handle", "a stall", [burnt]), ("a handle serves once", "the key part", [lists("old handle")]), ("own handle", "the key part", [lists("new handle")]),
        ("own key in the handle", "the key part", [searched]), ("count at Offer", "the key part", [remade("account")]), ("value after the state", "the key part", [waiting]),
        ("clock after the value", "the key part", [behind]),
        ("list in the token", "the key part", [lists("idle")]), ("list in the view", "the key part", [lists("new list")]),
        ("set in the token", "tested twice", [sets(True)]), ("set from Commit", "tested twice", [sets(False)]),
        ("gate at Open", "a first seed on a view that is not complete", [branch("commit", shows("Open"), total, early=True, until=2)]),
        ("gate at Refine", "a second refinement", [branch("steer", refined, offsets, until=4)]),
        ("filler", "a count of kept attempts on a side branch", [branch("steer", short, offsets, k=key(38), S=(0, 1, 2), until=4, tries=40)]),
        ("tags at Reveal", "keep bits on a side branch", [branch("steer", verdicts, offsets, k=key(38), S=(0, 1, 2), until=4, tries=40)]),
        ("gate at Reveal", "a second seed on a view that is not complete", [branch("refine", shows("Reveal"), early=True, msg=b"other", until=5)]),
        ("tags at Sign", "the key part; tested twice at 3 of 5", [branch("refine", the_part, msg=b"other"), branch("refine", twice, k=ANY, S=(0, 1, 2), msg=b"other")]),
        ("view in tags", "the key part", [branch("refine", the_part, msg=b"other")]),
        ("tag roles", "the key part", [branch("refine", the_part, msg=b"other", guess="mirror")]),
        ("view sum", "the key part", [branch("commit", the_part, total)]), ("view list", "the key part", [branch("commit", the_part, digests)]),
        ("view file", "a second refinement", [branch("commit", refined, files, until=4, also=other_file(), tries=10)]), ("view offsets", "a second refinement", [branch("steer", refined, offsets, until=4)]),
        ("view file", "the key part", [branch("commit", the_part, lambda y: files(y) or as_first(y), also=other_file(), tries=30)]), ("view offsets", "the key part", [branch("steer", the_part, one_offset, tries=4)]),
        ("view message", "the key part", [branch("refine", the_part, msg=b"other")]), ("view fine", "the key part", [branch("refine", the_part, fine)]),
        ("view live", "the key part", [branch("refine", the_part, shifted, cut=True, tries=4)]),
        ("wait for a tick", "the key part", [restart("tick", "restart"), restart("date", "restart"), restart("value", "restart"), remade("start")]), ("date at Commit", "the key part", [restart("date", "later")]),
        ("value at each step", "the key part", [branch(a, the_part, honest=(0,), msg=b"other", form="value") for a in ("commit", "refine")]),
        ("value in the token", "the key part", [restart("value", "at once")]), ("credit under the value", "the count", [spent]),
        *[(a, "the count with repeats, at two processes on one view", [spread(lambda n, k, equal, got: n.beyond(0, k), copies=1)]) for a in ("credit", "pay")],
        ("second seeds", "the key part, at a copy from after Reveal", [branch("reveal", the_part, other, honest=(0,), tries=2)]),
        ("first seeds, view seeds", "a second refinement", [branch("open", refined, reseeded, until=4, tries=4)]), ("first seeds, view seeds", "the key part", [reseeded_part])]
IDLE = [("view set", [sets(False)])] + [(a, [branch("open", refined, reseeded, until=4, tries=4), reseeded_part]) for a in ("view seeds", "first seeds")]
KINDS = ((1, "a fixed set, 5 of 5", Copies), (2, "replicated pieces, 3 of 5", Copies), (3, "small groups, 7 of 10", Shared))
PREMISES = [("bound: one copied signer beside four cheaters gives its key part, on one message", branch("refine", the_part, fine, honest=(0,))),
            ("bound: so does a list on which both honest signers are copied", branch("refine", the_part, both=True, msg=b"other")),
            ("bound: so does a later fall of the sound signer", branch("refine", the_part, fell=True, msg=b"other")),
            ("bound: the fall also opens a reply on a side branch, a second refinement", branch("steer", refined, offsets, until=4, fell=True)),
            ("bound: six processes on one view send equal bytes up to the flags", spread(lambda n, k, equal, got: equal and got)),
            ("bound: they pass the count of distinct attempts, and four responses", spread(lambda n, k, equal, got: n.over(0, k) and got > 4, 4)),
            ("bound: eight processes answer each flagged attempt", spread(lambda n, k, equal, got: got > 4 and {x[:2] for x in n.given(0, k)} == {x[:2] for x in n.tests if x[4] and n.log[x[0]]["i"] == 0}, 4, 7)),
            ("as printed: a restart within one tick gives the key part", restart("plain", "restart")), ("as printed: so does an idle copy", restart("plain", "later")),
            ("as printed: so does one copied state, with no cheater", alone),
            ("bound: a copy from after Reveal gives over four responses on one token", branch("reveal", late, last, honest=(0,), tries=4)),
            ("date: an idle copy within one tick gives the key part", restart("date", "at once")),
            ("value: two copies that read one new value give the key part", wiped),
            ("value: a saved process beside a start on its value gives the key part", inside(False)), ("value: so does a move onto a value that was read", inside(True)),
            ("value: a copy that reads the old value gives the key part", branch("refine", the_part, honest=(0,), same=True, msg=b"other", form="value"))]

if __name__ == "__main__":
    ok, got, met = [], [], set()

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)

    def run(play, seed, drop=(), world=Copies):
        n = world(seed, drop)
        out = bool(play(n))
        met.update(n.met)
        return out
    check("honest runs end well", all([run(honest(got, a, b), a, (), Shared if a == 0 else Copies) for a, b in ((1, 6), (2, 6), (3, 6), (4, 6), (6, 2), (0, 4))]))
    for x in got:
        print("   ML-DSA-%d, %d of %d: %d of %d pass the stock verifier; for each %.1f attempts opened, %.2f waits" % x)
    for rule, text, plays in ROWS:
        kept, gone = ([run(p, s, d) for p in plays for s in (0, 1)] for d in ((), rule.split(", ")))
        check("%s: %s, %d of %d, and %d under the rule" % (rule, text, sum(gone), len(gone), sum(kept)), not any(kept) and all(gone))
    for rule, plays in IDLE:
        check("no such play found without %s" % rule, not any(run(p, s, d) for p in plays for s in (0, 1) for d in ((), (rule,))))
    for text, play in PREMISES:
        check(text, run(play, 0) and run(play, 1))
    for kind, text, world in KINDS:
        check("bound, %s: one copy beside T - 1 cheaters gives a forgery, and none on equal sums (seen to fail)" % text, all(run(whole(kind), s, (), world) and not run(whole(kind, False), s, (), world) for s in (0, 1)))
    check("each row names a rule of the code", {a for x in ROWS + IDLE for a in x[0].split(", ")} <= met)
    print("%d rows, %d idle rows and %d premises" % (len(ROWS), len(IDLE), len(PREMISES) + len(KINDS)))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(not all(ok))
