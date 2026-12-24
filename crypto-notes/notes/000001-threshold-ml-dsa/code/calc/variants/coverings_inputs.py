"""Plays on Tables A to D of proofs/seed-engine-coverings.md: parties take messages and make the tests of the tables.

Run:  python3 coverings_inputs.py      (about four minutes)

Nine holders, two corrupt, seeds on the twelve lines of the affine plane of order three, so degree three. Holders 0 and 1 enclose holder 2.
Set-ups, deals, key generation, batches with parts and a check that folds, moves and the steps after the message run as messages. The signer is a model with one coefficient and a public test.
So one bare point or tag that reads the key gives it here, where at full size it gives eleven equations on 1,536 coefficients.
Ideal parts: runs of pair keys, streams and hashes. The link is one note and a tie is a linear row. All values lie in one field of odd order, and bit() names those that stand for bits.
Pads of a set-up lie in one stream for each sender and receiver, as in Algorithm 6 of specs/seed-engine.md.
A play gives True if the view fixes the key or another hidden value, if a response shows on a false value, if a false input or move passes, or if a run with no cheat fails.
The view fixes a value if the rank says so, with products as further unknowns. Where the coordinator sends a value that is computed from honest state, the play fails unless the view fixes this value.
The last lines play limits 2, 3 and 5 of section 7, under all rules.
"""
import math
import sys

import numpy as np

from _coverings_signer import *

bad = []
S4, S5, S7, APART = (0, 1, 2, 3), (0, 1, 3, 4, 8), (0, 1, 2, 3, 4, 5, 6), [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
SETS = dict(second=S7, low=S5, first=S4, points=S7, packed=(0, 1, 2, 3, 4), run=S7)
FIT = dict(second={}, low=dict(T=5), first=dict(T=4, plus=MORE), points={}, packed=dict(T=5, plus=MORE), run=dict(code=[(0, 1, 3)]))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def world(n, form, C=(0, 1), dealt=False, S=None, first=None, V=None, key=None, move={}, copy=None, **fields):
    """Set-ups, key and move. first, V and key replace the honest steps. It gives None at a refusal."""
    fields = FIT[form] | dict(form=form) | (dict(plus=None, origin="deal") if dealt else {}) | fields
    L = Lead(n, C, **fields)
    p, L.S = L.p, S or SETS[form]
    L.U = L.up and L.admit(p.hash, first(L) if first else L.setup())
    if not L.U:
        return None
    L.plus = [L.admit(p.hash, L.setup("plus"))] if p.plus and L.h[8].setups[L.U]["role"] != "both" else []
    L.kid = L.deal(Dealer(n, "dealer"), L.U, copy) if dealt else (key or (lambda L: L.batch("key", p.hash, [L.U] + L.plus)))(L)
    if not L.kid:
        return None
    n.key, L.list, L.move = L.true(lambda x: x.keys[L.kid]["w"]["s"]), [L.U], None
    L.key = n.key
    if p.low:
        L.list.append(V(L) if V else L.admit(L.kid, L.setup("V", L.S)))
        L.move = L.list[1] and not dealt and L.batch("move", L.kid, L.list, L.S, **move) or None
        if not L.list[1] or not (dealt or L.move):
            return None if not n.learns(L.key) else L
    return L


def ready(L, kit=None, **q):
    """A batch of one attempt, a kit where the form takes one, and the true values."""
    p, S = L.p, q.get("S", L.S)
    att = L.batch("att", L.kid, q.pop("setups", L.list), **dict(S=S, move=L.move) | q)
    if not att:
        return None
    L.att, at = att, lambda x: x.att[att]["w"]
    L.Wform = L.true(lambda x: at(x)["W"], who=S)
    L.W = L.net.value(L.Wform)
    L.core = L.net.value(L.true(lambda x: at(x)["core"], p.f if p.low and q.get("core") else p.d, who=S))
    L.kit = None
    if p.form in ("second", "low") and not p.points:
        g = L.batch("kit", L.kid, kit or L.list, S)
        if not g:
            return None
        L.kit, L.r = (g, "kit"), L.net.value(L.true(lambda x: x.items[g, "kit"]["r"], p.f if p.low else p.d, who=S))
    return att


def attempts(L, tries=12, q={}, **how):
    """Attempts until a release is sent. It gives the outcome of the last."""
    out = {}
    for i in range(tries if L else 0):
        if not ready(L, **q):
            return out
        out = L.sign(L.att, q.get("S", L.S), "m", L.kit, **how)
        if out.get("sent") or "psi" not in out:
            return out
    return out


def runs(L, O=S7, S=(0, 3, 4), senders=S7, anew=True, **more):
    """A run of the model of Yedoma. It gives the response, if it is sent."""
    if not L or anew and not ready(L):
        return None
    for j in S:
        L.h[j].ok.add("m")
    m = L.ask(O, "run", att=L.att, msg="m", O=O, S=S, senders=senders, **more)
    for n in range(4):
        m = m and L.ask(O, "run_on", att=L.att, n=n, reply=L.add(m) if n % 2 == 0 else lambda t: L.net.value(sum((m[j][t] for j in O if j != t), Lin())))
    z = m and L.true(lambda x: x.att[L.att]["y"]) + L.key * number("c", "m", L.W)
    return z if m and L.add(m) == L.net.value(z) else None


def signs(n, form, q={}, **k):
    L = world(n, form, **k)
    if form == "run":
        return runs(L) is not None
    out = attempts(L, q=q)
    return bool(out.get("fair") and out.get("read"))


def taken(n): return not any(step == "take_profile" or step == "request" for _, step, _ in n.refused)
def stalls(form, **k): return lambda n: not signs(n, form, C=(), **k) and taken(n)
def made(form, **k): return lambda n: bool(L := world(n, form, **k)) and n.learns(L.key)
def opened(form, q={}, tries=3, how={}, **k): return lambda n: bool(L := world(n, form, **k)) and (attempts(L, tries, q, **how), n.learns(L.key))[1]
def related(n): return bool(L := world(n, "packed", dealt=True)) and (attempts(L, 3), n.learns(L.key, L.true(lambda x: x.keys[L.kid]["w"]["sp"], L.p.d + 1, -1), related=True))[1]
def ahead(form, **k): return lambda n: bool(L := world(n, form, **k)) and bool(ready(L)) and n.learns(L.Wform)
def own(form, what, **k): return lambda n: bool(L := world(n, form, **k)) and n.learns(L.h[2].keys[L.kid]["val"][what])
def unfair(n, out): return "z" in out and not out["fair"] and n.learns(out["z"])
def false(form, q={}, how={}, **k): return lambda n: bool(L := world(n, form, **k)) and unfair(n, attempts(L, q=q, **how))
def gate(**k): return lambda n: bool(L := world(n, "run", **k)) and bool(ready(L)) and n.learns(L.true(lambda x: x.att[L.att]["w"]["m"]))
def other(L, **k): return (q := Prof(**L.p.fields | k), L.profile(q))[0]
def shared(C, **k): return made("low", C=C, V=lambda L: L.admit(L.kid, L.setup("V", S5, first=L.U)), **k)
def known_V(L): return L.setup("V", L.S, run=L.pairs("other"))
def shift(n, name, to=None): return lambda r, t, e: e | {name: (e[name] + 1) % PRIME} if name in e and (to is None or t in to) else e


def again(form, q={}, **k):
    """Top on one attempt, a close, and a second batch on the same block: its top is known ahead."""
    def play(n):
        L = world(n, form, **k)
        if not L or not ready(L, **q):
            return False
        L.sign(L.att, L.S, "m", stop="top")
        core = L.h[L.S[-1]].att[L.att]["core"]
        for x in L.h:
            x.close(att=L.att)
        return bool(ready(L, **q | dict(core=core))) and n.learns(L.Wform)
    return play


def twice(n):
    """The low part opens, all restart, and the block serves again."""
    L = world(n, "second")
    ready(L)
    L.sign(L.att, L.S, "m", L.kit)
    core = L.h[3].att[L.att]["core"]
    for x in L.h:
        x.restart()
    if ready(L, core=core):
        L.sign(L.att, L.S, "n", L.kit)
    return n.learns(L.key)


def mixed(how, **k):
    """Two moves, which honest signers read apart. The coordinator reports the residues at which the hidden blinds drop out, and forms each from its view."""
    def play(n):
        L, can = world(n, "low", **k), []
        first, A = L.move, next(A for V, A in L.p.second(S5) if {0, 1} <= set(V))
        second = how != "stays" and L.batch("move", L.kid, L.list, S5)

        def fit(at, x):
            if at == "W":
                return x
            f = sum((L.h[j].att[L.att]["psi" if at == "psi" else "T"] * (weight(j, S5) * phi(A, j)) for j in S5), Lin())
            can.append(n.learns(f))
            return n.value(f)
        for _ in range(12 if how == "stays" else 0):      # a move, a batch on it, and a second move that only holder 3 passes among the honest
            L.move = L.batch("move", L.kid, L.list, S5)
            ready(L)
            L.batch("move", L.kid, L.list, S5, only=(0, 1, 3))
            if (out := L.sign(L.att, S5, "m", L.kit, lie=fit)).get("sent"):
                break
        if how == "stays":
            return unfair(n, out) and all(can)
        q, more = dict(move=first, each={3: dict(move=second)} if how == "name" else {}), dict(move=lambda j: second if j == 3 else first) if how == "told" else {}
        return unfair(n, attempts(L, q=q, lie=fit, more=more)) and all(can)
    return play


def foreign(n):
    L = world(n, "low")
    kid = L.batch("key", L.p.hash, [L.U])
    L.admit(kid, L.list[1])
    L.move = L.batch("move", kid, L.list, S5)
    return unfair(n, attempts(L))


def beside(what):
    """A second set-up for the same signers, with a move of its own."""
    def play(n):
        L = world(n, "low")
        V = [L.U, L.admit(L.kid, L.setup("V", S5))]
        move = L.batch("move", L.kid, V, S5)
        out = attempts(L, q=dict(move=move) if what == "move" else dict(kit=V))
        return unfair(n, out) or n.learns(L.key)
    return play


def hidden_signers(n):
    L = world(n, "low", parts={3: [(3, 4, 8)]})
    for j in L.C if L else ():
        L.h[j].mask_only = True
    return unfair(n, attempts(L))


def totals(n, L, can, before=lambda x: None):
    """At Verdict the coordinator sends each honest holder minus its own term if the view fixes all these terms, and else the true sum."""
    def finish(total, x, f):
        before(x)
        can.extend([n.learns(*[y.b["m"] for y in L.good], every=True)] if x is L.good[0] else [])
        return f(total=-n.value(x.b["m"]) % PRIME if can[-1] else total)
    for x in L.good:
        x.finish = lambda total, x=x, f=x.finish: finish(total, x, f)


def passed(lie, cut, j=2, fit=False, **k):
    """A key generation in which the second input of holder j lies in a part, and a gate reads it. No tie or claim binds this input. It works if all pass, and the other honest holders hold one false value.
    With fit the point of j lies off this wire. The coordinator then reports the sums that the points of the others give, and forms each from its view."""
    def play(n):
        keep, can = {}, []

        def key(L):
            rest = [x for x in L.h if x.me != j][:7]
            form = lambda x, name: times(*y) if isinstance(y := x.form(x.b, name), tuple) else y

            def told(r, t, e):
                f = {name: sum(((form(x, name) - x.b["mask"][name]) * weight(x.me, [y.me for y in rest]) for x in rest), Lin()) for name in e if name[0] in ("use", "level", "open")} if fit and t == 0 else {}
                can.extend([n.learns(*f.values(), every=True)] if f else [])
                keep[r] = keep.get(r, {}) | {name: n.value(x) for name, x in f.items()}
                return lie(r, t, e) | keep[r]
            note = lambda x: keep.update({("point", x.me): x.b["w"]["in", j, 1], ("piece", x.me): x.b["val"]["piece"]})
            if fit:
                totals(n, L, can, note)
            for x in L.good if not fit else ():
                x.finish = lambda total, x=x, f=x.finish: (note(x), f(total=total))[1]
            return L.batch("key", L.p.hash, [L.U] + L.plus, lie=told, **k)
        L = world(n, "packed", key=key, parts=cut)
        if not L or not all(can):
            return False
        rest = [x.me for x in L.good if x.me != j]
        one, two = (n.value(sum((keep["point", l] * weight(l, who) for l in who), Lin()) - keep["piece", j]) for who in (rest[:4], rest[-4:]))
        return one == two != 0
    return play


def rebuilt(n):
    def V(L):
        name = L.admit(L.kid, L.setup("V", S5))
        L.h[3].restart(lambda fam: fam[:-1] if len(fam[0][0]) > 3 else fam)
        return name
    last, C = Prof(form="low", T=5).second(S5)[-1]
    L = world(n, "low", C, V=V, move=dict(senders=tuple(sorted({3, *last}))))
    return bool(L) and n.learns(L.key)


def erased(n):
    L = world(n, "first", first=lambda L: L.setup("both"))
    L.ask(L.p.all, "erase", name=L.U)
    kid = L.batch("key", L.p.hash, [L.U])
    return bool(kid) and n.learns(L.h[2].keys[kid]["val"]["K", 0])


def fewer(n):
    L = world(n, "first", T=5, S=(0, 1, 3, 4))
    out = attempts(L)
    return "z" in out and n.learns(out["z"])


def unadmitted(salted):
    def play(n):
        L = world(n, "low")
        L.batch("move", L.kid, [L.U, known_V(L)], S5, salted=L.list if salted else None)
        return n.learns(L.key)
    return play


def early(n):
    L, got = world(n, "low"), {}
    V = L.admit(L.kid, L.setup("V", S5, early=lambda: got.update(L.ask(L.p.all, "draw_salt", kid=L.kid, setups=[L.U, L.h[8].su["name"]]) or {})))
    return bool(got) and bool(L.batch("move", L.kid, [L.U, V], S5, drawn=got)) and n.learns(L.key)


def split_setup(n):
    L = world(n, "low")
    V = L.admit(L.kid, L.setup("V", lambda j: S5 if j < 5 else (0, 1, 3, 4, 7), fill=20))
    return bool(V) and bool(L.batch("move", L.kid, [L.U, V], S5)) and n.learns(L.key)


def echo_twice(n):
    """The makers 3 and 4 of one seed cheat. Two echoes leave holders 1 and 2 with unequal copies. In a move of the key the coordinator reports the values at which the hidden blind drops out, and forms each sum from its view."""
    C, V, can = (3, 4), (0, 5, 6, 7, 8), []

    def second(L):
        who, y = L.p.all, n.rng.bytes(32)
        n.tell(y)
        b = L.ask(who, "setup_send", salts=L.ask(who, "setup_salt", prof=L.p.hash, role="V", S=S5, run=L.run, first=None))
        u = L.h[3].su
        at = lambda v: [U for U, _ in u["t"]["family"] if maker(U, 9)[0] == 3 and v not in U and v not in maker(U, 9)].index(V)
        sent = lambda to: lambda v: {j: [xor(xor(x, u["seeds"][V]), y) if j == 3 and v == to and i == at(v) else x for i, x in enumerate(b[j][v])] for j in who}
        one, two = (L.ask([j for j in who if j not in C], "setup_echo", sent=sent(to)) for to in (1, 2))
        own = L.ask(C, "setup_echo", sent=sent(None))
        if not two:
            return None
        for x in (L.h[j] for j in C):
            own[x.me][2] = H(x.runs[L.run]["keys"][2], "echo", u["name"], x.me, 2, x.both(x.su | dict(seeds=x.su["seeds"] | {V: y}), 2))
        d = L.ask(who, "setup_store", macs=lambda v: {j: own[j][v] if j in C else one[j][v] if j == 2 or (j, v) == (1, 2) else two[j][v] for j in who if j != v})

        def lie(r, t, e):
            for k in [k for k in e if k[0] == "mv"]:
                f = sum(((x.form(x.b, k) - x.b["mask"][k]) * (weight(x.me, who) * phi((3, 4, 5), x.me)) for x in L.h), Lin())
                can.extend([n.learns(f)] if t == 0 else [])
                e[k] = n.value(f)
            return e
        totals(n, L, can)
        L.batch = lambda *a, f=L.batch, **k: f(*a, **k | dict(lie=lie))
        return d and L.admit(L.kid, d[8])
    L = world(n, "low", C, V=second)
    return bool(L) and all(can) and n.value(L.true(lambda x: x.moves[L.move]["s"], L.p.f, who=(0, 1, 8)) - L.key) != 0


def dealt_elsewhere(L):
    """A dealer that a second profile names."""
    q = other(L, dealers=dict(U="other"))
    return L.dealt(Dealer(L.net, "other", True), "U", p=q, at=q)


def joined_elsewhere(L): return L.setup(p=other(L, keys=L.p.keys[:8] + ("other",)), run=L.pairs(stranger=8))


def no_plus(n):
    L = Lead(n, (0, 1), form="first", T=4, origin="deal")
    kid = L.batch("key", L.p.hash, [L.admit(L.p.hash, L.setup())])
    return bool(kid) and n.learns(L.h[2].keys[kid]["val"]["K", 0])


def owners(first, known):
    """The set-up for owners is admitted first, or it names a run whose keys are known."""
    def play(n):
        L = Lead(n, (0, 1), **FIT["first"] | dict(form="first"))
        su = {role: L.admit(L.p.hash, L.setup(role, run=L.pairs("other") if known and role == "plus" else None)) for role in (("plus", "U") if first else ("U", "plus"))}
        kid = all(su.values()) and L.batch("key", L.p.hash, [su["U"], su["plus"]])
        return bool(kid) and n.learns(L.h[2].keys[kid]["val"]["K", 0], *[L.true(lambda x: x.keys[kid]["w"]["s"])] * first)
    return play


def split_top(form, S, sums=False, odd=None, **k):
    """Each signer is told another top, or only those in 'odd' are. With sums the judge asks for the value of the wire that holder 3 tests."""
    def play(n):
        L = world(n, form, S=S, **k)
        ready(L)
        for j in S:
            L.h[j].ok.add("m")
        a = L.ask(S, "top", att=L.att, msg="m")
        L.ask(S, "low", att=L.att, W=lambda j: (L.add(a) + (j if odd is None else j in odd)) % PRIME, tag=lambda t: L.toward(a, t, 1) if form == "packed" else None)
        if form == "points":
            m = L.ask(S, "mask", att=L.att, psi=1, rest=lambda j: [j] * L.p.more, kit=None)
            L.ask(S, "points", att=L.att, macs=lambda t: {j: m[j][t] for j in S if j != t})
        if sums:
            at, W = L.h[3].att[L.att], (L.add(a) + 3) % PRIME
            low = [L.true(lambda x: x.att[L.att]["w"][k], who=S) - L.key * number("c", "m", W, *k[1:]) for k in [("x", i) for i in range(L.p.more)]]
            wires = [L.Wform, L.true(lambda x: x.att[L.att]["w"]["core"], who=S) - L.key * at["c"]] + low
            return not n.learns(*wires[1:]) and n.learns(sum((x * number("chi", at["d"], i) for i, x in enumerate(wires)), Lin()))
        return n.learns(L.key)
    return play


def forged(at, x):
    """A false low part, and for each signer a line through zero and its own point."""
    if at == "psi":
        return x + 1
    return {j: (at[2] * (j + 1) * inv(at[1] + 1) % PRIME, m) for j, (_, m) in x.items()} if at[0] == "points" else x


def two_requests(first=S7, **k):
    """The top opens on one message among four, and five others answer a second request on another message. 'first' is the O of the first request."""
    def play(n):
        L = world(n, "run", **k)
        ready(L)
        L.h[3].ok.add("a")
        L.ask((0, 1, 3, 4), "run", att=L.att, msg="a", O=first, S=(0, 1, 3), senders=(0, 1, 3, 4))
        O = (0, 1, 2, 5, 6, 7, 8)
        return n.learns(L.Wform) and runs(L, O, (0, 1, 2), O, anew=False) is not None
    return play


def carried(n):
    """A close after Top, and attempts on the same block under a second set-up."""
    L = world(n, "low")
    q = dict.fromkeys(("setups", "kit"), [L.U, L.admit(L.kid, L.setup("V", S5))])
    for _ in range(12):
        ready(L)
        L.sign(L.att, L.S, "m", stop="top")
        core = L.h[3].att[L.att]["core"]
        for x in L.h:
            x.close(att=L.att)
        out = attempts(L, 1, q | dict(core=core))
        if out.get("sent") or not out:
            return unfair(n, out) or n.learns(L.key)


def halved(n, reading=None):
    """A block of four honest signers is carried into an attempt of the cheaters with two of them, and then into one with the other two. It opens under two challenges."""
    L, sets, atts = world(n, "first", reading=reading), ((0, 1, 5, 6), (0, 1, 2, 3)), []
    first = ready(L, S=(2, 3, 5, 6))
    core = L.h[2].att[first]["core"]
    for S in sets:
        for j in (2, 3, 5, 6) if reading else S[2:]:
            L.h[j].close(att=first)
        atts.append(ready(L, S=S, core=core))
        if not atts[-1]:
            return False
    for att, S in zip(atts, sets):
        L.sign(att, S, "m")
    return n.learns(L.key)


def outsider(n):
    """A corrupt helper takes the place of a signer, with a record of the move. The first three signers are the cheaters and holder 1, which lies in each member over them."""
    L, S = world(n, "low", (0, 2), rule="turned"), (0, 1, 2, 3, 4)
    L.h[2].moves[L.move] = dict(L.h[0].moves[L.move], s=Lin(), gam=Lin())
    return unfair(n, attempts(L, q=dict(S=S), lie=lambda at, x: x + (at == "psi")))


def elsewhere(n):
    """A move and attempts for other signers than those of the second set-up."""
    L = world(n, "low")
    L.S = (0, 1, 2, 5, 6)
    L.move = L.batch("move", L.kid, L.list, L.S)
    return bool(L.move) and unfair(n, attempts(L, lie=lambda at, x: x + (at == "psi")))


def unasked(form):
    """The top opens though an honest signer or approver has not approved."""
    def play(n):
        L = world(n, form, fixed=form == "run")
        ready(L)
        if form == "run":
            L.ask((0, 1, 2, 5), "run", att=L.att, msg="m", O=S7, S=(3, 4, 6), senders=(0, 1, 2, 5))
        else:
            L.sign(L.att, L.S[:-1], "m", stop="top")
        return n.learns(L.Wform)
    return play


def lasts(n):
    """A restart, a refused request and a carried block on the second family."""
    L = world(n, "low")
    for x in L.h:
        x.restart()
    for _ in range(20):
        ready(L)
        core = L.h[8].att[L.att]["core"]
        for x in L.h:
            x.close(att=L.att)
        L.batch("att", L.kid, L.list, S=S5, move=b"none", core=core, cheat=False)
        out = attempts(L, 1, dict(core=core))
        if out.get("fair") and out.get("read"):
            return not n.learns(L.key)


def bare(S):
    """Step 8 by points among the signers S, on a false low part. The cheaters send the points that fit zero and three honest points, under their own MACs."""
    def play(n):
        L = world(n, "points", T=len(S), S=S)

        def lie(at, x):
            if at in ("W", "psi"):
                return x + (at == "psi")
            seen = {j: y for j, (y, _) in x.items() if j not in L.C} | ({} if at[1] in L.C else {at[1]: at[2]})
            who = sorted(seen)[:3]
            fit = {j: sum(seen[l] * weight(l, [-1] + who, j + 1) for l in who) % PRIME for j in L.C if j != at[1]}
            return x | {j: (y, L.h[j].mac(L.h[j].att[L.att], j, at[1], "point", y)) for j, y in fit.items()}
        return unfair(n, attempts(L, lie=lie))
    return play


def stopped(n):
    """One helper sends false echoes in a second set-up, and then false terms at the Verdict of a move."""
    L = world(n, "low", (7,))
    x, had = L.h[7], [(len(y.setups), len(y.moves)) for y in L.good]
    echo, send = x.setup_echo, x.send
    x.setup_echo, x.send = lambda sent: dict.fromkeys(echo(sent=sent), bytes(32)), lambda b: {k: v + 1 for k, v in send(b).items()}
    none = not L.setup("V", S5) and not L.batch("move", L.kid, L.list, S5)
    return none and had == [(len(y.setups), len(y.moves)) for y in L.good] and {(s, r) for _, s, r in n.refused} == {("setup_store", "echo"), ("finish", "own pass")}


def small_fits(n, q=8380417, count=2000):
    """A form on two slots at degree ten among 25, with the points of ten holders known, so that a ratio ties its slots. Gives the sets on which two pairs in [-4, 4] fit."""
    ratio = lambda U: math.prod((-1 - int(u)) * pow(-int(u), -1, q) for u in U) % q
    return sum(any((a * ratio(U) + 8) % q <= 16 for a in range(1, 9)) for U in (n.rng.choice(25, 10, replace=False) + 1 for _ in range(count)))


def at_size(n, checks=140, q=8380417):
    """s2 of ML-DSA-65 is dealt at degree two. Each check shows the bare point of the enclosed holder, one element of eleven residues, whose terms in x and psi are known. Gives the coefficients that are found."""
    s2, a, b = n.rng.integers(-4, 5, 1536), n.rng.integers(0, q, 1536), n.rng.integers(0, q, 1536)
    point, rows = lambda j: (s2 + a * j + b * j * j) % q, []
    for _ in range(checks):
        c = np.zeros(256, np.int64)
        c[n.rng.choice(256, 49, replace=False)] = n.rng.choice([-1, 1], 49)
        times_c = np.array([np.concatenate([-c[256 - i:], c[:256 - i]]) for i in range(256)]).T
        chi = n.rng.integers(0, q, (11, 6, 256))
        shown = (chi.reshape(11, -1) * (16 * (point(3).reshape(6, 256) @ times_c.T) % q).ravel() % q).sum(1) % q
        rows.append(np.column_stack([(16 * (chi @ times_c) % q).reshape(11, -1), shown]))
    R = np.vstack(rows)
    for i in range(1536):
        k = i + int(np.argmax(R[i:, i] != 0)) if i < len(R) else i
        if k >= len(R) or not R[k, i]:
            return 0
        R[[i, k]] = R[[k, i]]
        R[i] = R[i] * pow(int(R[i, i]), -1, q) % q
        R[i + 1:, i:] = (R[i + 1:, i:] - R[i + 1:, i:i + 1] * R[i, i:]) % q
    x = np.zeros(1536, np.int64)
    for i in range(1535, -1, -1):
        x[i] = (R[i, -1] - (R[i, i + 1:-1] * x[i + 1:] % q).sum()) % q
    return int(((3 * point(1) - 3 * point(2) + x - s2) % q == 0).sum())


def later(C):
    """A move that nobody passes, with no cheater. All erase the second seeds. Then the pair keys of the holders C leak."""
    def play(n):
        L = Lead(n, (), form="low", T=5)
        U = L.admit(L.p.hash, L.setup())
        kid = L.batch("key", L.p.hash, [U])
        V, key = L.admit(kid, L.setup("V", S5)), L.true(lambda x: x.keys[kid]["w"]["s"])
        L.batch("move", kid, [U, V], S5, lie=shift(n, ("mv", "s")))
        L.ask(L.p.all, "erase", name=V)
        gone = not any(x.moves or x.setups[V]["seeds"] for x in L.h) and not n.learns(key)
        n.tell(*[k for j in C for k in L.h[j].runs[L.run]["keys"].values()])
        return gone and n.learns(key)
    return play


def named_value(C):
    """A key generation ends at the public value of an earlier key. The coordinator reports this value, and forms the sums of Verdict from its view."""
    def play(n):
        L, can = world(n, "second", C, program=("public key",)), []
        t = L.h[8].keys[L.kid]["val"]["t"]
        totals(n, L, can)
        kid = L.batch("key", L.p.hash, [L.U], lie=lambda r, v, e: e | {k: t for k in e if k == ("t",)})
        return bool(kid) and kid != L.kid and all(can) and all(x.keys[kid]["val"]["t"] == t for x in L.good)
    return play


def one_more(kind, form, **q): return lambda n: bool(L := world(n, form)) and (L.batch(kind, L.kid, L.list, **dict(S=L.S) | q), n.learns(L.key))[1]
def ran(fixed=False, **k): return lambda n: runs(world(n, "run", (), fixed=fixed), **k) is None and taken(n) and not any(s == "run" for _, s, _ in n.refused)


PART, OFF = {1: [(5, 6, 7), (3, 4, 8)]}, (0, 1, 3, 4, 5, 6, 7)
TABLE = [
    ("form", "no step 8 by points on a second family: the key, on a dealt key", [opened("low", C=(0, 7), dealt=True, program=("points",))]),
    ("sizes, panel with products, window", "M of 2d + 1: an honest run fails", [stalls("first", M=6, q=dict(pre=tuple(range(6))))]),
    ("fold", "no fold only among 3d + 1: an honest run fails", [stalls("second", fold=False)]),
    ("T above d, holders of dithers, openers, keepers", "T above d: the key, on a dealt key", [opened("first", dealt=True, T=3, S=(0, 1, 2))]),
    ("T above 2d", "T above 2d: an honest run fails", [stalls("second", T=6, S=S7[:6])]),
    ("T above 2d", "the same, with bare points among d + f signers: a response on a false low part", [bare((0, 1, 3, 4, 5))]),
    ("T for packed, packed senders", "T and senders for a packed Low: an honest run fails", [stalls("packed", T=4, S=S4)]),
    ("packed senders", "senders for a packed Low: the same", [stalls("packed", short=dict(bare=1))]),
    ("rising", "no member twice: the key at the low part, since the masks of the dealers' bits cancel", [opened("second", U=[LINES[0]] + LINES)]),
    ("member size", "members of d holders: an honest run fails", [stalls("second", U=sorted([(0, 1, 2, 8)] + LINES[1:]))]),
    ("covering", "each pair lies in a member: the key", [made("second", U=LINES[1:])]),
    ("good", "good members: the key, on dealers in one member; a gate, on a run in one member", [opened("second", code=[(0, 1, 2)]), gate(code=[(0, 1, 2)])]),
    ("exact ranks", "ranks modulo the prime, where the column of a fourth dealer is the prime: the key, on a map and on a code that follows the request", [opened("second", free=x, code=[(0, 1, 2, 3)], columns=(1, 1, 1, PRIME)) for x in (False, True)]),
    ("free code", "a code that follows the request: the key, on d dealers", [opened("second", free=True)]),
    ("named, good", "a named member over the leaders: the key", [opened("second", leaders=(0, 1), named=(0, 1, 5))]),
    ("groups", "each member gives a piece to a leader: the key; a gate", [opened("second", leaders=(2, 3), named=(2, 3, 7), groups="cut"), gate(groups="cut")]),
    ("T for V", "T above 2f on a second family: an honest run fails", [stalls("low", T=4, S=S5[:4])]),
    ("V size", "members of at most d' holders: an honest run fails", [stalls("low", rule="large")]),
    ("V signers, V sets", "at most f signers in a member, with the size of its set: an honest run fails", [stalls("low", rule="signers")]),
    ("V covers", "each pair lies in a member of the second family: the key", [made("low", rule="misses")]),
    ("V rising", "no member of the second family twice, for a binary top: a top that is known ahead; a response on a false top", [ahead("low", rule="twice"), false("low", rule="twice", how=dict(lie=lambda at, x: x + (at == "W")))]),
    ("V sets", "the set of a member holds its signers: an honest run fails", [stalls("low", rule="sets")]),
    ("separates", "the family of owners separates: a tag key", [own("first", ("K", 0), plus=LINES)]),
    ("plus named", "a family of owners is named: the same", [own("first", ("K", 0), plus=None)]),
    ("Z size", "at most d parties miss a part: an honest run fails", [stalls("second", parts={2: [(0, 1, 2, 3)]})]),
    ("L1", "(L1): an honest run fails", [stalls("low", program=("low factor",))]),
    ("L3", "(L3): an honest run fails", [stalls("low", program=("mixed output",))]),
    ("owned tags", "owned tag keys: a tag key", [own("first", ("K", 0), program=("plain tags",))]),
    ("owned masks", "owned masks: a piece of the key", [own("packed", "piece", program=("plain masks",))]),
    ("one kind", "masks of one kind: the same", [own("packed", "piece", program=("two kinds",))]),
    ("O3", "(O3): the same", [own("packed", "piece", program=("plain link",))]),
    ("U2", "(U2): an honest run fails", [stalls("second", program=("scaled",), parts={2: [(3, 4, 5)]})]),
    ("lasting tags", "lasting tag keys: a tag key", [lambda n: bool(L := world(n, "packed", program=("fresh tags",))) and bool(ready(L)) and n.learns(L.h[2].att[L.att]["val"]["K", 1])]),
    ("S at a setup, S admitted", "an admitted S at set-up and move: the key, from a member that holds six helpers", [made("low", C=(0, 5), S=(6, 7, 8))]),
    ("run on the list, list at admission", "a run of pair keys on the own list, at join and admission: the key", [made("second", first=lambda L: L.setup(run=L.pairs(stranger=8)))]),
    ("form terms, admitted terms", "the family is formed: the key", [made("second", first=lambda L: L.setup(family=[(U, U) for U in LINES[1:]]))]),
    ("admitted terms", "terms of an admitted set-up: the key, on a family for one cheater", [made("second", C=(0, 3), first=lambda L: L.setup(p=other(L, f=1, U=APART, code=[(0, 3, 6)])))]),
    ("admitted terms, list at admission", "the holders in the terms, with the list of the run: the key", [made("second", first=joined_elsewhere)]),
    ("each step once", "a set-up answers each step once: a false move of the key passes", [echo_twice]),
    ("labels name the set-up", "steps name their set-up: the key", [shared(C) for C in ((0, 8), (1, 3), (3, 4))]),
    ("named dealer, dealer at admission", "the profile names the dealer, at deal and admission: the key", [made("low", V=lambda L: L.admit(L.kid, L.dealt(Dealer(L.net, "other", True), "V", S5)))]),
    ("dealer at admission", "the same at admission, on a deal under another profile: the key", [made("second", first=dealt_elsewhere)]),
    ("terms of a deal, seeds of a deal, erased seed", "terms and seeds of a dealt set-up: the key",
     [made("second", C=(0, 3), dealers=dict(U="d"), first=lambda L: L.dealt(Dealer(L.net, "d"), "U", p=Prof(f=1, U=APART)))]),
    ("origin of a run", "the origin of a run: the key", [made("second", first=lambda L: L.setup(run=L.pairs("other")))]),
    ("origin of the key", "no key generation without a family of owners: a tag key", [no_plus]),
    ("one run, origin of a run", "one run of pair keys: the key; a tag key", [made("low", V=lambda L: L.admit(L.kid, known_V(L))), owners(False, True)]),
    ("profile of a deal", "the profile of a deal: the key", [opened("points", dealt=True, copy=Prof())]),
    ("degree d", "a dealt key at degree d: the key", [opened("points", dealt=True)]),
    ("packed degree", "a dealt packed form: a relation between its slots", [related]),
    ("stored family", "the family of stored seeds: the key", [rebuilt]),
    ("erased seed", "an erased seed: a tag key", [erased]),
    ("restart", "no item outlasts a restart: the key, on a spent block that comes back free", [twice]),
    ("admitted", "admitted set-ups at the salt: the key", [unadmitted(False)]),
    ("setups of the salt", "the set-ups of the salt: the key", [unadmitted(True)]),
    ("roles of setups", "one set-up for each role: a tag key", [own("first", ("K", 0), key=lambda L: L.batch("key", L.p.hash, [L.U]))]),
    ("S admitted", "S has T members: a response on two honest approvals in place of three", [fewer]),
    ("turn", "a listed turn: the key", [opened("second", C=C, code=[(1, 2, 3), (2, 3, 4)], q=dict(turn=turn)) for C, turn in (((3, 4), 2), ((0, 1), -1))]),
    ("form dealers", "dealers from the map: the key", [opened("second", q=dict(dealers=(0, 1, 2)))]),
    ("panel with products", "2d + 1 senders for products: an honest run fails", [stalls("second", short=dict(wide=1))]),
    ("window", "2d + 1 senders for a tag: the key", [opened(f, q=dict(windows=[(0, 1, 3, 4, 5), S7])) for f in ("first", "packed")]),
    ("narrow panel", "d + 1 senders for Open: an honest run fails", [stalls("second", short=dict(narrow=1))]),
    ("senders of a move", "d' + 1 senders for a move: the key", [made("low", move=dict(senders=(0, 1, 2, 5, 6))), made("low", move=dict(senders=(0, 1, 2, 5)))]),
    ("senders of a gate", "d + 1 senders for a gate: an honest run fails", [stalls("run", short=dict(gate=1))]),
    ("holders of dithers", "d + 1 holders of dithers: a top that is known ahead", [again("second", dict(dither=(0, 1, 2)))]),
    ("openers", "d + 1 openers: the key, on a dealt key", [opened("first", dealt=True, short=dict(openers=1))]),
    ("keepers", "d + 1 keepers: a response on a false low part", [false("second", short=dict(keepers=1), how=dict(lie=lambda at, x: x + (at == "psi")))]),
    ("U1", "(U1): a false input passes", [passed(shift(0, ("in", 2, 1)), {1: [(2, 3, 4)]})]),
    ("low part", "f signers in a part under a low mask: a response on false values", [hidden_signers]),
    ("no hash in place", "no hash in place of replies, also at the sender: a false input passes", [passed(lambda r, t, e: e | dict(hash=0 if r == 1 else None), PART)]),
    ("chain reads hashes", "the chain reads the hashes: a false input of the enclosed holder passes", [passed(shift(0, ("in", 2, 1)), PART, fit=True)]),
    ("carried S, carried openers", "the S of a carried block with its openers, in the first kind: the key", [halved]),
    ("move kid", "a move of this key: a response that was tested on another key", [foreign]),
    ("name move", "the name hashes the move: a response on false values", [mixed("name")]),
    ("move from the record", "the move from the record, with no move in the digest: the same", [mixed("told")]),
    ("a move stays", "a move replaces no other: the same", [mixed("stays")]),
    ("own pass", "a move is stored at a pass: the same", [false("low", move=dict(lie=shift(0, ("mv", "s"))))]),
    ("all of a free O", "all of a free O send Top: a top on one message and a response on another", [two_requests()]),
    ("O of the batch", "a fixed O is that of the batch: the same", [two_requests(fixed=True)]),
    ("senders of Top", "d + 1 senders for Top, on a fixed O: an honest run fails", [ran(True, senders=(0, 3, 4))]),
    ("senders hold S", "the senders of Top hold S, on a fixed O: a top with no approval", [unasked("run")]),
    ("tag before Low", "the tag on the top before a packed Low: the key", [split_top("packed", (3, 4, 5, 6, 7))]),
    ("MACs before points", "MACs on the digest before the points: a sum on blocks that did not open", [split_top("points", OFF, True, more=13)]),
    ("MACs before points", "the same on two blocks of five places and five of one, so that five sums meet four shut places: the key", [split_top("points", OFF, odd=(3, 4), more=14, blocks=[0] * 5 + [1, 2, 3] + [4] * 5 + [5, 6])]),
    ("MAC on a point", "a MAC on each point: a response on a false low part", [false("points", how=dict(lie=forged))]),
    ("all send Top", "all of S send Top: a top before the last approval", [unasked("packed")]),
    ("size of O", "the size of a free O: a top on one message and a response on another", [two_requests((0, 1, 3, 4))]),
    ("panels of a run", "panels of a run from the profile: an honest run fails", [ran(panel=(0, 1, 2))]),
    ("S of the setup", "the S of the second set-up: a response on a false low part", [elsewhere]),
    ("move S, S of the setup", "the S of a move, with that of the second set-up: a response on a false low part", [outsider]),
    ("form parts", "parts from the profile, on a set Z of eight: a false input of the enclosed holder passes", [passed(lambda r, t, e: e, PART, fit=True, Z={1: [(0, 1, 3, 4, 5, 6, 7, 8), (2,)]})]),
    ("preparers", "M preparers: an honest run fails", [lambda n: not (L := world(n, "low", ())).batch("move", L.kid, L.list, S5, pre=(0, 1, 2, 3, 4, 5, 8)) and taken(n)]),
]
IDLE = [
    ("named", "the named member alone", [opened("second", leaders=(0, 1, 3), named=(3, 4, 5))]),
    ("one run", "one run alone", [opened("low", V=lambda L: L.admit(L.kid, L.setup("V", S5, run=L.pairs())))]),
    ("first is U", "a first set-up on the first family", [owners(True, False)]),
    ("dealers prepare", "dealers are preparers", [opened("first", M=8, S=(0, 1, 2, 4), q=dict(pre=(0, 1, 2, 4, 5, 6, 7, 8)))]),
    ("a deal in the profile", "a deal in the profile", [opened("second", dealt=True, origin="run")]),
    ("role", "a role of the profile", [made("second", first=lambda L: L.setup("both"))]),
    ("name terms", "the terms in the name, beside the echo", [split_setup]),
    ("stored first, admitted", "a set-up is stored before the salt", [early]),
    ("program", "a program of the profile", [one_more("move", "second")]),
    ("carried setups, move setups", "the set-ups of a carried block", [carried]),
    ("carried S", "the S of a carried block alone", [halved]),
    ("carried openers", "its openers alone", [halved]),
    ("empty move", "an empty field for the move", [opened("second", q=dict(move=b"x"))]),
    ("move S", "the S of a move alone", [outsider]),
    ("move setups", "the set-ups of a move", [beside("move")]),
    ("kit setups", "the set-ups of a kit", [beside("kit")]),
    ("S at a setup, S admitted", "an admitted S, for the key, on a rule that caps the size of members", [made("low", C=(0, 5), S=(6, 7, 8), rule="capped")]),
    ("MACs before points", "MACs before the points, for the key, on equal blocks of two places", [split_top("points", S, odd=odd, more=13) for S in (OFF, tuple(range(2, 9))) for odd in [None, *combinations(S[2:], 1), *combinations(S[2:], 2)]]),
    ("T above 2d", "T above 2d, for bare points among d + f + 1 signers", [bare((0, 1, 3, 4, 5, 6))]),
    ("V rising", "the test on a member of the second family twice, for the key from its move, which is on residues", [made("low", rule="twice")]),
    ("move from the record", "the move from the record, if the digest reads the move that is told", [mixed("told", reading="the digest reads the move")]),
    ("labels name the set-up", "steps that name their set-up, if each pad names its set", [shared(C, reading="pads name sets") for C in ((0, 8), (1, 3), (3, 4))]),
    ("packed degree", "the degree of a dealt packed form, for a key of uniform values", [opened("packed", dealt=True)]),
    ("openers", "d + 1 openers, for a generated key", [opened("first", short=dict(openers=1))]),
    ("chain reads hashes", "the hashes in the chain, for an input of a holder that is not enclosed", [passed(shift(0, ("in", 4, 1)), {1: [(5, 6, 7), (2, 3, 8)]}, 4, True)]),
    ("form parts", "parts from the profile, for the same input", [passed(lambda r, t, e: e, PART, 4, True, Z={1: [(0, 1, 2, 3, 5, 6, 7, 8), (4,)]})]),
    ("carried S, carried openers", "the S and openers of a carried block, if all signers of the block lock it", [lambda n: halved(n, "all signers of a block lock")]),
]
SOUND = [own("first", ("K", 0)), own("packed", "piece"), gate(), ahead("low"), again("second"), related, passed(shift(0, ("in", 2, 1)), PART),
         lambda n: bool(L := world(n, "packed")) and (attempts(L), n.learns(*[L.h[2].keys[L.kid]["val"]["K", i] for i in range(2)]))[1]]
SOUND += [false(form, how=dict(lie=lambda at, x, k=k: x + 1 if at == k else x)) for form in FORMS[:5] for k in ("W", "psi", "D")[:2 + (form in FORMS[:2])]] + [bare(OFF)]
LIMITS = [
    ("limit 2: one helper stops a second set-up and a move", stopped, True),
    ("limit 3: after a move that nobody passes, the pair keys of three signers on a line rebuild erased seeds and give the key", later((0, 4, 8)), True),
    ("control: three holders on a line and in a member of the second family", later((0, 1, 2)), False),
    ("limit 5: three cheaters on no line end a key generation at the public value of an earlier key", named_value((0, 1, 3)), True),
    ("control: two cheaters", named_value((0, 1)), False),
]
HONEST = [lasts, lambda n: runs(L := world(n, "run", fixed=True), senders=(0, 3, 4, 5)) is not None and not n.learns(L.key)] + [lambda n, f=f, k=k: signs(n, f, **k) and not n.learns(n.key) for f, k in [(f, {}) for f in FORMS] + [(f, dict(dealt=True)) for f in FORMS[:5]] + [
    ("points", dict(more=13)), ("low", dict(rule="turned")), ("second", dict(leaders=(0, 1), named=(0, 1, 2))), ("second", dict(free=True, code=[(0, 1, 2, 3)])), ("first", dict(first=lambda L: L.setup("both"))), ("packed", dict(parts=PART | {2: [(0, 1, 2), (3, 4, 5)]})),
    ("low", dict(parts={1: [(5, 6, 7)], 2: [(3, 4, 8), (0, 1, 2)], 3: [(2, 3, 4)]})), ("low", dict(dealers=dict(V="d"), V=lambda L: L.admit(L.kid, L.dealt(Dealer(L.net, "d"), "V", S5))))]]

if __name__ == "__main__":
    controls(check, TABLE, IDLE, HONEST, World)
    check("control: on profiles that meet all tests the same reads and false replies give nothing: %d of %d" % (got := sum(bool(play(World(i))) for i, play in enumerate(SOUND)), len(SOUND)), got == 0)
    check("control: with no fold an honest run ends well among 3d + 1, at degree two", signs(World(), "second", C=(), N=7, M=7, T=5, S=tuple(range(5)), d=2, U=list(combinations(range(7), 2)), fold=False))
    check("the relation of a packed form at degree ten modulo q leaves a second pair in [-4, 4] on %d of 2000 sets" % (got := small_fits(World())), got == 0)
    check("at full size 140 bare points of the enclosed holder give %d of 1536 coefficients of a key of degree f by elimination, and 139 give %d" % (got := (at_size(World()), at_size(World(), 139))), got == (1536, 0))
    for text, play, works in LIMITS:
        check("%s: %s" % (text, "works" if (out := bool(play(World()))) else "does not work"), out == works)
    print("%d plays in %d rows that work, and %d idle rows" % (sum(len(x[2]) for x in TABLE), len(TABLE), len(IDLE)))
    sys.exit(1 if bad else 0)
