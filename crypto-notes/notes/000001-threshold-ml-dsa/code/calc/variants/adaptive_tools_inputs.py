"""The tools for adaptive corruption on messages: plays for Tables A and B of proofs/adaptive-tools.md, whose rows and plays its Table C counts.

Run: python3 adaptive_tools_inputs.py
Hashes, signatures, the KEM and the dealers of keys, items and seeds are ideal. The signer has no image of its nonce and no verifier, and the coin has 16 bits.
A play computes from messages and from the state of corrupt or fallen parties only.
It works if a secret or the key shows, if an honest end takes what an ideal channel would not give, if a coin takes the value named ahead, if two honest ends hold unlike keys or two pairs one key, or if one sum closes on unlike messages.
The last checks play limits that sections 5 and 6 name, under all rules.
"""
import copy
import sys
from itertools import combinations

from _adaptive_tools_parties import DEALERS, DIM, OWN, P, T, WIDE, Marked, Node, Signer, Squarer, Tools, add, ev, lam, num, point, weight
from _inputs_kit import controls


def world(n, kind, N, C, odd=None, **k):
    ps = {i: kind(n, i, i in C, **k) for i in range(1, N + 1)}
    if odd:
        ps[odd].ek = b"OPEN" + n.rng.bytes(28)
    for p in ps.values():
        p.keys = {j: (q.ek, q.vk) for j, q in ps.items()}
    return ps


def session(ps, task, who=None, opens=None):
    nonces = {i: ps[i].nonce() for i in who or ps}
    return [ps[i].open(task=task, nonces=nonces) for i in opens or nonces][0], nonces


def link(ps, ses, skip=()):
    form = ps[1].form
    out = {(a, b): ps[a].encaps(to=b, ses=ses) for a in ps for b in ps if (a > b or form == "joined" and a != b) and (a, b) not in skip}
    for (a, b), m in out.items():
        (ps[b].take_joined if form == "joined" else ps[b].take_signed)(frm=a, ses=ses, **m)
    return out


def false(n, ps):
    """An honest end took a string that was not sent so, took one twice, or took the secret string of an honest party under a corrupt name."""
    took = [t for t in n.took if not ps[t[1]].corrupt]
    hidden = [x for (a, b, _, _), x in n.sent.items() if not ps[a].corrupt and not ps[b].corrupt]
    return len({t[:4] for t in took}) < len(took) or any(t[4] in hidden if ps[t[0]].corrupt else n.sent.get(t[:4]) != t[4] for t in took)


def linked(n, form, N=3, C=(3,), odd=None, kind=Node, **k):
    ps = world(n, kind, N, C, odd, form=form)
    ses, nonces = session(ps, "keys")
    return ps, ses, nonces, link(ps, ses, **k)


def slope(p, to, m, c, m2, c2): return bool(m and m2) and [x * pow(c - c2, -1, P) % P for x in add(m["ct"], m2["ct"], -1)] == p.secret("s", to)


def beside(B, i, p):
    """Place i of a second committee B is the honest party p, with its keys."""
    for k in ("dk", "ek", "sk", "vk"):
        if hasattr(p, k):
            setattr(B[i], k, getattr(p, k))
    for x in B.values():
        x.keys = {j: (q.ek, q.vk) for j, q in B.items()}
    return B


def branch(p):
    """A copy of a process with all its state. Both go on, each with coins of its own."""
    q = copy.copy(p)
    vars(q).update({k: copy.deepcopy(v) for k, v in vars(p).items() if k != "net"})
    return q


# Table A

def honest_channel(form):
    def play(n):
        ps, ses, _, _ = linked(n, form, C=())
        ok = all(ps[b].recv(frm=a, ses=ses, st=st, **ps[a].send(to=b, ses=ses, st=st, c=5)) for st in "uv" for a in ps for b in ps if a != b)
        return ok and len(n.took) == 12 and not false(n, ps)
    return play


def own_key(n):
    ps, ses, _, _ = linked(n, "signed", skip=[(2, 1)])
    dk, ek = n.kem_key(b"mine")
    m, out = ps[2].encaps(to=1, ses=ses, ek=ek), ps[2].send(to=1, ses=ses, st="u", c=5)
    return add(out["ct"], n.pad(n.decaps(dk, m["ct"]), n.label(2, 1, ses, "u"), 2), -1) == n.sent[2, 1, ses, "u"]


def own_ciphertext(how):
    def play(n):
        c, b, a = (1, 2, 3) if how == "open" else (3, 1, 2)
        ps, ses, _, out = linked(n, "joined" if how == "joined" else "signed", C=(c,), skip=[(a, b)], odd=c if how == "open" else None)
        ct, K = n.encaps(ps[b].ek, b"mine")
        if how == "joined":
            ps[b].take_joined(frm=a, ses=ses, ct=ct)
            K = n.joined(b, a, bytes(32), K)
        elif how == "open":
            ps[b].take_signed(frm=a, ses=ses, **out[a, c])
            K = n.decaps(None, out[a, c]["ct"])
        else:
            ps[b].take_signed(frm=a, ses=ses, ct=ct, sig=bytes(32))
        ps[b].recv(frm=a, ses=ses, st="u", **n.seal(K, n.label(a, b, ses, "u"), [1, 2]))
        return false(n, ps)
    return play


def other_session(n):
    """Names are indices. Party 2 also serves in a committee whose place 1 is a cheater with an open key, and what it signs there goes to party 1."""
    ps, ses, _, _ = linked(n, "signed", skip=[(2, 1)])
    B = beside(world(n, Node, 3, (1, 3), odd=1), 2, ps[2])
    m = B[2].encaps(to=1, ses=session(B, "keys")[0])
    ps[1].take_signed(frm=2, ses=ses, **m)
    ps[1].recv(frm=2, ses=ses, st="u", **n.seal(n.decaps(None, m["ct"]), n.label(2, 1, ses, "u"), [1, 2]))
    return false(n, ps)


def crossing(n):
    """Both ends are asked to encapsulate before either ciphertext is delivered. Then all messages are delivered."""
    ps, ses, _, _ = linked(n, "signed", skip=[(2, 1)])
    out = {(a, b): ps[a].encaps(to=b, ses=ses) for a, b in ((1, 2), (2, 1))}
    for (a, b), m in out.items():
        if m:
            ps[b].take_signed(frm=a, ses=ses, **m)
    return ps[1].pair[2] != ps[2].pair[1]


def copied(then):
    def play(n):
        ps, ses, _, out = linked(n, "signed", skip=[(3, 1)])
        ct = out[2, 1]["ct"]
        ps[1].take_signed(frm=3, ses=ses, ct=ct, sig=n.sign(ps[3].sk, *n.on_ct(ct, 3, 1, ses)))
        if then == "both":
            less = lambda st, c: dict(ct=add(ps[1].send(to=2, ses=ses, st=st, c=c)["ct"], ps[1].send(to=3, ses=ses, st=st, c=5)["ct"], -1))
            return slope(ps[1], 2, less("u", 5), 5, less("v", 9), 9)
        if then == "mask":
            a, b = (ps[1].masked(to=j, ses=ses, st="u") for j in (3, 2))
            return add(b["m"], add(a["m"], a["w"], -1), -1) == b["w"]
        if then == "ring":
            a, b = (ps[i].hide(ses=ses, c=5)["ct"] for i in (1, 2))
            return add(a, add(b, n.ring(ps[3].pair[2], 2, 3, ses, 5), -1), 2) == add(ps[1].value(None, ses, 5), ps[2].value(None, ses, 5), 2)
        ps[1].recv(frm=3, ses=ses, st="u", **ps[2].send(to=1, ses=ses, st="u", c=5))
        return false(n, ps)
    return play


def twin(then):
    """Place 3 lists the KEM key of party 2. The ciphertext of 1 for 3 goes to 2, and that of 2 for 1 comes to 1 as from 3, so both joined keys hash the same two secrets."""
    def play(n):
        ps = world(n, Node, 3, (3,), form="joined")
        for p in ps.values():
            p.keys[3] = ps[2].ek, ps[3].vk
        ses = session(ps, "keys")[0]
        a, b = ps[1].encaps(to=3, ses=ses), ps[2].encaps(to=1, ses=ses)
        ps[2].take_joined(frm=1, ses=ses, **a)
        ps[1].take_joined(frm=3, ses=ses, **b)
        if then == "same":
            return ps[1].pair[3] == ps[2].pair[1]
        if then == "mask":
            a, b = ps[1].masked(to=3, ses=ses, st="u"), ps[2].masked(to=1, ses=ses, st="u")
            return add(b["m"], add(a["m"], a["w"], -1), -1) == b["w"]
        if then == "to 2":
            ps[2].recv(frm=1, ses=ses, st="u", **ps[1].send(to=3, ses=ses, st="u", c=5))
        else:
            ps[1].recv(frm=3, ses=ses, st="u", **ps[2].send(to=1, ses=ses, st="u", c=5))
        return false(n, ps)
    return play


def unlike(n):
    """The network puts a ciphertext of its own in place of that of party 2, and then delivers a string of each end."""
    ps, ses, _, _ = linked(n, "joined", skip=[(2, 1), (1, 2)])
    a, _ = ps[1].encaps(to=2, ses=ses), ps[2].encaps(to=1, ses=ses)
    ps[2].take_joined(frm=1, ses=ses, **a)
    ps[1].take_joined(frm=2, ses=ses, ct=n.encaps(ps[1].ek, b"mine")[0])
    passed = [ps[j].recv(frm=i, ses=ses, st="u", **ps[i].send(to=j, ses=ses, st="u", c=5)) for i, j in ((1, 2), (2, 1))]
    return ps[1].pair[2] != ps[2].pair[1] and not any(passed)


def honest_ring(n):
    """The sum closes on one request, and in a second session it stays open on unlike requests."""
    ps, ses, _, _ = linked(n, "joined", C=())
    total, ses2 = lambda xs: [sum(v) % P for v in zip(*xs)], session(ps, "next")[0]
    closes = lambda z, c: total(p.hide(ses=z, c=c[i])["ct"] for i, p in ps.items()) == total(p.value(None, z, c[i]) for i, p in ps.items())
    return closes(ses, {1: 5, 2: 5, 3: 5}) and not closes(ses2, {1: 9, 2: 5, 3: 5})


def marked(end):
    def play(n):
        ps, _, _, _ = linked(n, "signed", kind=Marked)
        ses = [p.start(task="job") for p in ps.values()][0]
        m = ps[2].send(to=1, ses=ses, st="u", c=5)
        ps[1].recv(frm=2, ses=ses, st="u", **m)
        ps[end].restart()
        ps[end].start(task="job")
        if end == 2:
            return slope(ps[2], 1, m, 5, ps[2].send(to=1, ses=ses, st="u", c=9), 9)
        ps[1].recv(frm=2, ses=ses, st="u", **m)
        return false(n, ps)
    return play


def marked_twice(n):
    """Names are indices. Party 1 also serves in a committee of cheaters, where place 2 signs a copy of the ciphertext of party 2. Party 1 starts the task there only, so one store of marks does not stop the move."""
    ps, _, _, out = linked(n, "signed", C=(), kind=Marked)
    B = beside(world(n, Marked, 3, (2, 3)), 1, ps[1])
    ses, ct = session(B, "keys")[0], out[2, 1]["ct"]
    link(B, ses, skip=[(2, 1)])
    B[1].take_signed(frm=2, ses=ses, ct=ct, sig=n.sign(B[2].sk, *n.on_ct(ct, 2, 1, ses)))
    a, b = ps[2].start(task="job"), B[1].start(task="job")
    return B[1].recv(frm=2, ses=b, st="u", **ps[2].send(to=1, ses=a, st="u", c=5)) and n.took[-1][4] == n.sent[2, 1, a, "u"]


def again(how, form):
    """The same sender is asked twice, with two values of c."""
    def play(n):
        ps, ses, nonces, _ = linked(n, form)
        other = branch(ps[2]) if how == "branch" else ps[2]
        m, ses2, st = ps[2].send(to=1, ses=ses, st="u", c=5), ses, "v" if how == "step" else "u"
        if how == "session":
            ses2 = session(ps, "keys")[0]
        if how == "restart":
            ps[2].restart()
            ps[2].open(task="keys", nonces=nonces)
        return slope(ps[2], 1, m, 5, other.send(to=1, ses=ses2, st=st, c=9), 9)
    return play


def deliver(how, form):
    def play(n):
        ps, ses, nonces, _ = linked(n, form)
        m = ps[2].send(to=1, ses=ses, st="u", c=5)
        if how == "back":
            ps[2].recv(frm=1, ses=ses, st="u", **m)
        elif how == "shift":
            ps[1].recv(frm=2, ses=ses, st="u", ct=add(m["ct"], [1, 0]), tag=m["tag"])
        elif how == "later":
            ps[1].recv(frm=2, ses=session(ps, "next")[0], st="u", label=n.label(2, 1, ses, "u"), **m)
        else:
            ps[1].recv(frm=2, ses=ses, st="u", **m)
            if how == "restart":
                ps[1].restart()
                ps[1].open(task="keys", nonces=nonces)
            ps[1].recv(frm=2, ses=ses, st="u", **m)
        return false(n, ps)
    return play


def kinds(n):
    ps, ses, _, _ = linked(n, "joined")
    m, u = ps[1].send(to=2, ses=ses, st="u", c=5), ps[1].masked(to=2, ses=ses, st="u")
    return add(add(m["ct"], u["m"], -1), u["w"]) == n.sent[1, 2, ses, "u"]


def masks(how, form):
    """A first value is opened, and its mask is tried on a second value: of the other end, of a second request, or of a second session."""
    def play(n):
        ps, ses, _, _ = linked(n, form)
        a = ps[1].masked(to=2, ses=ses, st="u")
        b = ps[2].masked(to=1, ses=ses, st="u") if how == "both" else ps[1].masked(to=2, ses=ses if how == "twice" else session(ps, "next")[0], st="u")
        return bool(b) and add(b["m"], add(a["m"], a["w"], -1), -1) == b["w"]
    return play


def coin(how):
    def play(n):
        ps = world(n, Node, 2, () if how == "honest" else (2,))
        ses, a, salt, who = session(ps, "coin")[0], ps[1], n.rng.bytes(32), {"stranger": 9, "own": 1}.get(how, 2)
        cm = a.commit(ses=ses)
        if how == "honest":
            a.take_commit(ses=ses, frm=2, cm=ps[2].commit(ses=ses))
            ps[2].take_commit(ses=ses, frm=1, cm=cm)
            return a.check(ses=ses, frm=2, **ps[2].opening(ses=ses)) and ps[2].check(ses=ses, frm=1, **a.opening(ses=ses)) and n.coins[0] == n.coins[1]
        x = b"no"
        if how == "search":
            x = next((y for y in (i.to_bytes(2, "little") for i in range(1 << 16)) if n.bind(1, ses, bytes(32), y) == cm), x)
        if how != "early":
            a.take_commit(ses=ses, frm=2, cm=cm if how == "copy" else n.bind(2, ses, salt, x))
        o = a.opening(ses=ses)
        if not o:
            return False
        if how in ("second", "early", "stranger", "own"):
            a.take_commit(ses=ses, frm=who, cm=cm if how == "own" else n.bind(who, ses, salt, o["x"]))
        a.check(ses=ses, frm=who, salt=o["salt"] if how in ("copy", "own") else salt, x=o["x"])
        return n.coins == [bytes(2)]
    return play


def read_later(form):
    """Both ends erase, and both are read. Each string that shows is tried as a key, a secret, coins, a decapsulation key and a seed."""
    def play(n):
        ps, ses, _, out = linked(n, form, 2, ())
        m, label = ps[2].send(to=1, ses=ses, st="u", c=5), n.label(2, 1, ses, "u")
        leak = [x for p in ps.values() if p.erase() for x in p.read()]
        X = set(leak) | {n.decaps(d, o["ct"]) for x in leak for d in (x, n.kem_key(x)[0]) for o in out.values()} | {n.encaps(p.ek, x)[1] for x in leak for p in ps.values()}
        keys = X | {n.joined(1, 2, u, v) for u in X for v in X}
        return any(n.tag(k, label, m["ct"]) == m["tag"] and add(m["ct"], n.pad(k, label, 2), -1) == n.sent[2, 1, ses, "u"] for k in keys)
    return play


def squares(honest):
    """Batch 1 passes. In three later batches party 1 gets the ciphertexts of batch 1 again, and the cheaters shift their points."""
    def play(n):
        C, K = (5, 6, 7), range(4)
        ps = world(n, Squarer, 7, () if honest else C, form="joined")
        link(ps, session(ps, "keys")[0])
        ses, poly = session(ps, "batch")[0], num(4, n.rng.bytes(32))
        for i, p in ps.items():
            p.share = ev(poly, i)
        sent = {(a, b): ps[a].send(to=b, ses=ses, st="deal", c=0) for a in ps for b in ps if a != b}
        if not all(ps[b].recv(frm=a, ses=ses, st="deal", **m) for (a, b), m in sent.items()):
            return False
        o = {i: ps[i].squares(ses=ses) for i in ps}
        response = sum(weight(ps, i) * ps[i].respond(ses=ses) for i in ps) % P
        if honest:
            nonce = sum(ps[j].polys(ses)[0][0] for j in ps) % P
            return response == (nonce + 3 * poly[0]) % P and sum(weight(ps, i) * o[i][0] for i in ps) % P == (nonce * nonce + sum(ps[j].polys(ses)[1][0] for j in ps)) % P != nonce * nonce % P
        runs = []
        for b in range(3):
            ses2, shift = session(ps, "batch", opens=(1,))[0], {j: num(1, n.rng.bytes(32))[0] * (b > 0) for j in C}
            for j in (2, 3, 4):
                ps[1].recv(frm=j, ses=ses2, st="deal", label=n.label(j, 1, ses, "deal"), **sent[j, 1])
            for j in C:
                ps[1].recv(frm=j, ses=ses2, st="deal", **n.seal(ps[j].pair[1], n.label(j, 1, ses2, "deal"), add(ps[j].value(1, ses, 0), [shift[j], 0])))
            o2 = ps[1].squares(ses=ses2)
            if o2 is None:
                return False
            runs.append(([sum(j ** k * shift[j] for j in C) % P for k in K], [(o2[k] - o[1][k] - o2[0] + o[1][0]) % P for k in K]))
        e, inv = runs[0][1], lambda x: pow(x % P, -1, P)
        rows = lambda t, s, d: [[2 * (e[k] * t + s[k] - s[0]), 2 * (s[k] - s[0]), 2 * e[k] * t * s[k] + s[k] ** 2 - s[0] ** 2 - d[k]] for k in (1, 2, 3)]
        det = lambda R: sum(R[0][i] * (R[1][(i + 1) % 3] * R[2][(i + 2) % 3] - R[1][(i + 2) % 3] * R[2][(i + 1) % 3]) for i in range(3)) % P
        y0, y1, y2 = (det(rows(t, *runs[1])) for t in (0, 1, 2))
        A = (y2 - 2 * y1 + y0) * inv(2) % P
        B = (y1 - y0 - A) % P
        root = pow((B * B - 4 * A * y0) % P, (P + 1) // 4, P)
        fits = [t for t in ((-B + root) * inv(2 * A) % P, (-B - root) * inv(2 * A) % P) if t and not det(rows(t, *runs[2]))]
        if len(fits) != 1:
            return False
        R = rows(fits[0], *runs[1])
        point = (R[1][0] * R[0][2] - R[0][0] * R[1][2]) * inv(R[0][0] * R[1][1] - R[1][0] * R[0][1]) % P
        S = (1,) + C
        guess = sum(weight(S, i) * (point if i == 1 else ps[i].ses[ses]["a"][0]) for i in S) % P
        return (response - guess) * inv(3) % P == poly[0]
    return play


def few_dealers(n):
    """The list of nonces holds party 1 and the three cheaters only. Two squares show its point."""
    C = (5, 6, 7)
    ps = world(n, Squarer, 7, C, form="joined")
    link(ps, session(ps, "keys")[0])
    ses = session(ps, "batch", who=C + (1,))[0]
    for j in C:
        ps[1].recv(frm=j, ses=ses, st="deal", **ps[j].send(to=1, ses=ses, st="deal", c=0))
    o = ps[1].squares(ses=ses)
    if not o:
        return False
    k, z = ([sum(j ** e * ps[j].value(1, ses, 0)[u] for j in C) % P for e in (0, 1)] for u in (0, 1))
    x = (o[1] - z[1] - o[0] + z[0] - k[1] ** 2 + k[0] ** 2) * pow(2 * (k[1] - k[0]), -1, P) % P
    return (x + k[0]) % P == ps[1].ses[ses]["a"][0]


# Table B

def signers(n, C=(3, 4), skip=(), sets=(), turned=()):
    ps = world(n, Signer, 5, C)
    ses = session(ps, "keys")[0]
    out, seeds = link(ps, ses, skip), {G: n.rng.bytes(32) for G in combinations(ps, 3)}
    draw = lambda b: [(x % (2 * b + 1) - b) % P for x in num(DIM, n.rng.bytes(32))]
    deal = lambda v: [[x] + num(T - 1, n.rng.bytes(32)) for x in v]
    n.key, n.nonce = draw(2), [draw(WIDE) for _ in sets]
    k, ys = deal(n.key), [deal(y) for y in n.nonce]
    for i, p in ps.items():
        p.load([ev(c, point(i)) for c in k], {u: dict(y=draw(WIDE), w=num(DIM, n.rng.bytes(32))) for u in OWN}, {G: x for G, x in seeds.items() if i in G})
        for u, S in list(enumerate(sets))[::-1 if i in turned else 1]:
            p.file(name=u, S=list(S), y=[ev(c, point(i)) for c in ys[u]], w=num(DIM, n.rng.bytes(32)))
    return ps, ses, out


def reply(n, c):
    """A first sum under which the message m has the challenge c."""
    return next(w for w in (num(DIM, n.rng.bytes(32)) for _ in range(999)) if n.challenge(b"m", w) == c)


def ask(n, ps, i, ses, S, c, item=None, mu=b"m", later=None, w=None, begin=True, keys=None):
    """Runs party i up to its second padded send, and strips the edges under keys that the adversary holds."""
    p, w, S2 = ps[i], w or reply(n, c), later or S
    if begin and not (p.begin(ses=ses, S=S, mu=mu, item=item) and p.w(ses=ses)):
        return None
    m = p.z(ses=ses, w=w, S=S2)
    for j, k in (keys if keys is not None else {j: ps[j].pair[i] for j in set(S2) if j in ps and ps[j].corrupt}).items():
        m = m and add(m, n.edge(k, i, j, n.view(ses, S2, "z", mu, w, item)), -1)
    return m and (i, S2, n.challenge(mu, w), m)


def short(n, ps, parts, bound):
    """Local nonces: a sum of messages is short noise plus g times the key plus known terms. The key shows if one value of each coefficient fits."""
    if not all(m for _, m in parts):
        return False
    C = [j for j in ps if ps[j].corrupt]
    z, g = [0] * DIM, 0
    for t, (i, S, c, m) in parts:
        f = t * c * lam(S, i)
        z, g = add(z, m, t), (g + f * lam([0] + C, 0, i)) % P
        for j in C:
            z = add(z, ps[j].share, -f * lam([0] + C, j, i))
    fit = [[s % P for s in range(-2, 3) if min((x - g * s) % P, (g * s - x) % P) <= bound] for x in z]
    return all(len(f) == 1 for f in fit) and [f[0] for f in fit] == n.key


def two(n, ps, a, b, item, ses=None):
    """A shared nonce: two sums that close under unlike challenges."""
    if not (a and b):
        return False
    def whole(i, S, c, m):
        for j in set(S) - {i}:
            m = add(m, add(ps[j].seeded(ses, S) if ses else ps[j].items[item]["y"], ps[j].share, c), lam(S, j))
        return m
    return [x * pow(a[2] - b[2], -1, P) % P for x in add(whole(*a), whole(*b), -1)] == n.key


def honest_sums(shared):
    def play(n):
        S = [1, 2, 5]
        ps, _, _ = signers(n, sets=[S])
        ses = session(ps, "sign")[0]
        if not all(ps[i].begin(ses=ses, S=S, mu=b"m", item="spare" if (shared, i) == ("own", 1) else shared) for i in S):
            return False
        if shared == "dealt" and not all(ps[i].dealt(frm=d, ses=ses, **ps[d].deal(to=i, ses=ses, S=S)) for i in S for d in DEALERS):
            return False
        w, z, y = [0] * DIM, [0] * DIM, n.nonce[0] if shared == 0 else [0] * DIM
        for i in S:
            w = add(w, ps[i].w(ses=ses))
        for i in S:
            z, y = add(z, ps[i].z(ses=ses, w=w)), y if shared == 0 else add(y, n.own[i, ses], lam(S, i) if shared in ("seeds", "dealt") else 1)
        alone = short(n, ps, [(1, ask(n, ps, 1, session(ps, "sign")[0], [1, 3, 4], 7))], WIDE)
        return z == add(y, n.key, n.challenge(b"m", w)) and all(min(x, P - x) <= 10 * WIDE for x in y) and not alone
    return play


def alone(S, how=None):
    """One honest message, less the edges that the adversary can form."""
    def play(n):
        ps, ses, _ = signers(n, skip=[(2, 1)] if how else ())
        keys, who, bound = {3: None}, 1, WIDE + (1 << 24) * (S == [1, 2, 3] and not how)
        if how == "ciphertext":
            ct, keys[2] = n.encaps(ps[1].ek, b"mine")
            ps[1].take_signed(frm=2, ses=ses, ct=ct, sig=bytes(32))
        if how == "key":
            dk, ek = n.kem_key(b"mine")
            who, keys[1] = 2, n.decaps(dk, ps[2].encaps(to=1, ses=ses, ek=ek)["ct"])
        keys[3] = ps[3].pair[who]
        return short(n, ps, [(1, ask(n, ps, who, session(ps, "sign")[0], S, 7, keys=keys))], bound)
    return play


def views(how):
    def play(n):
        ps, ses, out = signers(n, skip=[(3, 1)] if how == "copy" else ())
        if how == "copy":
            ct = out[2, 1]["ct"]
            ps[1].take_signed(frm=3, ses=ses, ct=ct, sig=n.sign(ps[3].sk, *n.on_ct(ct, 3, 1, ses)))
        ses, w, S = session(ps, "sign")[0], reply(n, 7), [1, 2, 3]
        if how == "twice":
            return short(n, ps, [(1, ask(n, ps, 1, ses, [1, 3, 4], 7)), (-1, ask(n, ps, 1, ses, [1, 3, 4], 9, begin=False))], 0)
        if how == "sessions":
            ses2 = session(ps, "sign")[0]
            a, b = ask(n, ps, 1, ses, S, 7, w=w), ask(n, ps, 1, ses2, S, 7, w=w)
            return add(a[3], b[3], -1) == add(n.own[1, ses], n.own[1, ses2], -1)
        if how == "first sum":  # the two honest parties begin on unlike messages
            mus, m = {1: b"m", 2: b"n"}, [0] * DIM
            for i, mu in mus.items():
                ps[i].begin(ses=ses, S=S, mu=mu, item=None)
                m = add(add(m, ps[i].w(ses=ses)), n.edge(ps[3].pair[i], i, 3, n.view(ses, S, "w", mu, None)), -1)
            return m == add(ps[1].ses[ses]["w"], ps[2].ses[ses]["w"])
        if how == "steps":
            ps[1].begin(ses=ses, S=S, mu=b"m", item=None)
            first, second = (add(m(ses=ses), n.edge(ps[3].pair[1], 1, 3, n.view(ses, S, st, b"m", None)), -1) for m, st in ((ps[1].w, "w"), (ps[1].u, "u")))
            return add(second, first, -1) == n.own[1, ses, "u"]
        mu = next(x for x in (bytes([k]) for k in range(256)) if n.challenge(x, w) != 7) if how == "messages" else b"m"
        a = ask(n, ps, 1, ses, S, 7, w=w, keys={} if how == "copy" else None)
        b = ask(n, ps, 2, ses, [1, 2, 4] if how == "sets" else S, 9, w=None if how == "replies" else w, mu=mu)
        return short(n, ps, [(1, a), (2 if how == "copy" else 1, b)], 3 * WIDE)
    return play


def branches(how):
    """Party 1 is copied. Both branches begin and send under one label, or the copy is made after the first sum and they send under two labels. Party 2 stands, or falls at the end."""
    def play(n):
        ps, _, _ = signers(n, C=(3,))
        ses, S = session(ps, "sign")[0], [1, 2, 3]
        if how == "one label":
            w, out = reply(n, 7), []
            for p in (branch(ps[1]), ps[1]):
                out.append((ask(n, ps | {1: p}, 1, ses, S, 7, w=w)[3], n.own[1, ses]))
            return add(out[0][0], out[1][0], -1) == add(out[0][1], out[1][1], -1)
        ps[1].begin(ses=ses, S=S, mu=b"m", item=None), ps[1].w(ses=ses)
        sent = [(t, c, w, p.z(ses=ses, w=w)) for t, c, p in ((1, 7, branch(ps[1])), (-1, 9, ps[1])) for w in [reply(n, c)]]
        ps[2].corrupt, parts = True, []  # the share of party 2 is granted in both cases, so that only its pair key decides
        for t, c, w, m in sent:
            for j in (2, 3) if how == "falls" else (3,):
                m = add(m, n.edge(ps[j].pair[1], 1, j, n.view(ses, S, "z", b"m", w)), -1)
            parts.append((t, (1, S, c, m)))
        return short(n, ps, parts, 0)
    return play


def items(how):
    def play(n):
        ps, _, _ = signers(n, sets=[[1, 2, 3], [1, 3, 4], [2, 3, 4]])
        ses = session(ps, "sign")[0]
        if how == "sets":
            return two(n, ps, ask(n, ps, 1, ses, [1, 3, 4], 7, 0), ask(n, ps, 2, ses, [2, 3, 4], 9, 0), 0)
        if how == "later":
            return two(n, ps, ask(n, ps, 1, ses, [1, 2, 3], 7, 0, later=[1, 3, 4]), ask(n, ps, 2, ses, [1, 2, 3], 9, 0, later=[2, 3, 4]), 0)
        if how == "seeds":
            return two(n, ps, ask(n, ps, 1, ses, [1, 3, 4], 7, "seeds"), ask(n, ps, 2, ses, [2, 3, 4], 9, "seeds"), None, ses)
        if how == "dealt":  # dealer 5 lies outside both sets
            out = []
            for i, S, c in ((3, [1, 3, 4], 0), (4, [1, 3, 4], 0), (1, [1, 3, 4], 7), (2, [2, 3, 4], 9)):
                ps[i].begin(ses=ses, S=S, mu=b"m", item="dealt")
                for d in DEALERS:
                    m = ps[d].deal(to=i, ses=ses, S=S)
                    if not (m and ps[i].dealt(frm=d, ses=ses, **m)):
                        return False
                if c:
                    ps[i].w(ses=ses)
                    out.append(ask(n, ps, i, ses, S, c, "dealt", begin=False))
                else:
                    ps[i].items["dealt"] = dict(y=ps[i].ses[ses]["y"])
            return two(n, ps, *out, "dealt")
        if how == "two":  # the set comes from the first item, and the nonce from an item of another set
            out = []
            for i, first, S, c in ((1, 1, [1, 3, 4], 7), (2, 2, [2, 3, 4], 9)):
                if not (ps[i].begin(ses=ses, S=S, mu=b"m", item=first, also=0) and ps[i].w(ses=ses)):
                    return False
                out.append(ask(n, ps, i, ses, S, c, (first, 0), begin=False))
            return two(n, ps, *out, 0)
        item = "own" if how.endswith("own") else 1
        a = ask(n, ps, 1, ses, [1, 3, 4], 7, item)
        if how.startswith("restart"):
            ps[1].restart()
        b = ask(n, ps, 1, session(ps, "sign")[0], [1, 3, 4], 9, item)
        return short(n, ps, [(1, a), (-1, b)], 0) if item == "own" else two(n, ps, a, b, 1)
    return play


def swapped(n, filed=False):
    """Two items name one set. Parties 1 and 2 spend unlike items in one session, and swap them in a second: by the request, or since party 2 got them in the other order."""
    S, C, sums = [1, 2, 3], [3, 4], []
    ps, _, _ = signers(n, sets=[S, S], turned=(2,) * filed)
    for pick, c in (((0, 1), 7), ((1, 0), 9)):
        ses, w = session(ps, "sign")[0], reply(n, c)
        a, b = (ask(n, ps, i, ses, S, c, item=pick[0] if filed else u, w=w) for i, u in zip((1, 2), pick))
        z = add(a[3], b[3])
        for i, u in zip((1, 2), pick):
            for j in C:
                z = add(z, add(ps[j].items[u]["y"], ps[j].share, c), -lam(S, i) * lam([0] + C, j, i))
        sums.append(z)
    u, v = (lam(S, i) * lam([0] + C, 0, i) % P for i in (1, 2))
    d, small = pow(u * u - v * v, -1, P), lambda y: min(y % P, -y % P) <= WIDE
    fit = [[s % P for s in range(-2, 3) for p, q in [(x - (u + v) * 7 * s, y - (u + v) * 9 * s)] if small((u * p - v * q) * d) and small((u * q - v * p) * d)] for x, y in zip(*sums)]
    return all(len(f) == 1 for f in fit) and [f[0] for f in fit] == n.key


def second_committee(n):
    """Names are indices. Party 1 keeps its keys in a committee of cheaters, where place 2 signs a copy of the ciphertext of party 2."""
    ps, _, out = signers(n)
    B = beside(world(n, Signer, 5, (2, 3, 4, 5)), 1, ps[1])
    ses, ct, known = session(B, "keys")[0], out[2, 1]["ct"], num(DIM, n.rng.bytes(32))  # the other four fix the share of party 1 there
    link(B, ses, skip=[(2, 1)])
    B[1].take_signed(frm=2, ses=ses, ct=ct, sig=n.sign(B[2].sk, *n.on_ct(ct, 2, 1, ses)))
    B[1].load(known, {}, {})
    nonces, S, w = {1: B[1].nonce(), 2: ps[2].nonce()} | {j: n.rng.bytes(32) for j in (3, 4, 5)}, [1, 2, 3], reply(n, 7)
    a, b = (ask(n, x, i, x[i].open(task="sign", nonces=nonces), S, 7, w=w, keys={3: x[3].pair[i]}) for x, i in ((B, 1), (ps, 2)))
    return short(n, ps, [(1, (2, S, 7, add(add(a[3], b[3]), known, -7 * lam(S, 1))))], 2 * WIDE)


if __name__ == "__main__":
    ok = []

    def check(text, good):
        ok.append(bool(good))
        print("ok  " if good else "FAIL", text)

    both = lambda f, how: [f(how, "signed"), f(how, "joined")]
    shows, took, key, fixed = "a secret shows", "a false string is taken", "the key shows", "the coin is fixed"
    rows = (("keys from the record", "A, keys from the record: " + shows, [own_key]),
            ("keys from the record", "A, the same under a zero sum: " + key, [alone([1, 2, 3], "key")]),
            ("own nonce", "A, the own nonce, after a restart of the sender: " + shows, both(again, "restart")),
            ("own nonce", "A, the same at the receiver: a string is taken twice", both(deliver, "restart")),
            ("name has not served", "A, with no nonce, a name that has served: a secret shows, or a string is taken twice", [marked(2), marked(1)]),
            ("mark at the opening", "A, the mark at the opening: a string is taken twice", [marked(1)]),
            ("parties of a session", "A, the parties of a session: a point of the masked program shows", [few_dealers]),
            ("member of the session", "A, the test on a committer, with the name of a stranger or the own name: " + fixed, [coin("stranger"), coin("own")]),
            ("description in the name", "A, the description in the name, with one party in two committees: " + key, [second_committee]),
            ("description in the name", "A, the same with no nonce, on a copied ciphertext: a cheater passes on a string that it lacks", [marked_twice]),
            ("higher to lower", "A, the higher name encapsulates: two honest ends hold unlike keys", [crossing]),
            ("signature", "A, the signature on the ciphertext: " + took, [own_ciphertext("signed")]),
            ("signature", "A, the same under a zero sum: " + key, [alone([1, 2, 3], "ciphertext")]),
            ("receiver in signature", "A, the receiver in this signature, with an open key: " + took, [own_ciphertext("open")]),
            ("session in signature", "A, the session in this signature, with an open key and one party in two committees: " + took, [other_session]),
            ("both secrets", "A, both secrets in the pair key: " + took, [own_ciphertext("joined")]),
            ("names in pair key", "A, the names in a joined key, on a copied KEM key: two pairs share a key", [twin("same")]),
            ("names in pair key, receiver in label", "A, the same, with the receiver in the label: " + took, [twin("to 2")]),
            ("names in pair key, sender in label", "A, the same, with the sender in the label: a cheater passes on a string that it lacks", [twin("to 1")]),
            ("send once", "A, one send for a label: " + shows, both(again, "twice")),
            ("session in label", "A, the session in the label: " + shows, both(again, "session")),
            ("step in label", "A, the step in the label: " + shows, both(again, "step")),
            ("sender in label", "A, the sender in the label, on a copied ciphertext: a cheater passes on a string that it lacks", [copied("pass")]),
            ("receiver in label", "A, the receiver in the label, on a copied ciphertext: " + shows, [copied("both")]),
            ("sender in label, receiver in label", "A, both names in the label: a string returns to its sender", both(deliver, "back")),
            ("receiver forms label", "A, the receiver forms the label: " + took, both(deliver, "later")),
            ("receiver forms label", "A, the same in a masked program: " + key, [squares(False)] * 5),
            ("take once", "A, one pass for a label: a string is taken twice", both(deliver, "twice")),
            ("tag", "A, the tag: " + took, both(deliver, "shift")),
            ("tag on ciphertext", "A, the ciphertext in the tag: " + took, both(deliver, "shift")),
            ("word of kind", "A, the word of kind, for pad and seed: " + shows, [kinds]),
            ("holders in seed label", "A, the holders in the label of a seed, on a copied ciphertext: a secret shows, or a sum other than the plain one", [copied("mask"), copied("ring")]),
            ("session in seed label", "A, the session in the label of a seed: " + shows, both(masks, "session")),
            ("the holder that masks", "A, the holder that masks, in this label: " + shows, both(masks, "both")),
            ("mask once", "A, a mask serves once: " + shows, both(masks, "twice")),
            ("fresh salt", "A, the fresh salt: " + fixed, [coin("search")]),
            ("committer in id", "A, the committer in the name: " + fixed, [coin("copy")]),
            ("one commitment", "A, one commitment is kept: " + fixed, [coin("second")]),
            ("all commitments first", "A, all commitments before the opening: " + fixed, [coin("early")]),
            ("opening", "A, the test of an opening: " + fixed, [coin("other")]),
            *((r, "A, %s: a read after the erasure gives the key of a message" % r, [read_later("signed"), read_later("joined")]) for r in ("erase keys", "erase secrets", "erase coins", "erase the key", "erase the seed")),
            ("size", "B, T or more members: " + key, [alone([1, 3])]),
            ("distinct", "B, each member once: " + key, [alone([1, 3, 3])]),
            ("set of the item", "B, the set that an item names: " + key, [items("sets")]),
            ("set of each item", "B, all items name one set: " + key, [items("two")]),
            ("set is kept", "B, the set is kept: " + key, [items("later")]),
            ("unspent", "B, the item is unspent: " + key, [items("again"), items("again own")]),
            ("mark on disk", "B, its mark is stored: " + key, [items("restart"), items("restart own")]),
            ("set in seed label", "B, the set in the label of a shared seed: " + key, [items("seeds")]),
            ("dealer keeps one set", "B, a dealer keeps one set: " + key, [items("dealt")]),
            ("item in edge", "B, the item in the label: " + key, [swapped]),
            ("name of an item", "B, the name of an item comes from its dealer: " + key, [lambda n: swapped(n, True)]),
            ("set in edge", "B, the set in the label: " + key, [views("sets")]),
            ("digest in edge", "B, the digest in the label: " + key, [views("replies"), views("messages")]),
            ("message at the first sum", "B, the message in the label of the first sum: one sum closes on unlike messages", [views("first sum")]),
            ("session in edge", "B, the session in the label: the difference of two nonces of one party shows", [views("sessions")]),
            ("step in edge", "B, the step in the label: the difference of two values of one party shows", [views("steps")]),
            ("pair in edge", "B, the pair in an edge, on a copied ciphertext: " + key, [views("copy")]),
            ("all edges", "B, a missing key refuses: " + key, [alone([1, 2, 3], "missing")]),
            ("width of an edge", "B, edges are uniform on the group: " + key, [alone([1, 2, 3])]),
            ("once for a step", "B, one send for a step: " + key, [views("twice")]))
    idle = (("names in pair key", "the names in a joined key alone, for a string or a mask", [twin(x) for x in ("to 2", "to 1", "mask")]),
            ("receiver in label", "the receiver in the label alone, on a copied KEM key", [twin("to 2")]), ("sender in label", "the sender in the label alone, on a copied KEM key", [twin("to 1")]), ("inside", "the set lies in the committee", [alone([1, 3, 9])]))
    controls(check, rows, idle, [honest_channel("signed"), honest_channel("joined"), honest_ring, coin("honest"), squares(True)] + [honest_sums(x) for x in (None, 0, "own", "seeds", "dealt")], Tools)
    count = lambda plays: sum(bool(p(Tools(i))) for i, p in enumerate(plays))
    check("limit, under all rules: the network leaves the ends of a joined key on unlike keys, and no string passes", count([unlike]) == 1)
    check("outside the model, a copied process: a secret shows on a channel and the difference of two nonces under a zero sum, %d of 3" % (k := count(both(again, "branch") + [branches("one label")])), k == 3)
    check("outside the model, two branches under two labels: the key shows in %d of 1 while the other end stands, and in %d of 1 once it falls" % (k := (count([branches("stands")]), count([branches("falls")]))), k == (0, 1))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
