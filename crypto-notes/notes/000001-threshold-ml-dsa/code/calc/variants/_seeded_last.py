"""Plays on approvals, cookies, memory, records and the coordinator, for stateless_seeded_inputs.py."""
from _seeded_more import *

BAD, WIDE_ = COVER[:2] + ((2, 3, 5, 7), (3, 5, 6, 7)) + COVER[3:], COVER + ((1, 3, 4, 5, 7),)
NEVER = b"never approved"


def forged(n, how):
    n.born()
    if how == "kid":
        k2 = n.deal(b"dealer", COVER)
        [x.approve(k2["kid"], b"", NEVER) for x in n.P.values()]
    if how == "context":
        [x.approve(n.key["kid"], bytes(256), NEVER) for x in n.P.values()]
        return n.valid(bytes(256) + NEVER, sign(n, NEVER, bytes(256))[0])
    if how == "mu":
        return n.valid(NEVER, sign(n, say=dict(mu=n.p.mu(n.p.pk(n.key["rho"], n.key["t"]), b"", NEVER)))[0])
    return n.valid(NEVER, sign(n, NEVER)[0])


def failing(n, tries, run):
    """The first of some runs that ends in a rejection."""
    for t in range(tries):
        r = run(t)
        if r and r.end() == "rejected":
            return {j: x["rejected"] for j, x in r.ans[r.at + 1].items()}


def again(n, how):
    """A second signature on one message."""
    sig, a, runs = passing(n.born(yes=[M] + [b"%d" % t for t in range(12)]))
    rej, got = {j: dict(x) for j, x in runs[-1].rej.items()}, {}
    if how in ("low", "high"):
        return any((s := Run(n, a=b).end()) not in (sig, "rejected") and n.valid(M, s) for b in (range(-8, 0) if how == "low" else range(CAP, CAP + 8)))
    if how == "say":
        return (s := sign(n, say=dict(code=NEXT))[0]) != sig and n.valid(M, s)
    if how == "memory":      # the state of a later attempt that passes, under the number 0
        for b in range(a + 1, a + 12):
            r = Run(n, a=b)
            if r.end() != "rejected":
                V = list(n.P[n.C[0]].mem)[-1][1]
                m = {j: r.ask(j, a=0 if j in n.good else b, start=V, rounds=[]) for j in ALL}
                s = r.assemble({j: x["m"] for j, x in m.items() if x and "m" in x})
                return s != sig and n.valid(M, s)
    if how == "mac":
        got = {j: (32, G(0), G(j)) for j in ALL}
    if how == "transcript":
        got = {j: dict(start=None, rounds=x, cookie=None) for j, x in runs[-1].back.items()}
    if how == "state":      # the state of another attempt, which was rejected
        r = next(r for r in (Run(n, a=b) for b in range(a + 1, a + 12)) if r.end() == "rejected")
        got = {j: dict(start=r.known[j][1], rounds=r.back[j][31:], cookie=None) for j in ALL}
    if how == "fact":
        got = runs[-1].cook[32]
    if how == "attempt":
        got = failing(n, 12, lambda t: Run(n, a=a + 1 + t))
    if how == "mu":
        got = failing(n, 12, lambda t: Run(n, b"%d" % t, a))
    if how == "ver":      # copies under other versions
        got = failing(n, 12, lambda t: [setattr(x, "code", ("version %d" % t, b"")) for x in n.P.values()] and Run(n, a=a))
        [setattr(x, "code", ONE) for x in n.P.values()]
    if how == "record":      # one honest party also sits among strangers, whose dealer copies the public key
        h = n.good[0]

        def strangers(t):
            P = {j: n.P[h] if j == h else Holder(n, j, True) for j in ALL}
            k = n.deal(b"liar %d" % t, COVER, P, n.key, ("rho", "t"))
            n.P[h].approve(k["kid"], b"", M)
            return Run(n, a=a, key=k, P=P)
        got = {h: failing(n, 12, strangers)[h]}
    [rej[j].update({a: x}) for j, x in got.items()]
    return further(n, sig, a, rej)


def behind(n, how):
    """False moves, and the squares open behind a cookie or a kept state."""
    r = true(n.born())
    f = r.fork(1)
    f.to(4, {2: dict(values=lambda v: (v + 1) % Q)})
    V, v = f.ask(n.C[0])["cookie"][1], zeros(len(r.vals[5]))
    for j in ALL:
        o = f.ask(j, whole=True, cookie={"mac": (4, V, G(j)), "history": r.cook[5][j], "step": r.cook[2][j]}.get(how))
        if how == "behind":      # one more round, under the true cookie of step 5
            f.ask(j, whole=True, cookie=r.cook[6][j], back=f.back[j] + r.back[j][4:5])
        o = f.ask(j, start=V, rounds=[]) if how in ("kept", "behind") else o
        if not o or "parts" not in o:
            return False
        for i, y in o["parts"]:
            v[i] = (v[i] + y) % Q
    return key_from(r, root_of(squares(r), v[n.p.trits:], -np.ones(n.p.bits, np.int64)))


def crossed(n, how):
    """The state after round 28 goes on under another message, version or record, and meets a second challenge."""
    r = true(n.born())
    p, f, V = n.p, r.fork(29), r.cook[29][1][1]
    on = lambda j, back, kid=n.key["kid"], msg=M: n.P[j].ask(kid=kid, ctx=b"", msg=msg, a=0, start=V, rounds=[back], cookie=None, rejections={})
    if how != "kid":
        if how == "ver":
            [setattr(x, "code", TWO) for x in n.P.values()]
        f.code, f.msg = n.P[1].code, M2 if how == "mu" else M
        return summed(f, 30, {j: on(j, r.back[j][28], msg=f.msg) for j in ALL}) and two_challenges(r, f)
    h, got = 7, []      # party 7 sends parts of both values of psi. It also sits among strangers, whose dealer copies the public key and knows all their pair keys.
    P = {j: n.P[h] if j == h else Holder(n, j, True) for j in ALL}
    k = n.deal(b"liar", COVER, P, n.key, ("rho", "t"))
    n.P[h].approve(k["kid"], b"", M)
    pair, E = lambda i: k["pairs"][min(i, h), max(i, h)], r.pts[29]["E"]
    for t in range(4):
        poly = {0: at({i: E[i] for i in ALL[:F + 1]}, 0) + t, h: E[h], 1: E[1]}
        L = [(i, y, None if i == h else P[i].tag(P[i].disk[k["kid"]][0], "E", i, h, dict(r=28, V=V), y)) for i in ALL for y in [at(poly, i)]]
        o = on(h, dict(lists=dict(E=L)), k["kid"])
        if not o or "parts" not in o:
            return False
        f.pts[29], sent = dict(E={i: y for i, y, _ in L}), {int(i[0]): y[0] for i, y in o["parts"]}
        bare = lambda x, g: (sent[x] + sum(vals(pair(i), 4, "pad", o["cookie"][1], 29, g)[x] for i in g if i != h)) * pow(lag(g, 0)[g.index(h)], -1, Q) % Q
        got.append((f.public()[2], np.array([bare(x, g) for x, (g, _) in enumerate(windows(11, 4, F + 1)[:2])])))
        (c, v), (d, w) = got[0], got[-1]
        if (c != d).any():
            return n.falls(at({h: p.undo(c - d, (v - w) * pow(8, -1, Q) % Q), **{x: n.P[x].disk[n.key["kid"]][0]["s1"] for x in n.C}}, 0))


def longer(n):
    """The true transcript of the passing attempt goes on with rounds on a false psi, in a request and in a rejection."""
    sig, a, runs = passing(n.born())
    r, rej = runs[-1], {j: dict(x) for j, x in runs[-1].rej.items()}
    f = r.fork(29)
    f.to(32, {30: dict(values=lambda v: np.append(0, v[1:]))})
    more = {j: r.back[j] + f.back[j][29:] for j in ALL}
    said = [r.ask(j, whole=True, back=more[j]) or {} for j in n.good]
    [rej[j].update({a: dict(start=None, rounds=more[j], cookie=None)}) for j in ALL]
    return any("rejected" in o for o in said) or further(n, sig, a, rej)


def repointed(n):
    """False points of all tests and checks behind the true cookie of step 29. Any answer other than the true one counts."""
    r = true(n.born())
    bend = lambda b: dict(b, lists={k: [(i, (y + i) % Q, None) if k in "TC" else (i, y, t) for i, y, t in L] for k, L in b["lists"].items()})
    said = {j: [n.P[j].restart(), r.ask(j, whole=True, cookie=r.cook[30][j], back=[bend(b) for b in r.back[j][:29]])][1] for j in n.good}
    return any(o and plain(o) != plain(r.ans[30][j]) for j, o in said.items())


def opened(n, how):
    """An honest share of the mask of an attempt that fails on true values."""
    n.born()
    for a in range(12):
        r = Run(n, a=a)
        if r.end() == "rejected":
            f = r.fork(29 if how == "psi" else 32)
            if how == "psi":
                f.to(32, {30: dict(values=lambda v: np.append(zeros(2) + Q // 2, v[2:]))})
            if a == 0:
                return any("m" in (f.ask(j, say=dict(verdict=True) if how == "say" else {}) or ()) for j in n.good)
        n.born()


def mixed(n):
    """Two sharings of one key on the same seeds and pair keys. Some honest parties store one, and some the other."""
    for t in range(12):
        n.born()
        old, moved_ = {j: x.disk for j, x in n.P.items()}, n.good[:2]
        want = Run(n).end()
        for j in moved_:
            n.P[j].disk, n.P[j].mem = {}, {}
        k2 = n.deal(b"dealer", COVER, {j: n.P[j] for j in moved_}, n.key, ("seeds", "pairs", "rho", "s1", "s2"))
        [n.P[j].approve(k2["kid"], b"", M) for j in moved_]
        if want == "rejected":
            p, f = n.p, Run(n)
            share = lambda k, j: sum(c * j ** (i + 1) for i, c in enumerate(k["poly"])) % Q      # the cheaters know the difference of the sharings, which is 0 at 0
            if not f.to(29):
                return False
            c, off = f.public()[2], lambda j: (share(k2, j) - share(n.key, j)) % Q * (j in moved_)
            gap = lambda j: np.append(8 * p.turn(c, off(j)), 16 * p.turn(c, p.A(n.key["rho"], off(j)))) % Q
            sent = zeros(4)
            for g, idx in windows(11, 4, F + 1):
                sent[idx] = mix(lag(g, 0), [gap(j) for j in g])[idx]
            bend = lambda ans: [f.retag(ans, x, "C", at({i: ans[i]["C"]["body"] for i in n.good}, x)) for x in n.C]
            f.to(32, {30: dict(values=lambda v: (v - sent + at({j: gap(j) for j in n.good}, 0)) % Q), 32: dict(answers=bend)})
            if any("m" in (f.ask(j) or ()) for j in n.good):
                return True


def seeds(n, how):
    """Blocks that leave the cheaters with all seeds."""
    if how == "list":
        n.born()
        n.key = n.deal(b"dealer", BAD, expect=False)
        [x.approve(n.key["kid"], b"", M) for x in n.P.values()]
    else:
        n.born(blocks=BAD)
    r = Run(n)
    return r.to(30) and key_from(r, sum(seen(r).values()) % Q)


def stalls(n, how):
    """Honest parties and an honest coordinator give no signature."""
    if how == "size":
        n.born(blocks=WIDE_)
        return not n.refused and sign(n)[0] is None
    n.born(yes=[b"%d" % t for t in range(12)])
    first = lambda: next(m for m in (b"%d" % t for t in range(12)) if Run(n, m).end() == "rejected")      # a message whose first attempt is rejected
    if how == "label":
        return sign(n, first(), upto=16)[0] is None
    if how == "again":      # the true handing comes once more to each honest party, after the first rejection; a new signing then signs
        def hand(a):
            for h in (n.P[j] for j in n.good if a == 0):
                rec = h.disk[n.key["kid"]][0]
                h.take(link=b"dealer", pub={k: rec[k] for k in ("parties", "blocks", "rho", "t", "salt")}, share=rec["s1"], seeds=rec["seeds"], pairs=rec["pairs"])
        m = first()
        return sign(n, m, after=hand)[0] is None and n.valid(m, sign(n, m)[0])
    h = n.P[n.good[0]]
    if how in ("first", "stranger"):
        true_, h.disk = h.disk, {}
    n.deal(b"liar", COVER, {h.j: h}, n.key, ("rho", "t", "salt"), expect=how != "stranger", kid=n.key["kid"])
    if how in ("first", "stranger") and n.key["kid"] not in h.disk:
        h.disk.update(true_)      # the true deal comes late
    return sign(n, b"0")[0] is None


def wiped(n):
    """The stored share of an honest party is overwritten by zeros."""
    r = true(n.born())
    h, kid = 7, n.key["kid"]
    rec, digest = n.P[h].disk[kid]
    n.P[h].disk[kid] = (dict(rec, s1=0 * rec["s1"]), digest)
    n.P[h].restart()
    o = r.fork(29).ask(h, whole=True)
    if o:
        new, lam = {int(i[0]): y[0] for i, y in o["parts"]}, [lag(g, 0)[g.index(h)] for g, _ in windows(11, 4, F + 1)[:2]]
        y = np.array([(part(r, 30, h)[0][i] - new[i]) * pow(8 * lam[i], -1, Q) % Q for i in (0, 1)])
        return n.falls(at({h: n.p.undo(r.public()[2], y), **{c: n.P[c].disk[kid][0]["s1"] for c in n.C}}, 0))


def spoiled(n):
    """A false share of m at an honest coordinator."""
    n.born()
    c, lead = n.P[n.C[0]], Party(n, "coordinator")
    ask = c.ask
    c.ask = lambda **q: (lambda o: dict(m=(o["m"] + pow(lag((1, 2, 3), 0)[1], -1, Q)) % Q) if o and "m" in o else o)(ask(**q))
    sig = sign(n, lead=lead)[0]
    return sig is not None and not n.valid(M, sig)
