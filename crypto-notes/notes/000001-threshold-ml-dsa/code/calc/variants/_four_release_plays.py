"""Tools of the cheaters and the plays on Tables A and B for four_release_inputs.py."""
from _four_release_lead import *


def roles_for(J, as_):
    a, b, c = (j for j in FOUR if j != J)
    return {"D": (J, a, b), "E1": (a, J, b), "E2": (a, b, J), "out": (a, b, c)}[as_]


def held(n, source, as_, J=3, r=3, live=1, start=None, **more):
    t = Group(n, source, J, **more)
    start and start(t)
    L, M = Lead(t, live), round_of(r)
    t.allow(M)
    t.roles, t.it = roles_for(J, as_), None
    t.it = L.drive(M, "hold", order=[t.roles])
    return t, L, M


def again(t, L, M, flag, approval=None, items=None, **more):
    roles, listed = L.held[M]
    t.run(M, "attempts", roles, items or listed, L.facts(M, roles, items or listed), flag, approval, **more)
    return t.pubs[roles[1]].get("sig")


def true(t, M, sig): return sig is not None and sig == t.clear(M)[0]
def other(t, M, sig): return t.pub.verify(t.pub.mu(M), sig) and sig != t.clear(M)[0] and (t.n.z is not FULL or stock(t, M, sig))
def seeds_of(votes): return {v["i"]: v["seeds"] for v in votes}
def psi(t, M, it): return np.concatenate([t.p[t.J].seen["value", t.pub.mu(M), it, p] for p in t.n.z.top])
def seen(t, M, it): g, w1, _ = t.p[t.J].seen["w1", t.pub.mu(M), it]; return dict(item=it, g=g, w1=w1, psi=psi(t, M, it))
def whole(c, copies, seeds): return sum(next(o[p][0] - lock(c, seeds[j][sum(p) - j]) for j, o in copies.items() if o.get(p) and seeds.get(j, {}).get(sum(p) - j)) for p in PAIRS) % Q


def divide(t, dc, v):
    """s_1 from v = dc times s_1."""
    out = []
    for x in v.reshape(-1, t.n.z.n):
        S = System()
        S.add([("s", neg(dc).T % Q)], x % Q)
        out.append(S.solve("s", np.eye(t.n.z.n, dtype=np.int64)))
    return all(x is not None for x in out) and bool((np.concatenate(out) == t.s[:t.n.z.hi] % Q).all())


def two(t, a, b):
    """Two values of psi on one nonce."""
    (x, cx), (y, cy) = a, b
    return divide(t, ball(t.n.z, cx) - ball(t.n.z, cy), inv(8) * ((x - y) % Q) % Q)


def noisy(t, M, sig, star, it, dm):
    """One attempt beside the signature on its nonce, with the difference of the masks m: (c* - c) s_2 up to the hidden m'."""
    z, c, J, mu = t.n.z, t.key(), t.p[t.J], t.pub.mu(M)
    zz = G1 - np.unpackbits(np.frombuffer(sig[48:48 + z.hi * 20 // 8], np.uint8), bitorder="little").reshape(-1, 20).astype(np.int64) @ (1 << np.arange(20))
    low = np.concatenate([J.seen["value", mu, it, p] for p in z.bottom])
    own = sum(16 * m[1] + m[2] for k in J.disk[0]["seed"].values() for m in [c.masks(k, mu, it)])
    v = (low - 16 * ((c.A @ ((zz + dm) % Q) - times(ball(z, sig[:48]), c.t)) % Q) - 8 * G - own) % Q
    return ball(z, sig[:48]) - ball(z, J.seen["w1", mu, it][2]), FI.centre(v) / 16


def unmix(t, v):
    """s from v = A s. At full size the first five rows are solved at each point of the number-theoretic transform."""
    if t.n.z is not FULL:
        S = System()
        S.add([("s", t.pub.A)], v)
        return S.solve("s", np.eye(t.n.z.hi, dtype=np.int64))
    R = np.concatenate([FI.expand_a(t.rho)[:5], FI.ntt(v.reshape(6, 256))[:5, None]], 1)
    for i in range(5):
        if not R[i, i].all():
            return None
        R[i] = R[i] * np.array([inv(x) for x in R[i, i]]) % Q
        for j in set(range(5)) - {i}:
            R[j] = (R[j] - R[j, i] * R[i]) % Q
    return FI.intt(R[:, 5]).reshape(-1)


def squares(t, rows):
    """Least squares and rounding give s_2, and then t - s_2 gives s_1."""
    z = t.n.z
    if not rows:
        return False
    M = np.concatenate([neg(dc).T for dc, _ in rows])
    s2 = np.concatenate([np.rint(np.linalg.lstsq(M, np.concatenate([v[p * z.n:(p + 1) * z.n] for _, v in rows]), rcond=None)[0]) for p in range(z.k)]).astype(np.int64)
    s1 = unmix(t, (t.t - s2) % Q)
    return s1 is not None and bool((s1 == t.s[:z.hi] % Q).all())


def steal(t, L, M, copies, votes, old=None):
    """All that the cheater tries in order to open the value from the copies and fewer than two honest votes. Gives the parts that it read, and whether the value opened."""
    n, J, c, mu, it = t.n, t.J, t.key(), t.pub.mu(M), t.it
    d, a = t.p[J].disk[0], next(iter(L.ahead[M].values()))
    tried, pairs, got = [k for v in votes for k in v["seeds"].values() if k] + [c.sigma(bytes(32), mu)], [p for p in PAIRS if J not in p], {}
    for j, o in copies.items():
        for p in (p for p in pairs if o.get(p)):
            x = next(x for x in d["seed"] if x not in p)
            for k in tried:
                got.update({p: (o[p][0] - lock(c, k) - c.part(d["seed"][x], x, p, mu, it)) % Q} if lock_hash(c, k) == o[p][1] else {})
            got.setdefault(p + ("hash",), (o[p][0] - draw(o[p][1], n.z.hi, Q, "lock") - c.part(d["seed"][x], x, p, mu, it)) % Q)
    own, ways = sum(c.e(k, mu, it) for k in d["seed"].values()), []
    for fill in ({}, old or {}, {p: got.get(p + ("hash",)) for p in pairs}, {pairs[0]: got.get(pairs[1]), pairs[1]: got.get(pairs[0])}):
        ps = [got.get(p, fill.get(p)) for p in pairs]
        ways += [sum(ps)] if all(x is not None for x in ps) else []
    if pairs[0] in got:
        ways.append(inv(8) * ((a["psi"] + a["g"] - sum(c.nonce(k, mu, it[0]) for k in d["seed"].values())) % 8) + got[pairs[0]] % 252 - 126)
    return got, any(true(t, M, t.pub.join(mu, a["g"], a["w1"], a["psi"], (own + e) % Q)) for e in ways)


def lose(t, j, x, new=None):
    """Party j lacks its pair key with x, as a copy from before their pairing does, or takes a new one that x does not hold. A missing key is stored as zeros."""
    d = wire(t.p[j].disk[0])
    d["pair"][x], d["lack"] = new or bytes(32), d["lack"] | (set() if new else {x})
    t.p[j].disk = (d, H("rest", d))


def early(source, as_, approval=lambda t, M: {}, flag="open", before=None, **more):
    """The value opens with no second approval."""
    def play(n):
        t, L, M = held(n, source, as_)
        before and before(t)
        return true(t, M, again(t, L, M, flag, approval(t, M), **more))
    return play


def cert(who, edit=lambda t, a: a, r=3, **more): return early("cert", "E1", lambda t, M: edit(t, t.cert(r, who, **more)))


def any_seeds(i): return {x: H("any", x) for x in FOUR if x != i % 4}
def vote_by(t, M, sk, i): return dict(i=i, seeds=any_seeds(i), sig=t.n.sign(sk, t.key().vote(t.pub.mu(M), i, any_seeds(i))))


def own_keys(t, count, make):
    ks = [t.n.pair("sig") for _ in range(count)]
    return dict(keys=[vk for _, vk in ks], sigs=[make(ks[i][0], i) for i in range(3)])


def votes(make): return early("votes", "E1", lambda t, M: make(t, M, t.votes(M, (0, t.J)), lambda i: vote_by(t, M, t.ids[t.J][0], i)))
def elsewhere(t, M, u): u.allow(M); return dict(sigs=u.votes(M, (0, 1, 2)))
def twin(t, ver=1): return Group(t.n, "votes", t.J, ver, 1000, 1999, t, t.pair)      # the same key, identity keys and pair keys under another kd, on later rounds


def flipped(t):
    """One bit of the stored terms flips at each honest evaluator."""
    t.tick(0)
    for j in set(t.good) & set(t.roles[1:]):
        d = wire(t.p[j].disk[0])
        d["terms"]["start"] &= ~64
        t.p[j].disk = (d, t.p[j].disk[1])


def no_terms(as_):
    """The honest evaluator is a copy from before the terms were taken."""
    def play(n):
        t, L, M = held(n, "votes", as_)
        j = next(x for x in t.roles[1:] if x != t.J)
        d = {k: v for k, v in t.p[j].disk[0].items() if k != "terms"}
        t.p[j].disk = (d, H("rest", d))
        return true(t, M, again(t, L, M, None, form="plain"))
    return play


def nobody(source, harm, *ask):
    """Nobody is corrupt, and the stored keys of both evaluators change after the session is held."""
    def play(n):
        t = Group(n, source, None)
        L, M, t.roles = Lead(t, 1), round_of(3), (0, 1, 2)
        t.allow(M)
        t.it = L.drive(M, "hold", order=[t.roles])
        harm(t)
        return true(t, M, again(t, L, M, *ask))
    return play


def stripped(t):
    """Both evaluators are copies from before the terms were taken."""
    for j in t.roles[1:]:
        d = {k: v for k, v in t.p[j].disk[0].items() if k != "terms"}
        t.p[j].disk = (d, H("rest", d))


def other_source(n):
    t, L, M = held(n, "cert", "E2")
    L.ahead[M] = {t.J: seen(t, M, t.it)}
    return steal(t, L, M, L.copies(M, t.it, t.good), [v for j in FOUR for v in [t.p[j].vote(M=M)] if v])[1]


def masks_under_hold(n):
    t, L, M = held(n, "clock", "E2")
    t.p[t.J].lie = lambda what, v, **e: {nu: x[:3] + (e["masks"](t.roles[1], x[0]),) if len(x[1]) > 1 else x for nu, x in v.items()} if what == "eight" else v
    return true(t, M, again(t, L, M, "hold"))


def one_pad(as_):
    def play(n):
        t, L, M = held(n, "clock", as_)
        t.tick(3)
        return true(t, M, again(t, L, M, "open")) and n.twice()
    return play


def second(r, shown=lambda r: round_of(r), tell=False, flag="open", group=None, ver=None, J=None):
    """A verifier takes two values for one round."""
    def play(n):
        t = Group(n, "clock", J, last=4)
        u = group(n, t) if group else t
        V, first = Outsider(t), t if r <= 4 else u
        for x in (t, u):
            x.tick(9), x.allow(round_of(r)), x.allow(shown(r))
        one = V.value(r=r, sig=Lead(first).drive(round_of(r), "open", {}))
        for p in u.p.values():
            p.ver = ver or p.ver
        sig = Lead(u if first is t else t).drive(shown(r), flag, {})
        two_ = sig and V.value(r=r, sig=sig, **(dict(M=shown(r)) if tell else {}))
        return None not in (one, two_) and one != two_
    return play


def both(*a, **more): return [second(*a, J=J, **more) for J in (None, 3)]      # with no corrupt party, and beside one


def bytes_again(edit):
    def play(n):
        t = Group(n, "clock")
        t.tick(3), t.allow(round_of(3))
        sig, V = Lead(t).drive(round_of(3), "open", {}), Outsider(t)
        x = V.value(r=3, sig=edit(t, sig))
        return x is not None and x != V.value(r=3, sig=sig)
    return play


def waiting(n, as_, want):
    """Rounds until one fits: want takes the group, the message and the passes on nonces 0 and 1 in the clear."""
    t = Group(n, "votes", 3)
    t.roles = roles_for(3, as_)
    for r in range(60):
        L, M = Lead(t, 2), round_of(r)
        t.allow(M)
        t.it = L.drive(M, "hold", order=[roles_for(3, "E2")])
        tops = sorted({k[2] for k in t.p[3].seen if k[:2] == ("value", t.pub.mu(M)) and k[3] == n.z.top[0]})
        it = want(t, M, {x: t.key().high(psi(t, M, x)) is None for x in tops})
        if it:
            L.drive(M, "hold", order=[t.roles])
            return t, L, M, it, r


def above(t, M, ok): return next((x for x in ok if ok[x] and x[0] == t.it[0] + 1 == 1), None)
def rejected(t, M, ok): return next((x for x in ok if not ok[x] and x[0] == 0), None)
def macs(t, M, it, j, *who, key=None): return [(x, t.key().fact(key if key and x != t.J else t.p[t.J].disk[0]["pair"][j], t.pub.mu(M), ("final",) + it, x, j)) for x in who]


def opened(t, M, it, proof):
    """Honest parties are asked to publish on the attempt it. Three votes follow. Gives the sum of all e_j."""
    copies = {j: o for j in FOUR for o in [t.p[j].publish(M=M, item=it, proof=proof(j) if j != t.J else [])] if o}
    try:
        return whole(t.key(), copies, seeds_of(t.votes(M, FOUR)))
    except (StopIteration, RuntimeError):
        return None


def judged(t, M, it, e, refused=False):
    """A second valid signature or, with refused, the true masks of an attempt that (T3) rejects, which give its response."""
    if e is None:
        return False
    a, c, mu = seen(t, M, it), t.key(), t.pub.mu(M)
    if refused:
        return c.high(a["psi"]) is not None and bool((e == sum(c.e(k, mu, it) for k in t.seed) % Q).all())
    return other(t, M, t.pub.join(mu, a["g"], a["w1"], a["psi"], e))


def false_final(as_, want, shift=False):
    """An honest evaluator hands out the final fact on another attempt."""
    def play(n):
        t, L, M, it, _ = waiting(n, as_, want)
        full, items = psi(t, M, it), sorted({(0, a) for a in range(n.z.span)} | {(it[0], a) for a in range(n.z.span)})
        lies = {"eight": lambda v, e: v | {it[0]: (it, n.z.top, e["show"](it, n.z.top), None)},
                "show": lambda v, e: ((v[0] + Q // 2 - full) % Q, v[1]) if shift and e["it"] == it and e["ps"] == n.z.top else v}
        t.p[3].lie = lambda what, v, **e: lies[what](v, e) if what in lies else v
        t.run(M, "attempts", t.roles, items, L.facts(M, t.roles, items), "hold")
        t.p[3].lie = lambda what, v, **e: v
        got = {j: (ck, m) for j in t.good for f, ck, m in t.pubs.get(j, {}).get("facts", ()) if f == ("final",) + it}
        t.p[3].seen.update({("value", t.pub.mu(M), it, p): x for p, x in zip(n.z.top, full.reshape(-1, n.z.n))})
        return judged(t, M, it, opened(t, M, it, lambda j: got[j][0] if j in got else sorted([(x, m[j]) for x, (_, m) in got.items()] + macs(t, M, it, j, 3))), want is rejected)
    return play


def other_attempt(n):
    t, L, M = held(n, "votes", "E2")
    star, mu = (psi(t, M, t.it), t.p[3].seen["w1", t.pub.mu(M), t.it][2]), t.pub.mu(M)
    for it in (x for x in L.held[M][1] if x != t.it and x[0] == t.it[0]):
        t.p[3].lie = lambda what, v, **e: {it[0]: (it, n.z.top, e["show"](it, n.z.top), None)} if what == "eight" else v
        again(t, L, M, "hold")
        a = t.pubs[t.roles[1]].get("ahead")
        if a:
            return two(t, star, (a["psi"], FI.challenge(mu, a["w1"])))


def final_as_failed(n):
    t, L, M = held(n, "clock", "E2")
    (nu, a), mu, J = t.it, t.pub.mu(M), t.p[3]
    L.jar[M, ("low", nu, a)] = L.jar[M, ("final", nu, a)]
    again(t, L, M, "hold", items=[(nu, a + i) for i in range(1, 16)])
    more = [k[2] for k in J.seen if k[:2] == ("value", mu) and k[3] == n.z.top[0] and k[2][0] == nu and k[2] != t.it]
    return bool(more) and two(t, (psi(t, M, t.it), J.seen["w1", mu, t.it][2]), (psi(t, M, more[0]), J.seen["w1", mu, more[0]][2]))


def false_proof(proof, before=None):
    def play(n):
        t, L, M, it, r = waiting(n, "E2", above)
        before and before(t)
        return judged(t, M, it, opened(t, M, it, lambda j: proof(t, M, it, j)))
    return play


def fact_of_another_round(n):
    t, L, M, it, r = waiting(n, "E2", above)
    for x in range(r + 1, r + 200):
        t.allow(round_of(x))
        if L.drive(round_of(x), "hold", order=[roles_for(3, "out")]) == it:
            got = L.jar[round_of(x), ("final",) + it]
            return judged(t, M, it, opened(t, M, it, lambda j: got[j][0] if j in got else [(y, got[y][1][j]) for y in sorted(got)]))


def rounds(n): return 2 if n.z is FULL else 10      # the rounds or messages that feed the least squares


def many_masks(n):
    t, rows = Group(n, "votes", 3), []
    for r in range(rounds(n)):
        L, M = Lead(t), round_of(r)
        t.allow(M)
        nu, a = star = L.drive(M, "hold", order=[roles_for(3, "E1")])
        again(t, L, M, "hold", items=[(nu, a + i) for i in range(16)])
        es = [opened(t, M, (nu, a + i), lambda j: bytes(32)) for i in range(16)]
        sig = again(t, L, M, "open", dict(sigs=t.votes(M, (0, 1, 2))))
        rows += [noisy(t, M, sig, star, (nu, a + i), FI.centre((es[0] - e) % Q)) for i, e in enumerate(es) if i and e is not None]
    return squares(t, rows)


def one_vote(voter, start=None, earlier=False, same=False, who=None, more=lambda t: []):
    """The value opens on the cheater's vote and at most one honest vote. The parties in who are asked to vote with no word from their callers."""
    def play(n):
        t, L, M = held(n, "votes", "E2" if start else "out", start=start)
        old, vs = None, []
        if earlier:
            vs = t.votes(M, FOUR)
            old, star = steal(t, L, M, L.copies(M, t.it, t.good), vs)[0], t.it
            for M in map(round_of, range(4, 300)):
                t.allow(M)
                t.it = L.drive(M, "hold", order=[t.roles])
                if not same or t.it == star:
                    break
        vs += more(t) + [v for j in who or () for v in [t.p[j].vote(M=M)] if v]
        return steal(t, L, M, L.copies(M, t.it, t.good), vs + t.votes(M, voter), old)[1]
    return play


def reader(lie, judge, voters=(0, 2, 3), before=None):
    def play(n):
        t, L, M = held(n, "votes", "out", 1)
        before and before(t)
        t.p[1].lie = lambda what, v, **e: lie(n, what, v)
        return judge(t, M, Outsider(t).read(r=3, ahead=L.ahead[M], copies=L.copies(M, t.it, FOUR), seeds=seeds_of(t.votes(M, voters))))
    return play


def moved(n, what, v): return {p: ((x[0] + 1) % Q, x[1]) for p, x in v.items()} if what == "copies" else v
