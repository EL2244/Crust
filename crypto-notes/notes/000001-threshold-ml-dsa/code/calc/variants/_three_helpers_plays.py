"""Plays for three_helpers_toy.py on form P and its options. Each gives True if the move worked. A play reads messages and the state of corrupt parties only, and then asks the judge."""
from _three_helpers_lead import *

TWO = ["c00", "h00"]
fresh_less = lambda plan: plan | dict(fresh=(bytes(32),) * len(plan["S"]), ev=(bytes(64),) * 2)


def small(net, bad=2): return Group(net, 2, 1, 1, bad)
def from_psi(p, q): return p[0] is not None and q[0] is not None and is_key(quotient(p[0] - q[0], 8 * (p[1] - q[1])))
def from_low(p, q): return p[0] is not None and q[0] is not None and is_key(solve(INV, (KEY.t + quotient(p[0] - q[0], 16 * (p[1] - q[1])))[:5] % Q))
def psi(g, B, a, msg=b"m", names=TWO): return (t := Attempt(g, B, a, msg)).upto(g.approve(names, msg), 3, low=fake), getattr(t, "c", 0)
def restart(p): return p.load(**dict(zip(("state", "tag"), p.save())))


def over(y, k):
    """y / k in the field, slot by slot."""
    r, b, e = np.eye(1, 11, dtype=np.int64).repeat(len(k), 0), k % Q, Q ** 11 - 2
    while e:
        r, b, e = (slotwise(r, b) if e & 1 else r), slotwise(b, b), e >> 1
    return slotwise(y % Q, r)


def unlift(v): return intt(v[:, :5].T) * pow(8, -1, Q) % Q


def unmask(g, plan, seeds):
    """The dealer answers alone, and E2 is corrupt. With the seeds of all names the first row gives the key."""
    req = fresh_less(plan)
    got, N = g.H[plan["roles"][0]].deal(req=req, olds={}), abc(plan["roles"])
    return bool(got) and is_key(got[1]["s"] + sum(F(k[N[i]], g.net.name(req), "s") for k in seeds for i in (0, 1)) + g.H[g.bad].s1[N[2]])


def until(g, make, tries=25, msg=b"m", names=TWO, judge=None, **lies):
    """Batches from make(), until the seeds of the hidden piece open on an attempt whose true values fail."""
    for _ in range(tries):
        B = make()
        if not B:
            return False
        for a in range(len(B["req"]["plan"])):
            t = Attempt(g, B, a, msg)
            if (judge or (lambda t: t.false(t.upto(g.approve(names, msg), **lies))))(t):
                return True
        if g.net.refused:
            return False


def nonce(net, how):
    """Two responses on one nonce."""
    g = small(net)
    B = g.batch(TWO, [0, 0])
    if how in ("side", "closed"):
        t, ap = [Attempt(g, B, a, b"m") for a in (0, 1)], g.approve(TWO, b"m")
        if how == "side":
            e = [x.first(ap) for x in t]
            low = [x.second(y) for x, y in zip(t, e)]
        else:
            low = [x.upto(ap, 2) for x in t]
        return from_psi(*[(None if y is None else x.third(fake(y)), x.c) for x, y in zip(t, low)])
    p = psi(g, B, 0)
    if how == "again":
        g.deliver(B)
        return from_psi(p, psi(g, B, 0, b"n"))
    if how == "lost":
        restart(g.S["h00"])
    if how == "lifted":
        g.batch(TWO, [0])
    C = B if how == "spent" else g.batch(TWO, [(B["rid"], 0)] * 2)
    return bool(C) and from_psi(p, psi(g, C, 1))


def low_twice(net, how):
    """Two low parts under one mask."""
    g = small(net)
    B, ap = g.batch(TWO, [0, 1]), g.approve(TWO, b"m")
    t, u = Attempt(g, B, 0, b"m"), Attempt(g, B, int(how == "label"), b"m")
    e = t.first(ap)
    p = t.second(e), t.c
    if how == "replay":
        restart(g.S["h00"]), g.deliver(B)
        ap = g.approve(TWO, b"m")
    if how != "once" and u.first(ap) is None:
        return False
    q = u.second((e + 1) % 64)
    return from_low(p, (q if q is None else q - u.row("low") + t.row("low"), u.c))


def told(net, how, form="plain"):
    """A false or failing value is told, and the hidden seeds open."""
    g = small(net)

    def run(t):
        ap = g.approve(TWO, b"m")
        if how in ("e", "seed", "outside"):
            return t.false(t.upto(ap, e={"e": lambda x: x + Q, "seed": lambda x: x + Q * (np.arange(33).reshape(3, 11) == 0), "outside": lambda x: (x + 1) % (64 if form == "plain" else Q)}[how]))
        low = t.upto(ap, 2)
        if how in ("low", "record"):
            x = None if t.passes(low) else t.third(low if how == "low" else fake(low))
            return x is not None and top_test(x) and t.false(t.fourth(x, None if how == "low" else low))
        x = t.third(low) if t.passes(low) else None
        if x is None or top_test(x):
            return False
        if how == "psi":
            return t.false(t.fourth(x))
        d = np.sign(fake(x) - x) * 3000 * ((x < 2000) | (x > Q - 2000))
        r = t.fourth(x + d), t.fourth(x + 2 * d)
        return r[1] is not None and t.false((2 * r[0] - r[1]) % Q)
    return until(g, lambda: g.batch(TWO, [0, 1, 2, 3], form=form), judge=run)


def forged(net, how):
    """A signature on a message with no approval for this key and registration, or two under one approval."""
    g, got = small(net), 0
    other = dict(key=dict(pk=public(OTHER.rho, OTHER.t)), prints=dict(prints=(b"",) * 3)).get(how, {})
    ap = {j: g.S[j].approve(**dict(ctx=b"", msg=b"m", pk=g.pk, prints=prints(g.S[j].seeds)) | other) for j in TWO}
    for _ in range(20):
        B = g.batch(TWO, [0, 1, 2, 3])
        for a in range(4):
            t = Attempt(g, B, a, b"m")
            e = t.first(ap)
            if e is None:
                return False
            low = t.second(e, b"other" if how == "mu" else None)
            x = t.third(low) if t.passes(low) else None
            if x is not None and top_test(x):
                msg = b"other" if how == "mu" else b"m"
                got += g.verifies(t.finish(x, t.fourth(x)), msg)
                if got and (g.pk, prints(g.S["h00"].seeds), formatted(b"", msg)) not in net.approved or got == 2:
                    return True


def sets(net, how):
    """The dealer on a set with no honest signer, or a set that repeats one."""
    g = Group(net, 3, 1, 2, 2)
    if how == "sixteen":
        B = g.batch(["c00"] + ["h00"] * 16, [0])
        x = B and Attempt(g, B, 0, b"m").row("e") + sum(F(k, B["rid"], "e", 0) for k in g.S["c00"].seeds.values())
        return bool(B) and same(x % 16, net.truth[B["rid"], 0, "w1"])
    names = ["c00", "c01"] if how == "short" else ["c00", "c00", "c01"]
    return unmask(g, g.plan(names, [0]), [g.S[j].seeds for j in names])


def twice(net, how):
    """The dealer answers one name twice, around a new registration or a move of pieces. The third row gives the key or the hidden lock key."""
    g = small(net)
    roles = (1, 0, 2)
    req, N, D0 = fresh_less(g.plan(TWO, [0], roles=roles)), abc(roles), g.H[1]
    rid, one, old = net.name(req), D0.deal(req=req, olds={})[1]["sg"][0], g.S["c00"].seeds
    if how == "prints":
        g.again("c00")
        two, new = D0.deal(req=req, olds={}), g.S["c00"].seeds
        mask = lambda k: sum(F(k[N[i]], rid, "sg", 0, 0) for i in (0, 1))
        return bool(two) and is_key(unlift(over(two[1]["sg"][0] - one + mask(new) - mask(old), (F(new[N[0]], rid, "K") - F(old[N[0]], rid, "K"))[:256])) + g.H[2].s1[N[2]])
    z = net.rng.integers(0, Q, (5, 256))
    if how == "part":
        [h.shift(d=z) for h in g.H]
    else:
        move(g, {0: -z, 1: z, 2: 0})
    two = D0.deal(req=req, olds={})
    return bool(two) and same(over(one - two[1]["sg"][0], lift(KEY.rho, z)), sum(F(g.S[j].seeds[2], rid, "K")[:256] for j in TWO) % Q)


def move(g, z, to=(0, 1, 2)):
    s1 = {J: (next(h.s1[J] for h in g.H if J != h.num) + z[J]) % Q for J in range(3)}
    return [g.H[i].take_up(**x | dict(job=g.H[i].job)) for i, x in enumerate(split(g.net, g.H, s1=s1, move=True)) if i in to]


def refresh(g):
    """A move by three shifts that sum to zero. A helper read before it and another read after it do not hold the key."""
    z = g.net.rng.integers(0, Q, (2, 5, 256))
    return move(g, {0: z[0], 1: z[1], 2: -z[0] - z[1]})


def in_turn(net):
    """Helper 0 is read before a refresh, and helper 2 after it."""
    g = Group(net, 2, 2, 0)
    early = {j: dict(k) for j, k in g.H[0].list.items()}
    refresh(g)
    [g.join(j) for j in g.S if j not in g.H[1].list]
    g.bad = 2
    return unmask(g, g.plan(sorted(g.S), [0], roles=(1, 0, 2)), [early[j] | g.H[2].list[j] for j in sorted(g.S)])


def between(net, how):
    """A corrupt dealer. Inside the exchange one evaluator takes up moved pieces, or a signer registers again."""
    z = {1: net.rng.integers(0, Q, (5, 256)), 2: net.rng.integers(0, Q, (5, 256))}
    z[0] = -z[1] - z[2]

    def make(g):
        req = g.request(g.plan(TWO, [0, 1, 2, 3]))
        B = req and g.prepare(req, between=lambda: move(g, z, (1,)) if how == "move" else g.again("c00"))
        if B and all(B["rows"]):
            B["rows"][0] = g.H[0].deal(req=req, olds={})[1]
            B["rows"][0]["s"] += z[2] * (how == "move")
            return g.deliver(B) and B
    return any(until(g, lambda: make(g), 1) for _ in range(15) for g in [small(net, 0)])


def olds(net, how, bad=0):
    """A named nonce with a false rounding, with moved seeds, or in another form."""
    g = small(net, None if how == "token" else bad)

    def make():
        B = g.batch(TWO, [0, 1])
        names = [(B["rid"], 0), (B["rid"], 1)]
        if how in ("pool", "hash"):
            g.again("c00")
        req = g.request(g.plan(TWO, names, form="bare" if how == "form" else "plain"))
        old = {n: (g.old[n][0] | pool_of(req) if how == "hash" else g.old[n][0], (g.old[n][1] + (how == "token")) % 8, g.old[n][2]) for n in names} if req else None
        C = req and g.prepare(req, old)
        return C if C and g.deliver(C) else None
    return until(g, make)


def shifted(net, how):
    """A named nonce on moved seeds. The corrupt signer knows its old and new streams, so a release shows the response and the hidden seed of the old nonce, where (T3) fails."""
    g, was = small(net, 0), {}

    def make():
        B = g.batch(TWO, [0, 1])
        names, was["seeds"] = [(B["rid"], 0), (B["rid"], 1)], g.S["c00"].seeds
        g.again("c00")
        req = g.request(g.plan(TWO, names))
        C = req and g.prepare(req, {n: (g.old[n][0] | pool_of(req) if how == "hash" else g.old[n][0],) + g.old[n][1:] for n in names})
        return C if C and g.deliver(C) else None

    def run(t):
        seeds = t.upto(g.approve(TWO, b"m"))
        if seeds is None:
            return False
        back = lambda use, J: F(was["seeds"][J], t.n[0], use, t.n[1]) - F(g.S["c00"].seeds[J], t.n[0], use, t.n[1])
        x, R = (t.psi + sum(back("xi", J) for J in range(3))) % Q, (seeds[2, 1] + back("Ru", 0)) % Q
        true = (net.truth[t.n + ("xi",)] + 8 * mul(t.c, KEY.s1)) % Q, sum(F(k[0], t.n[0], "Ru", t.n[1]) for k in (was["seeds"], g.S["h00"].seeds)) % Q
        return same((x, R), true) and not top_test(x)
    return until(g, make, judge=run)


def renamed(net):
    """Two signatures, and then the dealer on two old nonces under one name."""
    g, got = small(net), []
    while len(got) < 2:
        B = g.batch(TWO, [0])
        t = Attempt(g, B, 0, b"m")
        seeds = t.upto(g.approve(TWO, b"m"))
        got += [] if seeds is None else [(t, Gu(t.n, 0, seeds[0, 1]))]
    reqs = [fresh_less(g.plan(TWO, [t.n])) for t, _ in got]
    low = [g.H[0].deal(req=r, olds={t.n: t.req})[1]["att"][0]["low"] - g.H[2].pieces(r, net.name(r), [g.H[2].list[j] for j in TWO], 2, None)[1]["W"][0] for r, (t, _) in zip(reqs, got)]
    known = [sum(F(g.H[2].list[j][J], t.rid, "xi", 0) for j in TWO for J in (0, 1)) for t, _ in got]
    (t, u), (v, w) = got
    return is_key(quotient(t.psi - v.psi - known[0] + known[1] - 8 * solve(INV, (low[0] - low[1])[:5] * pow(16, -1, Q) % Q) - u + w, 8 * (t.c - v.c)))


def engine(net, how):
    """A premise of the adder: one pad for one message of the dealer, and one exchange for one name."""
    g = small(net)
    if how == "form":
        [g.H[0].deal(req=fresh_less(g.plan(TWO, [0], form=f)), olds={}) for f in ("plain", "seeds")]
        return net.twice
    req = g.request(g.plan(TWO, [0]))
    g.prepare(req)
    if how == "restart":
        restart(g.H[1])
    g.H[1].begin(req=req, olds={}, part=g.H[0].deal(req=req, olds={})[0][0])
    return net.rerun


def late(net, how):
    """A premise of the adder: an exchange reads only seeds that were listed before the evaluator drew its value."""
    g = small(net, 0)
    if how == "plan":
        ev = tuple(g.H[i].open(plan=g.plan(TWO, [0])) for i in (1, 2))
        g.again("c00")
    else:
        g.anew("c00")
        hello = g.S["c00"].greet(trio=g.trio, replaces=False)
        replies = g.S["c00"].reply(offers=[h.offer(name="c00", hello=hello) for h in g.H])[0]
        ev = tuple(g.H[i].open(plan=g.plan(TWO, [0])) for i in (1, 2))
        g.carry("c00", replies)
    return None not in ev and g.prepare(fresh_less(g.plan(TWO, [0])) | dict(ev=ev)) and net.late


def loose(net, how):
    """Batches in a form that the settings lack, with a nonce that no attempt names, or after a timeout."""
    g = small(net)
    [h.settings(T=2, forms=("plain",)) for h in g.H]
    if how == "timeout":
        B = g.batch(TWO, [0, 0])
        t = Attempt(g, B, 0, b"m")
        low = t.upto(g.approve(TWO, b"m"), 2)
        t.ask("close", timeout=True)
        return from_psi((t.third(fake(low)), t.c), psi(g, B, 1))
    return until(g, lambda: g.batch(TWO, [0, 1], **dict(form=dict(form="bare"), unnamed=dict(new=3))[how]), 3, low=fake, psi=fake)


def token_in_turn(net):
    """Helper 1 is read before a refresh, and helper 2 is corrupt after it. An old nonce comes with a false rounding."""
    g = small(net, None)
    tk = g.H[1].tk
    refresh(g)
    [g.join(j) for j in TWO]
    g.bad, g.H[2].corrupt = 2, True

    def make():
        B = g.batch(TWO, [0, 1])
        names = [(B["rid"], 0), (B["rid"], 1)]
        req = g.request(g.plan(TWO, names))
        C = req and g.prepare(req, {n: (g.old[n][0], x, (H("token", tk, n, x), b"")) for n in names for x in [(g.old[n][1] + 1) % 8]})
        return C if C and g.deliver(C) else None
    return until(g, make)


def spoiled(net):
    """A corrupt E2 shifts the high bits in the adder, and the check fails."""
    g = small(net)
    net.lie = 1

    def make():
        B = g.prepare(g.request(g.plan(TWO, [0, 1, 2, 3])))
        if B and B["rows"][1]:
            return g.deliver(B) and B
    return until(g, make)


def listed(net, bad, form="seeds"):
    """A false list beside the verdicts that the corrupt helper can form."""
    g = small(net, bad)

    def make():
        B = g.prepare(g.request(g.plan(TWO, [0, 1, 2, 3], form=form)))
        B["shown"] = [(x + 1) % 16 for x in B["shown"]] if form == "seeds" else [{J: H("R", B["rid"], a, J, np.zeros(11, np.int64)) for J in range(3)} for a in range(4)]
        if bad:
            k = lambda j, J: g.H[bad].list[j].get(J, bytes(32))
            B["verdicts"] = [[verdict(net, k(j, 3 - role), k(j, 0), B["rid"], role, B["shown"] if form == "seeds" else [{i: x[i] for i in HOLD[role]} for x in B["shown"]]) for j in TWO] for role in (1, 2)]
        return g.deliver(B) and B
    return until(g, make) if form == "seeds" else until(g, make, judge=lambda t: shown(g, t, True))


def shown(g, t, locks):
    """With no oracle: the masks leave after false values."""
    x = t.upto(g.approve(TWO, b"m"), 3, low=fake)
    if locks and x is not None:
        t.fourth(fake(x))
    return t.ask("fifth", R=np.zeros((3, 11), np.int64)) is not None and not g.stock(t.rid, t.a, t.w1, t.c)


def preimage(net, locks):
    g = small(net)
    return until(g, lambda: g.batch(TWO, [0, 1], form="bare"), judge=lambda t: shown(g, t, locks))


def parts(net):
    """A corrupt E1 reads the dealer's part for lock A."""
    g = small(net, 1)
    req = fresh_less(g.plan(TWO, [0]))
    rid, got = net.name(req), g.H[0].deal(req=req, olds={})[1]["sg"][0]
    k = [g.H[1].list[j][2] for j in TWO]
    return is_key(unlift(over(got + sum(F(x, rid, "sg", 0, 0) for x in k), sum(F(x, rid, "K")[:256] for x in k))) + g.H[1].s1[0])


def false_key(net, how):
    """A request with t0 = 0, on which (T2) always passes, or with another matrix under an approval for that key."""
    g = small(net)
    more = dict(t=(KEY.t - KEY.t0) % Q) if how == "t" else dict(rho=OTHER.rho)

    def run(t, spent=set()):
        low = None if t.n in spent else t.upto(g.approve(TWO, b"m", public(t.req["rho"], t.req["t"])), 2)
        if low is None or not t.passes(low) or how == "t" and low_test(t.w1, t.c, low, KEY.t0):
            return False
        x = t.third(low)
        spent.add(t.n)
        return x is not None and top_test(x) and t.false(t.fourth(x))
    return until(g, lambda: g.batch(TWO, [0] * 60 + [1, 2, 3] if how == "t" else [0, 1, 2, 3], **more), 150 if how == "t" else 10, judge=run)


def part(net, how):
    """The part at the signers, with a false d at all of them, after a second move, with no d after a refresh, with a false d between open and accept, or with the true d on new pieces."""
    g = small(net)
    d, false = net.rng.integers(0, Q, (2, 5, 256))
    [h.shift(d=d) for h in g.H]
    if how == "second" and not all([h.shift(d=false) for h in g.H]):
        return False
    if how == "refresh":
        move(g, {0: false, 1: -false, 2: 0})
    [g.join(j) for j in TWO], [g.S[j].part(d=false) for j in TWO if how != "refresh"]
    if how == "new":
        [h.take_up(**x) for h, x in zip(g.H, split(net, g.H))], [g.join(j) for j in TWO], [g.S[j].part(d=d) for j in TWO]
    if how == "lost":
        [g.S[j].part(d=d) for j in TWO]
        return sign(g, TWO, b"m") and g.S["h00"].part(d=false) and not same(g.S["h00"].d, d)
    if how == "early":
        [g.S[j].part(d=d) for j in TWO]
        reqs = [g.request(g.plan(TWO, [0, 1, 2, 3])) for _ in range(25)]
        [g.S[j].part(d=false) for j in TWO]
        return until(g, lambda: (B := g.prepare(reqs.pop())) and g.deliver(B) and B)
    return until(g, lambda: g.batch(TWO, [0, 1, 2, 3], **(dict(hd=H("d", false)) if how == "helper" else {})))
