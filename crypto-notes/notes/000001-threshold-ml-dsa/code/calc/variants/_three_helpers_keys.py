"""Plays for three_helpers_toy.py on registration, stores, reports and form K."""
from _three_helpers_plays import *

PAIR = ["c00", "c01"]


def with_one(g, j, seeds, roles=(0, 1, 2)):
    """The dealer on the corrupt names and on j, under the seeds that the adversary holds for j."""
    plan = g.plan(PAIR, [0], roles=roles)
    return unmask(g, plan | dict(S=plan["S"] + ((j, prints(seeds)),)), [g.S[c].seeds for c in PAIR] + [seeds])


def copies(net, how):
    """Fifteen corrupt names carry the boxes of an honest signer, which then accepts a batch on all sixteen names."""
    g = Group(net, 16, 0, 15)
    h = g.S["h00"] = Signer(net, "h00", g.trio)
    [g.anew(j) for j in g.S]
    hello = h.greet(trio=g.trio, replaces=False)
    got = h.reply(offers=[x.offer(name="h00", hello=hello) for x in g.H])
    for c in sorted(set(g.S) - {"h00"}):
        od = [[H(x.offer(name=c, hello=b"")[0]), r["od"]][how == "named"] for x, r in zip(g.H, got[0])]
        g.carry(c, [dict(od=o, boxes=r["boxes"], sig=net.sign(g.S[c].sk, "reply", to(net, x.vk), o, r["boxes"])) for x, o, r in zip(g.H, od, got[0])])
    g.carry("h00", got[0])
    plan = g.plan([], [0]) | dict(S=tuple((j, got[1]) for j in sorted(g.S)))
    mine, req = h.open(plan=plan), g.request(plan, signers=False)
    B = req and g.prepare(req | dict(fresh=(mine,) * 16))
    return bool(B) and h.accept(req=B["req"], verdicts=tuple(v[-1] for v in B["verdicts"]), shown=[]) and same(Attempt(g, B, 0, b"m").row("e") % 16, net.truth[B["rid"], 0, "w1"])


def offered(net, how):
    """An offer on keys of the adversary stands for that of helper 0. Or helper 0 is read while its offer waits, a refresh follows, and helper 2 is corrupt after it.
    The read gives the keys of this offer, or the identity key, which helper 0 then replaces."""
    g = Group(net, 3, 1, 2, 2 if how == "keys" else None)
    h = g.S["h00"]
    g.anew("h00")
    hello = h.greet(trio=g.trio, replaces=False)
    first = g.H[0].offer(name="h00", hello=hello)
    if how == "keys":
        first, keys = false_offer(g, 0, hello)
    else:
        keys, sk = dict(g.H[0].tries["h00"][1]), g.H[0].sk
        if how == "signed":
            g.H[0].sk, g.H[0].vk = net.pair("sig")
            g.trio = tuple(x.vk for x in g.H)
        refresh(g)
        g.bad, g.H[2].corrupt = 2, True
        [g.join(c) for c in PAIR]
        if how == "signed":
            first, keys = false_offer(g, 0, hello, sk)
    got = h.reply(offers=[first] + [x.offer(name="h00", hello=hello) for x in g.H[1:]])
    if not got:
        return False
    echo = [x.take(name="h00", **r) for x, r in zip(g.H, got[0])]
    g.H[1].enter(name="h00", echoes={0: echo[2][0], 2: (echo[0] or {}).get(2)})
    return with_one(g, "h00", g.H[2].taken["h00"] | unboxed(net, keys, got[0][0]), (1, 0, 2))


def false_offer(g, i, hello, sk=None, run=None):
    """An offer to h00 in the name of helper i, on keys of the adversary and under the identity key sk, or that of c00."""
    keys = {J: g.net.pair("kem") for J in range(3) if J != i}
    body = (run or g.H[i].run, i, "h00", hello, tuple(keys[J][1] for J in sorted(keys)))
    return (body, g.net.sign(sk or g.S["c00"].sk, "offer", dear(g.net, g.S["h00"].vk), body)), keys


def unboxed(net, keys, r): return {J: xor(box, pad(net, net.decaps(keys[J][0], ct), r["od"], J)) for J, (ct, box) in zip(sorted(keys), r["boxes"])}


def renewed(net, how):
    """The seeds of h00 are read, and it begins a new try. Once it has replied, the callers count it as a new signer and admit one more corrupt name. The offers are those of its last try, offers for another name, or false ones."""
    g = Group(net, 3, 1, 2, 2)
    h = g.S["h00"]
    [y.remove(name="c01") for y in g.H], g.anew("h00")
    hello = h.greet(trio=g.trio, replaces=False)
    offers = [y.offer(name="h00", hello=hello) for y in g.H]
    g.carry("h00", h.reply(offers=offers)[0])
    old, hello = dict(h.seeds), h.greet(trio=g.trio, replaces=False)
    if how == "other":
        vk = net.pair("sig")[1]
        [y.admit(name="h01", vk=vk) for y in g.H]
        offers = [y.offer(name="h01", hello=hello) for y in g.H]
    if how == "false":
        offers = [false_offer(g, i, hello)[0] for i in range(3)]
    h.reply(offers=offers) or g.again("h00")
    g.join("c01")
    return with_one(g, "h00", old)


def back(net, how):
    """A removed name registers again with no word of a caller: c01 after the new seeds of h00 were read, or h00 after its identity key was read."""
    g = Group(net, 3, 1, 2, 2)
    [y.remove(name="c01") for y in g.H], g.again("h00")
    j, p, h = "c01", g.S["c01"], g.S["h00"]
    if how == "key":
        j, p = "h00", Signer(net, "h00", g.trio, True)
        p.sk, p.vk = h.sk, h.vk
        [y.remove(name="h00") for y in g.H], g.join("c01")
    hello = p.greet(trio=g.trio, replaces=False)
    offers = [y.offer(name=j, hello=hello) for y in g.H]
    return None not in offers and g.carry(j, p.reply(offers=offers)[0]) and with_one(g, "h00", (p if how == "key" else h).seeds)


def relayed(net):
    """Strangers pass on the offers of the true helpers as their own. An approval in that registration then signs under the true key."""
    g, Z = small(net), [net.pair("sig") for _ in range(3)]
    h = g.S["h00"]
    g.anew("h00")
    hello = h.greet(trio=tuple(vk for _, vk in Z), replaces=False)
    offers = [(b, net.sign(sk, "offer", dear(net, h.vk), b)) for (b, _), (sk, _) in zip([x.offer(name="h00", hello=hello) for x in g.H], Z)]
    return g.carry("h00", h.reply(offers=offers)[0]) and sign(g, TWO, b"m")


def usurped(net, how):
    """T names with seeds of the adversary on the list of the dealer."""
    g = Group(net, 3, 1, 2, 2)
    h, x = g.S["h00"], Signer(net, "h00", g.trio, True)
    if how == "reply":
        g.anew("h00")
        hello = x.greet(trio=g.trio, replaces=False)
        g.carry("h00", x.reply(offers=[y.offer(name="h00", hello=hello) for y in g.H])[0])
        return with_one(g, "h00", x.seeds)
    if how == "second":
        x.name, x.sk, x.vk = "d00", g.S["c00"].sk, g.S["c00"].vk
        return g.join("d00", x) and with_one(g, "d00", x.seeds)
    if how == "strangers":
        Z = [Helper(net, i, 1, True) for i in range(3)]
        [z.take_up(**y) for z, y in zip(Z, split(net, Z, OTHER))], [z.admit(name="h00", vk=h.vk) for z in Z]
        hello = h.greet(trio=tuple(z.vk for z in Z), replaces=False)
        [z.take(name="h00", **r) for z, r in zip(Z, h.reply(offers=[z.offer(name="h00", hello=hello) for z in Z])[0])]
        return with_one(g, "h00", Z[0].taken["h00"] | Z[1].taken["h00"])
    [y.remove(name="c01") for y in g.H]
    if how == "stolen":
        g.again("h00")
        old = dict(h.seeds)
        g.join("h00", to=(1, 2)) or g.again("h00")
        g.join("c01")
        return with_one(g, "h00", old)
    g.anew("h00")
    x.sk, x.vk = h.sk, h.vk
    hello = x.greet(trio=g.trio, replaces=False)
    echo = [y.take(name="h00", **r) for y, r in zip(g.H, x.reply(offers=[y.offer(name="h00", hello=hello) for y in g.H])[0])]
    [y.remove(name="h00") for y in g.H], g.join("c01")
    g.H[0].enter(name="h00", echoes={1: echo[2][1], 2: echo[1][2]})
    return with_one(g, "h00", x.seeds)


def waiting(net):
    """Seeds of a first try wait, and no helper lists them. They are read, and the name registers again."""
    g = Group(net, 3, 0, 2, 2)
    [y.remove(name="c01") for y in g.H]
    h = g.S["h00"] = Signer(net, "h00", g.trio)
    [y.admit(name="h00", vk=h.vk) for y in g.H]
    hello = h.greet(trio=g.trio, replaces=False)
    echo = [y.take(name="h00", **r) for y, r in zip(g.H, h.reply(offers=[y.offer(name="h00", hello=hello) for y in g.H])[0])]
    old = dict(h.seeds)
    hello = h.greet(trio=g.trio, replaces=False)
    offers = [y.offer(name="h00", hello=hello) for y in g.H]
    g.H[0].enter(name="h00", echoes={1: echo[2][1], 2: echo[1][2]})
    g.carry("h00", h.reply(offers=offers)[0], to=(1, 2)), g.join("c01")
    return with_one(g, "h00", old)


def others(net, how):
    """Requests with other prints under an honest name, roles that repeat a helper, or 65 attempts."""
    g = small(net)
    more = dict(prints=dict(S=g.plan(TWO, [])["S"][:1] + (("h00", prints(g.S["c00"].seeds)),)), roles=dict(roles=(0, 1, 1)), caps={})[how]
    return until(g, lambda: g.batch(TWO, [0] * (65 if how == "caps" else 4), **more), 1, low=fake, psi=fake)


def stored(net):
    g = Group(net, 3, 1, 2, 2)
    state, tag = g.H[0].save()
    g.H[0].load(state=state | dict(T=2), tag=tag)
    return unmask(g, g.plan(PAIR, [0]), [g.S[j].seeds for j in PAIR])


def reports(net, how):
    """A reader takes a key that honest helpers have held at a lower T, for another name or key, in other runs, beside strangers or from another owner."""
    g = Group(net, 3, 1, 2, 2)
    r = Reader(net, g.trio, "made", 3, g.pairs())
    asked = r.ask()
    old = [h.report(asked=asked) for h in g.H]
    if how == "names":
        g.join("c99"), [h.remove(name="c99") for h in g.H]
    elif how == "keys":
        g.join("h00", Signer(net, "h00", g.trio, True))
    elif how == "run":
        move(g, {0: 0, 1: 0, 2: 0}, (0,))
    elif how in ("trio", "job"):
        other = lambda i: dict(job="imported from the adversary") if how == "job" else dict(trio=tuple(b"stranger" if k == 1 - i else vk for k, vk in enumerate(g.trio))) if i < 2 else {}
        [h.take_up(**x | other(h.num)) for h, x in zip(g.H, split(net, g.H, OTHER))]
    else:
        g.H[0].settings(T=2, forms=FORMS), g.H[0].settings(T=3, forms=FORMS)
    if how == "moved":
        move(g, {0: 0, 1: 0, 2: 0})
    asked = r.ask()
    new = [h.report(asked=asked) for h in g.H]
    if how == "link":
        new = [(b, net.sign(g.H[2].sk, "report", b)) for b in [(i,) + new[2][0][1:] for i in range(3)]]
    return r.take(reports=old if how == "old" else new)


def deal_out(g, names=None, roles=(0, 1, 2), change=lambda j, sent: None, erase=True, only=None, up=1, lie=lambda hashes, did: None):
    """Form K: the description, the dealing, the receipts and the erasure."""
    names = {j: prints(g.S[j].seeds) for j in names or g.S}
    g.n += up
    told = [h.describe(names=names, roles=roles, n=g.n) for h in g.H]
    if None in told:
        return None
    g.desc, hashes = told[0][0], [{i: told[i][1][J] for i in range(3) if i != J} for J in range(3)]
    lie(hashes, g.net.dealing(g.desc))
    g.hashes = hashes
    got = [h.share_out(hashes=x) for h, x in zip(g.H, hashes)]
    if None in got:
        return None
    g.sent = {j: [x[i] for x in got] for i, j in enumerate(sorted(names))}
    [change(j, g.sent[j]) for j in g.sent]
    g.receipts = {j: g.S[j].store(desc=g.desc, sent=g.sent[j]) for j in (g.sent if only is None else only)}
    return not erase or all([wipe(g, i) for i in range(3)])


def wipe(g, i): return g.H[i].erase(receipts=g.receipts)


def kept(net, T, good, evil, bad=2, **more):
    g = Group(net, T, good, evil, bad)
    deal_out(g, **more)
    return g


def at_zero(points): return sum(weight(x, list(points)) * v % Q for x, v in points.items()) % Q
def recover(g, names): return at_zero({g.S[j].shares["at"][j]: g.S[j].shares["s"] for j in names})


def replace(g, v, bad=None, shift=0, stage=None):
    """A new helper at number v. Repair gives it two lock keys and the stage, and all signers register with the new trio. Pieces of one load move as an ideal step. The second survivor may shift the key that it hands over, or name another stage."""
    a, b = (h for h in g.H if h.num != v)
    given = {a.num: ((b.lock[a.num] + shift) % Q, b.salt[a.num], a.lack), b.num: (a.lock[b.num], a.salt[b.num], b.lack)}
    g.gone, g.H[v], g.bad = g.H[v], Helper(g.net, v, g.T), bad
    g.trio = tuple(h.vk for h in g.H)
    s1 = a.s1 | b.s1 if a.s1 and b.s1 and a.source == b.source else {}
    for h, x in zip(g.H, split(g.net, g.H, move=True)):
        h.take_up(**x | dict(s1={J: y for J, y in s1.items() if J != h.num}))
    return g.H[v].repair(given=given, lack=H("lock", a.salt[v], a.lock[v]), stages=(a.stage, stage or b.stage)) and all([g.join(j, replaces=True) for j in g.S])


def loading(g, names, roles=(0, 1, 2)): return {k: v for k, v in g.plan(names, [], roles=roles, form="load").items() if k not in ("new", "plan")}


def load(g, names, d=lambda x: x, told=None, fix=lambda opened, d, req, true: None, roles=(0, 1, 2), ordered=True, to=(0, 1, 2), between=lambda: None):
    """T signers open the key under a mask and lock it. d changes what signers and helpers are told, and told what the helpers compare on."""
    req = loading(g, names, roles)
    rid, x = H("load", req), [g.S[j].unload(req=req) for j in names]
    g.n += ordered
    [h.order(rid=rid, n=g.n) for h in g.H if ordered]
    if any(y is None for y in x):
        return None
    true = g.d = sum(x) % Q
    locks, parts = [g.S[j].unload(req=req, d=d(true) % Q) for j in names], [g.H[i].parts(req=req, d=d(true) % Q) for i in roles]
    if None in parts:
        return None
    opened = {J: (sum(y[J] for y in locks) - sum(parts[P][J] for P in COVER[J])) % Q for J in range(3)}
    fix(opened, d(true) % Q, req, true)
    echo = g.echo = [h.compare(rid=rid, d=(told or d)(true) % Q, opened=opened) or {} for h in g.H]
    between()
    return [h.adopt(rid=rid, echoes={J: echo[3 - J - h.num].get(J) for J in h.pair}) if h.num in to else None for h in g.H]


def dealing(net, how):
    if how == "lists":
        g = Group(net, 3, 2, 2, 2)
        g.join("a00"), g.join("a01"), deal_out(g, PAIR + ["h00"], erase=False)
        points = {x: g.S[j].shares["s"] for x, j in ((1, "c00"), (2, "c01"))}
        deal_out(g, ["a00", "a01", "c00"], erase=False)
        return is_key(at_zero(points | {3: g.S["c00"].shares["s"]}))
    if how == "erased":
        return deal_out(Group(net, 3, 2, 2, 2), only=PAIR)
    g = Group(net, 3, 2, 2, 2 if how == "mac" else 0 if how == "hash" else 1)
    did = lambda: net.dealing(g.H[0].desc)

    def change(j, sent):
        if j == "h00" and how in ("mac", "hash"):
            P, key = sender(1), carrier(net, g.H[g.bad].list[j], g.bad, 1, did())
            (a, b), mac = sent[P][1]["share"]
            if how == "hash":
                sent[P][1]["share"] = ((a + 1) % Q, b), H("mac", key, ((a + 1) % Q, b))
            else:
                x, me = sorted(g.S).index(j) + 1, g.H[2]
                val = tuple((v + sum(F(me.pair[1], did(), use, "coefficient", i) * x ** i for i in (1, 2))) % Q for v, use in ((me.s1[1] + 1, "s"), (me.locks(did())[1], "K")))
                sent[P][1]["share"], sent[2][1]["share"] = (((a + 1) % Q, b), mac), H("hash", key, val)
    if how in ("mac", "hash"):
        deal_out(g, change=change, erase=False)
        return g.S["h00"].shares is not None and not is_key(recover(g, PAIR + ["h00"]))
    tk = g.H[0].tk
    if how == "token":      # helper 0 was read before a refresh
        refresh(g), [g.join(j) for j in list(g.S)]
    deal_out(g, erase=False)
    me = g.H[1]
    if how in ("coins", "token"):
        coins = me.pair[2] if how == "coins" else flow(32, "coins", tk, 2)
        part = g.sent["c00"][0][2]["part"] - F(carrier(net, g.S["c00"].seeds, 0, 2, did()), did(), "sg", "pad") - sum(F(coins, did(), "sg", "coefficient", i, 0) for i in (1, 2))
    else:
        part = at_zero({x: (g.sent[j][0][2]["part"] - F(carrier(net, me.list[j] | {1: bytes(32)}, 0, 2, did()), did(), "sg", "pad")) % Q for x, j in enumerate(sorted(g.S)[:3], 1)})
    return is_key(unlift(over(part, me.locks(did())[2][:256])) + me.s1[0])


def exposed(net, how):
    """Form K: an honest signer answers on streams that the adversary knows, and shows its share."""
    g = kept(net, 3, 1, 2)
    h, names = g.S["h00"], PAIR + ["h00"]
    seeds, roles = g.H[2].list["h00"], (0, 1, 1)
    if how == "offers":      # a try with the true trio, which the caller approves for a load
        hello = h.greet(trio=g.trio, replaces=True)
        offers, keys = zip(*[false_offer(g, i, hello) for i in range(3)])
        got = h.reply(offers=offers)
        if not got:
            return False
        seeds, roles = unboxed(net, keys[0], got[0][0]) | unboxed(net, keys[1], got[0][1]), (0, 1, 2)
    if how in ("other", "load", "store"):
        roles, Z = (0, 1, 2), Group(net, 1, 0, 0, key=OTHER)
        if how == "store":
            state, tag = h.save()
            seeds = {J: bytes([J]) * 32 for J in range(3)}
            h.load(state=state | dict(seeds=seeds, shares=state["shares"] | dict(prints=prints(seeds))), tag=tag)
        else:
            Z.join("h00", h)
            seeds = Z.H[0].list["h00"] | Z.H[1].list["h00"]
    plan, N = g.plan(names, [0], roles=roles), abc(roles)
    if how in ("load", "offers"):
        req = {k: v for k, v in plan.items() if k not in ("new", "plan")} | dict(form="load")
        x = h.unload(req=req)
        share = x if x is None else x + sum(F(seeds[J], H("load", req), "rho") for J in N)
    else:
        f = h.open(plan=g.plan(names, [0]) if how == "plan" else plan)
        if f is None or not all(J in seeds for J in N):
            return False
        req = plan | dict(fresh=(f,) * 3, ev=(b"", b""))
        rid = net.name(req)
        ok = h.accept(req=req, verdicts=tuple(verdict(net, seeds[N[i]], seeds[N[2]], rid, i + 1, []) for i in (0, 1)), shown=[])
        e = np.zeros((6, 256), np.int64)
        ok = ok and h.first(rid=rid, a=0, appr=g.approve(["h00"], b"m")["h00"]) is not None and h.second(rid=rid, a=0, e=e) is not None
        x = h.third(rid=rid, a=0, low=e + Q // 2) if ok else None
        c = sample_in_ball(challenge(rep(g.pk, formatted(b"", b"m")), e))
        share = x if x is None else quotient(x - sum(F(seeds[J], rid, "xi", 0) for J in N), 8 * c)
    return share is not None and is_key(share + sum(weight(x, [1, 2, 3]) * g.S[j].shares["s"] % Q for x, j in ((1, "c00"), (2, "c01"))))


def duties(net, how, end="try"):
    """Form K: h00 keeps old shares and has a try open. Helper 0 is read and replaced, the others load, deal and erase, and then helper 2 is corrupt.
    after: the reply comes then, on offers that name the old run. early: reply and load come before the duties of the callers, and the keys of helper 2 wait. late: the word on the old trio comes again."""
    g = kept(net, 3, 2, 2, None)
    h, names, old, trio = g.S["h00"], PAIR + ["h01"], {j: dict(g.S[j].shares) for j in PAIR}, g.trio
    g.anew("h00")
    hello = h.greet(trio=trio, replaces=True)
    offers, sk, at = [x.offer(name="h00", hello=hello) for x in g.H], g.H[0].sk, old["c00"]["at"]
    del g.S["h00"]
    assert replace(g, 0) and all(load(g, names)) and deal_out(g) and sign(g, names, b"m") and not net.refused
    g.S["h00"] = h

    def show(last, keys):      # the reply and the answer to a load, which the network keeps until it has the keys of offer 2
        first, own = false_offer(g, 0, hello, sk, last[0][0][0])
        got = h.reply(offers=[first] + last)
        if not got:
            return lambda: False
        req = loading(g, PAIR) | dict(S=tuple((j, old[j]["prints"]) for j in PAIR) + (("h00", got[1]),), stage=h.shares["did"])
        x = h.unload(req=req) + sum(weight(at[j], [at[i] for i in PAIR + ["h00"]]) * old[j]["s"] % Q for j in PAIR)
        return lambda: bool(keys()) and is_key(x + sum(F(k, H("load", req), "rho") for k in (unboxed(net, own, got[0][0]) | unboxed(net, keys(), got[0][2])).values()))
    if how == "early":
        key = show([x.offer(name="h00", hello=hello) for x in g.H[1:]], lambda: g.H[2].tries.get("h00", (0, None))[1])
    if h.keeps("tries on the old trio end"):      # duties of the callers, before old and new trio count apart
        h.greet(trio=g.trio, replaces=True) if end == "try" else restart(h)
    if h.keeps("the survivors drop what waits"):
        [x.remove(name="h00") for x in g.H[1:]]
    g.bad, g.H[2].corrupt = 2, True
    if how == "late":
        g.anew("h00")
        hello = h.greet(trio=g.trio if h.keeps("no word on the old trio") else trio, replaces=True)
        offers[1] = g.H[1].offer(name="h00", hello=hello)
    if how != "early":
        last, keys = false_offer(g, 2, hello, g.H[2].sk, offers[1][0][0])
        key = show([offers[1], last], lambda: keys)
    return key()


def basis(n, nodes, x): return functools.reduce(lambda w, m: w * (x - m) * pow(n - m, -1, Q) % Q, [m for m in nodes if m != n], 1)


def scaled(net, how):
    """Form K with seeds: the weights of the honest signers sum to beta, and the lock opens on values that are scaled by it."""
    g, points = Group(net, 3, 2, 2, 2), dict(c00=1, c01=2, h00=7)
    names = dict(points=PAIR + ["h00"], short=["c00", "h00"], repeat=["c00", "c00", "c01", "h00"])[how]
    deal_out(g)
    view = {j: ({x: g.S[c].shares for x, c in ((1, "c00"), (2, "c01"))}, g.S[j].shares["at"]) for j in names if j[0] == "h"}
    lam = {j: weight((points if how == "points" else at)[j], [(points if how == "points" else at)[i] for i in names]) for j, (_, at) in view.items()}
    beta = sum(lam[j] * basis(0, [0, *c], at[j]) for j, (c, at) in view.items()) % Q
    rest = lambda k, J=None: -sum(lam[j] * basis(x, [0, *c], at[j]) % Q * (y[k] if J is None else y[k][J]) % Q for j, (c, at) in view.items() for x, y in c.items()) % Q
    inv, evil = pow(beta, -1, Q), [g.S[j] for j in names if j[0] == "c"]

    def make():
        req = g.request(g.plan(names, [0, 1, 2, 3], form="seeds"))
        B = req and g.prepare(req)
        return B if B and g.deliver(B, **(dict(points=points) if how == "points" else {})) else None

    def run(t):
        b, N, good = dict(req=t.req), abc(t.req["roles"]), lambda: sum(t.last[j] for j in view)
        e = t.first(g.approve(names, b"m")) * inv % Q
        t.second(e)
        low = (good() + sum(p.sum(b, t.rid, "low", t.a) for p in evil) + t.row("low") + 16 * mul(t.c, KEY.mul(rest("s")) - beta * KEY.t % Q)) % Q * inv % Q
        if not t.passes(low) or t.third(low) is None:
            return False
        x = (good() + sum(p.sum(b, t.n[0], "xi", t.n[1]) for p in evil) + 8 * mul(t.c, rest("s"))) % Q * inv % Q
        if not top_test(x) or t.fourth(x) is None:
            return False
        seed = good()[0, 0] + t.shift(x)[0] + ntt(t.c) @ rest("sg", N[0]) - inner(rest("K", N[0]), np.concatenate([packed(x, low), seeded(e)]))
        told = digest(t.rid, t.a, formatted(b"", b"m"), e, low, x)
        seed += sum(F(p.seeds[N[0]], t.rid, "Rm", t.a) + p.four(b, t.rid, "ta", 0, t.a) - inner(F(p.seeds[N[0]], t.rid, "M"), told) for p in evil)
        return t.false(np.array([[seed % Q]] * 3))
    return until(g, make, names=names, judge=run)


def mean(net):
    """Form K: two honest signers are told false views whose weighted mean is true."""
    g = kept(net, 2, 2, 1)
    names = ["h00", "h01"]

    def run(t):
        low = t.upto(g.approve(names, b"m"), 2)
        if t.passes(low):
            return False
        d = np.sign(fake(low) - low) * 4000 * ((low < 4000) | (low > Q - 4000))
        x = t.third(low, each=lambda j: dict(low=low + d * dict(h00=4, h01=3)[j]))
        if x is None or not top_test(x):
            return False
        seeds = t.fourth(x)
        shift = inner(g.S["c00"].shares["K"][2][:256], packed(0 * x, d))
        return t.false((seeds + (6 * shift % Q)[None, None]) % Q)
    return until(g, lambda: g.batch(names, [0, 1, 2, 3]), names=names, judge=run)


def reloaded(net, how):
    """Form K, a new trio: a helper takes pieces of a false key."""
    g = kept(net, 3, 2, 2, 2)
    replace(g, 2)
    names, shift = PAIR + ["h00"], lambda x: x + 1
    if how == "short":
        fix = lambda opened, d, req, true: opened.update({J: sum(F(g.S[j].seeds[2 - J], H("load", req), "R", named(net, d)) for j in PAIR) % Q for J in range(3)})
        got = load(g, PAIR, fix=fix)
    elif how == "echo":
        fix = lambda opened, d, req, true: opened.update({J: (opened[J] + inner(mod_q((256, 11), "r", H("load", req), d), slotwise(g.gone.lock[2 - J][:256], lift(KEY.rho, d - true)))) % Q for J in (1, 2)})
        got = load(g, names, shift, fix=fix)
    else:
        got = load(g, names, shift) if how == "lock" else load(g, names, told=shift)
    return bool(got) and bool(got[2]) and (how != "short" or not is_key(g.H[0].s1[1] + g.H[0].s1[2] + g.H[1].s1[0]))
