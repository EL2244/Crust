"""The coordinator and the plays of resets_owners_inputs.py. Holder G is the good party. Its draws for links are secret, and it falls after its period."""
from collections import defaultdict

from _resets_owners import *


def form(kind, f=1, size=None, named=None, T=None):
    size = size or 2 * f + 1
    T = T or (f + 1 if kind == "serac1" else 2 * f + 1)
    return profile(kind, f=f, M=size, T=T, named=kind != "frazil" if named is None else named)


def start(n, stores, pro): return {j: Holder(n, stores[j], pro) for j in stores}


def born(n, pro, corrupt=(), secret=(G,)):
    """A set-up, a key under links, new processes and a run of links. secret names the holders whose draws for links are secret."""
    st = n.setup(pro["M"], pro["f"])
    for c in corrupt:
        n.fall(c)
    ps = start(n, st, pro)
    kid = keygen(n, ps, links(n, ps, secret)["lid"])
    n.born, n.name, n.room = st[0]["shares"][kid]["rid"], st[0]["name"], 1 if pro["named"] else 2 * (pro["M"] - pro["T"]) + 1
    n.keys = [n.value(n.name, "s", n.born, *lane_label(t)) for t in lanes(pro)] + [n.value(n.name, "s2", n.born, b) for b in blocks(pro)]
    for p in ps.values():
        n.stop(p)
    ps = start(n, st, pro)
    n.late = ps[G]
    return st, ps, kid, links(n, ps, secret)["lid"]


def make(n, ps, kid, lid, guards, prog, carried=()):
    """A batch. The coordinator keeps the sums of deposits and of Commit, and hands out commitments."""
    out = finish(n, ps, answer(n, ps, answer(n, ps, joined(n, ps, join(n, ps, request(n, ps, kid, lid, sorted(ps), guards, prog, list(carried)))))))
    g = out[min(out)]["g"]
    n.desk[g] = defaultdict(Lin, {k: sum(x["sent"][k] for x in out.values() if k in x["sent"]) for x in out.values() for k in x["sent"]})      # with no helper nothing is deposited
    for a in range(2 * (prog == "stock")):
        w = n.show(n.rng.bytes(32))
        for j in guards:
            ask(n, ps[j], "take", attempt=(g, "attempt", a), w=w)
    return g


def after(n, st, ps, stored, kid, graft=()):
    """G has fallen. The stored copies link anew with the adversary, who plays G and forms its points of old items from its seeds."""
    leave(n)
    a = Holder(n, st[G], ps[G].pro)
    for name in graft:
        a.mem["items"][name] = dict(next(p.mem["items"][name] for p in stored.values() if name in p.mem["items"]), mark=a.whole(kid))
    now = {**stored, G: a}
    return now, links(n, now)["lid"]


def value(n, x, *label): return n.value(n.name, *label, x["rid"], *([x["i"]] if "i" in x else []))
def masked(n, kit, c, u): n.masks.append((kit, mask(c, u, n.value(n.name, "gam", n.born), 0)))
def twice_masked(n, f=1): return lambda: n.covered(f) and any(a[0] == b[0] and a[1] != b[1] and n.can(a[1] - b[1]) for a in n.masks for b in n.masks)
def rejected(n, f=1): return lambda: n.covered(f) and any(n.can(z) for z in n.hidden)
def twice_opened(n, f=1): return lambda: n.covered(f) and n.sums_on_key() > 0
def twice_answered(n, f=1): return lambda: n.covered(f) and any(a[0] == b[0] and a[1] != b[1] and n.can(a[1]) and n.can(b[1]) for a in n.answers for b in n.answers)


# Serac
def stock(n, ps, kid, lid, S, pool=None, nonce=None, block=None):
    """A pool, a nonce and an attempt, but for those that are given."""
    first = ps[S[0]].pro["kind"] == "serac1"
    pool = pool or make(n, ps, kid, lid, S, "pool")
    nonce = nonce or (make(n, ps, kid, lid, S, "nonce", [(pool, "pool")] * first), "nonce")
    return pool, nonce, make(n, ps, kid, lid, S, "attempt", [nonce] + [block] * bool(block))


def sums(n, p, S, sent, i, d):
    """The sums of a step, with the seals taken off. What the coordinator lacks it makes up."""
    whole = set(sent) >= set(S)
    off = lambda j, k: n.one(seal_key(n, False, S, j, [sent[l]["tags"][j] for l in S if l != j], i, d), k) if whole and p.pro["kind"] == "serac2" else 0
    keys = [*range(len(openers(p.pro, S))), "D"][:len(openers(p.pro, S)) + i]
    return {k: sum(m["terms"][k] - off(j, k) for j, m in sent.items() if k in m["terms"]) if whole else Lin(int(n.rng.integers(PRIME))) for k in keys}


def answered(n, p, kid, S, at, c):
    """For the judges: the true response of this attempt on the challenge c, which is the nonce, the noise of the attempt and c times the key."""
    x = p.mem["items"][at]
    n.answers.append((x["nonce"], value(n, p.mem["items"][x["nonce"]], "y") + n.noise(kid, S, x["rid"]) + c * n.key))
    return n.answers[-1][1]


def serac(n, ps, kid, S, g, kit, message="m", mid=None, **more):
    """One attempt among the processes ps. It gives the true response and the sum that the coordinator forms."""
    ps, at = {j: p for j, p in ps.items() if j in S}, (g, "attempt")
    p = ps[min(ps)]
    for q in ps.values():
        q.approve(kid, message)
    nonce, k = p.mem["items"][at]["nonce"], p.mem["items"].get(kit)
    u = value(n, p.mem["items"][nonce], "u")
    tops = n.guard(sums(n, p, S, {j: ask(n, q, "begin", attempt=at, message=message, **more) for j, q in ps.items()}, 0, H("view", at, message)))
    c, d = number("c", message, tops), H("kit", H("reply", H("view", at, message), tops), kit)
    true = answered(n, p, kid, S, at, c)
    got = n.guard(sums(n, p, S, {j: ask(n, q, "stage", attempt=at, tops=tops, kit=kit) for j, q in ps.items()}, 1, d))
    masked(n, kit, c, u)
    if at in n.reject:
        n.hidden.append(true)
    D = got.pop("D")
    if mid:
        mid(got, D)
    sent, vw = {j: ask(n, q, "release", attempt=at, lows=got, D=D) for j, q in ps.items()}, H("reply", d, got, D)
    if p.pro["kind"] == "serac1":
        desk, public = n.desk[kit[0]], number("w", vw) * (1 - n.bit(at)) - D
        e = n.guard(sum(sent.values()) + c * n.desk[nonce[0]]["u",] + c * c * desk["gam",] + desk["r", kit[2]] + n.show(n.times(desk["lam",], public)))
        sent, vw = {j: ask(n, q, "answer", attempt=at, e=e) for j, q in ps.items()}, H("opened", vw, e)
        keys = {i: sum(m["keys"][i] for m in sent.values()) + desk["fa", kit[2], i] for i in S}
    else:
        keys = {i: sum(m["keys"][i] for m in sent.values()) for i in S[:p.pro["f"] + 1]}
    return true, sum(m["z"] for m in sent.values()) - sum(n.one(n.shut([x], [], "lock", vw, i)) for i, x in keys.items())


def cast(kind, f): return ([0, G, 2][:f + 1] if kind == "serac1" else list(range(2 * f + 1))), [2] * (f == 2)


@play
def recorded(n, kind, f=1, judge=won):
    """All sign once. Copies of all signers but G, from before the top, answer replies that the coordinator makes up. Then G falls."""
    yield judge(n, f)
    S, corrupt = cast(kind, f)
    st, ps, kid, lid = born(n, form(kind, f), corrupt)
    pool, nonce, g = stock(n, ps, kid, lid, S)
    again = copies(n, ps, [j for j in S if j != G])
    serac(n, ps, kid, S, g, (pool, "kit", 0))
    serac(n, again, kid, S, g, (pool, "kit", 0))


@play
def blind(n, kind="serac1", helper=True):
    """An attempt is rejected. A copy of each signer but G, from before the release, takes another D. In the first kind it is told after the fall the reply that opens the keys, if the view gives it."""
    yield rejected(n)
    S, _ = cast(kind if helper else "serac2", 1)
    st, ps, kid, lid = born(n, form(kind, T=len(S)))
    pool, nonce, g = stock(n, ps, kid, lid, S)
    at, a, again = (g, "attempt"), value(n, ps[0].mem["items"][pool, "kit", 0], "a"), {}
    n.reject.add(at)
    def mid(lows, D):
        again.update(copies(n, ps, [j for j in S if j != G]))
        false = D + 1 + int(n.rng.integers(PRIME - 1))
        for q in again.values():
            ask(n, q, "release", attempt=at, lows=lows, D=false)
    serac(n, ps, kid, S, g, (pool, "kit", 0), mid=mid)
    leave(n)
    for q in again.values() if kind == "serac1" else ():
        ask(n, q, "answer", attempt=at, e=-a)


@play
def left(n, f=1, kind="serac2", helper=None, judge=twice_answered):
    """Among 2f + 1 holders an attempt stops before its release, and its nonce is carried into a second attempt that all signers sign. Copies of all signers but G, from before the carry, release the first on its true view.
    Then G falls. In the first kind the copies are told the reply that opens the keys, if the view gives it. All holders sign, or the last one is a helper.
    It never falls ("stands"), or at f = 2 it is the second fallen holder: from the start ("corrupt"), or after G, on a secret draw and after its own period ("late")."""
    yield judge(n, f)
    S, corrupt = cast("serac2", f)
    if helper:
        S, corrupt = S[:-1], dict(stands=corrupt, corrupt=[2 * f], late=[])[helper]
    st, ps, kid, lid = born(n, form(kind, f, T=len(S)), corrupt, (G, 2 * f) if helper == "late" else (G,))
    pool, nonce, g = stock(n, ps, kid, lid, S)
    at, kit, p = (g, "attempt"), (pool, "kit", 0), ps[0]
    a = value(n, p.mem["items"][kit], "a")
    for j in S:
        ps[j].approve(kid, "m")
    tops = n.guard(sums(n, p, S, {j: ask(n, ps[j], "begin", attempt=at, message="m") for j in S}, 0, H("view", at, "m")))
    answered(n, p, kid, S, at, number("c", "m", tops))
    lows = n.guard(sums(n, p, S, {j: ask(n, ps[j], "stage", attempt=at, tops=tops, kit=kit) for j in S}, 1, H("kit", H("reply", H("view", at, "m"), tops), kit)))
    D, again = lows.pop("D"), copies(n, ps, [j for j in S if j != G])
    serac(n, ps, kid, S, stock(n, ps, kid, lid, S, pool, nonce)[2], (pool, "kit", 1))
    for q in again.values():
        ask(n, q, "release", attempt=at, lows=lows, D=D)
    if helper:
        n.show(n.times(n.desk[pool]["lam",], -D))      # the coordinator's own product on the deposit, as in serac
    leave(n)
    if helper == "late":
        period(ps[2 * f])
        n.fall(2 * f)
    for q in again.values() if kind == "serac1" else ():
        ask(n, q, "answer", attempt=at, e=-a)


@play
def moved(n, kind):
    """Stored copies link anew after the fall, and are asked for the steps of an old attempt under the new link."""
    yield won(n)
    S, _ = cast(kind, 1)
    st, ps, kid, lid = born(n, form(kind))
    pool, nonce, g = stock(n, ps, kid, lid, S)
    stored = copies(n, ps, [0, 2])
    serac(n, ps, kid, S, g, (pool, "kit", 0))
    now, new = after(n, st, ps, stored, kid)
    serac(n, stored, kid, S, g, (pool, "kit", 1), lid=new)


@play
def carried(n, kind, what, judge=None):
    """All sign once. After the fall stored copies take the spent kit, nonce or block into work under a new link."""
    yield (judge or dict(kit=twice_masked, nonce=twice_answered, block=won)[what])(n)
    S, _ = cast(kind, 1)
    st, ps, kid, lid = born(n, form(kind))
    pool, nonce, g = stock(n, ps, kid, lid, S)
    stored, first = copies(n, ps, [0, 2]), kind == "serac1"
    serac(n, ps, kid, S, g, (pool, "kit", 0))
    now, new = after(n, st, ps, stored, kid, [(pool, "kit", 0), (pool, "kit", 1), nonce, (g, "block")] + [(pool, "pool")] * first)
    old = dict(kit=dict(pool=pool) if first else {}, nonce=dict(nonce=nonce), block=dict(block=(g, "block")))[what]
    fresh, _, g = stock(n, now, kid, new, S, **old)
    serac(n, now, kid, S, g, (pool, "kit", 0) if what == "kit" else (pool, "kit", 1) if what == "nonce" and first else (fresh, "kit", 0))


# Frazil
def frazil(n, ps, kid, S, coin, places, mu="m", told=None, counts=(1, 0), show=True, **more):
    """One list among the processes ps. told holds replies in place of the sums. It gives the first position that passes, with its challenge, response and keys, and shows these keys or holds them back."""
    ps = {j: p for j, p in ps.items() if j in S}
    p, seen = ps[min(ps)], []
    for q in ps.values():
        q.approve(kid, mu)
    reply = [sum(ask(n, q, "open_list", kid=kid, signers=S, mu=mu, coin=coin, places=places, **more) for q in ps.values())]
    ch, done = {}, 0
    for turn, count in enumerate(counts):
        reply = n.guard(told[turn] if told else reply)
        seen.append(reply)
        sent = {j: ask(n, q, "go_on", coin=coin, count=count, reply=reply) for j, q in ps.items()}
        L = p.mem["lists"][coin]
        total = lambda field, x: sum(m[field][x] for m in sent.values())
        for i in sent[p.name]["masks"]:
            masked(n, places[i][1], L["cs"][i], value(n, L["held"][i][0], "u"))
            if places[i][0] in n.reject:
                n.hidden += [n.value(n.name, "mu", L["held"][i][0]["rid"], L["held"][i][0]["i"], t) + L["cs"][i] * n.keys[t] for t in lanes(p.pro)]
        ch.update({l: n.shut([total("keys", l)], [], "chain", L["d"], l) for l in sent[p.name]["keys"]})
        ch.update({g: n.shut([total("keepers", g)], [ch[g]], "keeper") for g in sent[p.name]["keepers"]})
        for i in sent[p.name]["bodies"]:
            body = {j: {x: y - n.one(n.F(ch[j], "body", L["d"], i), x) for x, y in m["bodies"][i].items()} for j, m in sent.items()}
            keys = {l: sum(b[l] for b in body.values()) for l in S}
            if set(ps) == set(S) and n.bit(places[i][0]):
                point = {j: body[j]["Z"] - n.one(n.shut([keys[j]], [], "lock", L["d"], i, j, places[i][1])) for j in S}
                z = [sum(unit([l + 1 for l in S], j + 1, -t - 1) * point[j] for j in S) + n.desk[places[i][0][0]]["e", places[i][0][2], t] for t in lanes(p.pro)]
                out = dict(at=i, c=L["cs"][i], z=z, seen=seen, keys=keys)
                for j, q in ps.items() if show else ():
                    ask(n, q, "show", coin=coin, position=i, key=keys[j])
                return out
            ch = {l: n.shut([keys[l]], [ch[l]], "reject") for l in S}
        reply = [total("masks", i) for i in sent[p.name]["masks"]]
    return dict(at=None, seen=seen)


def item(g, kind, i): return g, kind, i
def place(g, i, kit=None): return (g, "attempt", i), (kit or g, "kit", i)


@play
def lists(n, judge, size=3, f=1, named=False, stays=False):
    """The first list signs, or it is rejected and stays open. Copies take another list with the same coin, and with this attempt and kit in front. They are told the true coin and the old D. Then G falls."""
    yield judge(n, f)
    first = list(range(2 * f + 1))
    second = first if named or size == len(first) else first[:f + 1] + list(range(2 * f + 1, size))
    st, ps, kid, lid = born(n, form("frazil", f, size, named), [4] * (f == 2))
    g = make(n, ps, kid, lid, first if named else sorted(ps), "stock")
    again = {**{j: ps[j] for j in second if j not in first}, **copies(n, ps, [j for j in second if j in first and j != G])}
    if stays:
        n.reject.add(item(g, "attempt", 0))
    seen = frazil(n, ps, kid, first, item(g, "coin", 0), [place(g, 0)])["seen"]
    frazil(n, again, kid, second, item(g, "coin", 0), [place(g, 0), place(g, 1)], told=seen)


@play
def mixed(n, what, judge):
    """The first list signs. After the fall stored copies link anew, and list the spent attempt or kit beside new items, or run the old items under the new link."""
    yield judge(n)
    st, ps, kid, lid = born(n, form("frazil"))
    g = make(n, ps, kid, lid, ALL, "stock")
    stored = copies(n, ps, [0, 2])
    frazil(n, ps, kid, ALL, item(g, "coin", 0), [place(g, 0)])
    now, new = after(n, st, ps, stored, kid, [item(g, x, i) for x in ("attempt", "kit", "coin") for i in (0, 1)])
    if what == "named":
        frazil(n, now, kid, ALL, item(g, "coin", 1), [place(g, 0)], lid=new)
    else:
        h = make(n, now, kid, new, ALL, "stock")
        if judge is rejected:
            n.reject.add(item(h, "attempt", 0))
        frazil(n, now, kid, ALL, item(h, "coin", 0), [place(g, 0, h) if what == "attempt" else place(h, 0, g)])


@play
def freed(n):
    """The first list signs. After the fall the spent kit stands beside a rejected attempt, and the next position signs. The accept keys of the first list free this second attempt, which answers again in a third list."""
    yield won(n)
    st, ps, kid, lid = born(n, form("frazil"))
    g = make(n, ps, kid, lid, ALL, "stock")
    stored = copies(n, ps, [0, 2])
    keys = frazil(n, ps, kid, ALL, item(g, "coin", 0), [place(g, 0)])["keys"]
    now, new = after(n, st, ps, stored, kid, [item(g, "kit", 0)])
    h = make(n, now, kid, new, ALL, "stock")
    n.reject.add(item(h, "attempt", 0))
    frazil(n, now, kid, ALL, item(h, "coin", 0), [place(h, 0, g), place(h, 1)], counts=(1, 1, 0), show=False)
    for j, q in now.items():
        ask(n, q, "show", coin=item(h, "coin", 0), position=0, key=keys[j])
    frazil(n, now, kid, ALL, item(h, "coin", 1), [(item(h, "attempt", 1), item(h, "kit", 0))], mu="other")
