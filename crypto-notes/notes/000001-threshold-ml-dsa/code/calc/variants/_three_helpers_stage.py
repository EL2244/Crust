"""Plays for three_helpers_toy.py on the stages of form K: dealings, erasures and loads."""
from _three_helpers_keys import *

THREE = PAIR + ["h00"]
V = (lift(KEY.rho, KEY.s1) - packed(0 * KEY.s1, 16 * KEY.t)) % Q
whole = lambda psi, low, e: np.concatenate([packed(psi, low), spread(e)])


def on_key(dK, c, y):
    """Is y a list of 11 linear equations on the key, with the known coefficients dK and c?"""
    return bool(dK[:256].any()) and same(y % Q, inner(dK[:256] % Q, ntt(c)[:, None] * V % Q))


def eliminate(M, b):
    M, n = np.concatenate([M, b[:, None]], 1) % Q, M.shape[1]
    for c in range(n):
        p = c + np.nonzero(M[c:, c])[0][0]
        M[[c, p]] = M[[p, c]]
        M[c, c:] = M[c, c:] * pow(int(M[c, c]), -1, Q) % Q
        M[c + 1:, c:] = (M[c + 1:, c:] - M[c + 1:, c, None] * M[c, c:]) % Q
    x = np.zeros(n, np.int64)
    for c in range(n - 1, -1, -1):
        x[c] = (M[c, n] - (M[c, c + 1:n] * x[c + 1:] % Q).sum()) % Q
    return x


def opened(g, B, names):
    """Steps 1 to 3 on each attempt, under one approval. Gives the attempt and what truly opened."""
    ap = g.approve(names, b"m")
    for a in range(len(B["req"]["plan"])):
        t = Attempt(g, B, a, b"m")
        low = t.upto(ap, 2)
        x = t.third(fake(low)) if t.passes(fake(low)) else None
        if x is not None:
            yield t, x, whole(x, low, t.e)


def staged(net, batches=1, count=4):
    """The dealer answers one request before and after its erasure. E2 is corrupt and knows both keys of lock B. No signer is corrupt."""
    g, names = Group(net, 2, 2, 0, 2), ["h00", "h01"]
    deal_out(g, erase=False)
    wipe(g, 1), wipe(g, 2)
    reqs = [g.request(g.plan(names, list(range(count)), stage=g.H[1].stage)) for _ in range(batches)]
    early = [g.H[0].deal(req=r, olds={}) for r in reqs]
    if None in early:
        return False
    wipe(g, 0)
    me, rows, sums = g.H[2], [], []
    unit = np.zeros((5, 256, 11), np.int64)
    for i in range(5):
        unit[i, :, i], unit[i, :, 5:] = 8, 16 * np.array(matrix(KEY.rho))[:, i].T % Q
    for r, (_, e0) in zip(reqs, early):
        B = g.prepare(r)
        g.deliver(B)
        seeds = [me.list[j] for j in names]
        one, p = me.sums(r, seeds, 2)[0], me.pieces(r, B["rid"], seeds, 2, B["g"])[2]
        dK = (one(1, B["rid"], "K") - me.lock[1]) % Q
        P, P0 = np.stack([slotwise(dK[:256], u) for u in unit]), slotwise(dK[:256], packed(0 * KEY.s1, -16 * KEY.t))
        for t, _, X in opened(g, B, names):
            xC = whole(p["xi"][t.a], p["W"][t.a] % Q, (B["rows"][2]["att"][t.a]["e"] + one(2, t.rid, "e", t.a)) % 64)
            y = inner(dK, (X - xC) % Q) - e0["att"][t.a]["ta"][1] + B["rows"][0]["att"][t.a]["ta"][1]
            if batches == 1:
                return on_key(dK, t.c, y)
            rows.append((ntt(t.c)[None, :, None] * P % Q).reshape(1280, 11).T), sums.append((y - ntt(t.c) @ P0) % Q)
    return is_key(intt(eliminate(np.concatenate(rows), np.concatenate(sums)).reshape(5, 256)))


def load_twice(net):
    """An honest signer answers one request of a load before and after a new dealing. No helper is read."""
    g, names = kept(net, 3, 2, 2, None), ["c00", "h00", "h01"]
    req = loading(g, names)

    def look():
        at = g.S["c00"].shares["at"]
        c, lam = {at[j]: g.S[j].shares["s"] for j in PAIR}, weight(at["h00"], [at[j] for j in names])
        x, part = g.S["h00"].unload(req=req), lambda p: lam * basis(p, [0, *c], at["h00"]) % Q
        return None if x is None else (x - sum(part(p) * y % Q for p, y in c.items())) % Q, part(0)
    x, b = look()
    g.join("a00"), load(g, THREE), deal_out(g)
    y, d = look()
    return y is not None and is_key((x - y) % Q * pow(int(b - d) % Q, -1, Q) % Q)


def inside(net):
    """E1 erases inside an exchange, on a dealing to another list. D is corrupt and knows both keys of lock A."""
    g = kept(net, 3, 1, 2, 0)
    old, K = {c: g.S[c].shares for c in PAIR}, g.H[0].lock[2]
    g.join("a00"), load(g, THREE), deal_out(g, ["a00"] + PAIR, erase=False)
    [setattr(g.S[c], "shares", old[c]) for c in PAIR]
    req = g.request(g.plan(THREE, list(range(8))))
    B = g.prepare(req, between=lambda: wipe(g, 1))
    if not (B["rows"][1] and g.deliver(B)):
        return False
    seeds, new = [g.H[0].list[j] for j in THREE], g.H[0].locks(net.dealing(g.desc))[2]
    p = g.H[0].pieces(req, B["rid"], seeds, 0, None)
    for t, x, X in opened(g, B, THREE):
        AB = sum(whole(p[i]["xi"][t.a], p[i]["W"][t.a] % Q, 16 - p[i]["eta"][t.a]) for i in (0, 1)) % Q
        y = t.fourth(fake(x))[0, 0] - sum(F(k[2], t.rid, "Rm", t.a) for k in seeds) - inner(K, AB) + inner(K, whole(fake(x), t.low, t.e)) - inner(new, (X - AB) % Q)
        return on_key(K - new, t.c, y)


def restored(net):
    """An honest signer stores a new dealing between steps 3 and 4. D is corrupt and knows both keys of lock A."""
    g = kept(net, 3, 1, 2, 0)
    load(g, THREE)
    for t, x, X in opened(g, g.batch(THREE, list(range(8))), THREE):
        g.join("a00"), deal_out(g, erase=False)
        c, at, lam = {g.S[j].shares["at"][j]: g.S[j].shares for j in PAIR}, g.S["c00"].shares["at"]["h00"], weight(3, [1, 2, 3])
        K, new, part = g.H[0].lock[2], g.H[0].locks(net.dealing(g.desc))[2], lambda n: lam * basis(n, [0, *c], at) % Q
        for j in PAIR:
            g.S[j].shares = g.S[j].shares | dict(K=[0 * K] * 3, sg=[0 * V] * 3)
        got = t.fourth(fake(x))
        if got is None:
            return False
        mine, known = (part(0) * new + sum(part(n) * s["K"][2] % Q for n, s in c.items())) % Q, sum(part(n) * s["sg"][2] % Q for n, s in c.items()) % Q
        y = got[0, 0] - sum(F(g.H[0].list[j][2], t.rid, "Rm", t.a) for j in THREE) + inner(mine, whole(fake(x), t.low, t.e)) - ntt(t.c) @ known - inner(K, X)
        return on_key(part(0) * new - K, t.c, y)


def two_loads(net):
    """The helpers deal under one number after each of two loads. One corrupt signer and E2 read the hidden lock key."""
    g, got = kept(net, 3, 2, 2), []
    for names, up in ((THREE, 1), (PAIR + ["h01"], -1)):
        if not (load(g, names) and deal_out(g, erase=False, only=[], up=up)):
            return False
        got.append((g.sent["c00"][0][2]["part"], g.H[2].s1[0]))
    (a, u), (b, v) = got
    return same(over((b - a) % Q, lift(KEY.rho, (u - v) % Q)), g.H[0].locks(net.dealing(g.desc))[2][:256])


def false_lock(net, early):
    """E2 hands a new dealer a shifted key of lock B, perhaps after a false hash at the dealing. A load then shows equations on the key. No signer is corrupt."""
    g, names, shift, seen = Group(net, 2, 2, 0, 2), ["h00", "h01"], net.rng.integers(0, Q, (396, 11)), {}
    me = g.H[2]

    def lie(hashes, did):
        h = H("lock", me.salts(did)[1], (me.locks(did)[1] + shift * early) % Q)
        hashes[1][2] = h, net.sign(me.sk, "lock", g.trio[1], did, h)
    if not (deal_out(g, lie=lie) and replace(g, 0, 2, shift)):
        return False
    load(g, names, fix=lambda opened, d, req, true: seen.update(x=opened[1], d=d, rid=H("load", req)))
    mine = lambda J, use, *n: sum(F(me.list[j][J], seen["rid"], use, *n) for j in names) % Q
    r, on = mod_q((256, 11), "r", seen["rid"], seen["d"]), lambda a: slotwise(shift[:256], lift(KEY.rho, a % Q))
    return same((mine(1, "R", named(net, seen["d"])) - seen["x"] - inner(r, on(mine(1, "rho")))) % Q, inner(r, on(KEY.s1 - seen["d"] - mine(0, "rho") - mine(1, "rho"))))


def stray(net):
    """A load that no caller ordered ends at one helper, and the honest dealing stops."""
    g = kept(net, 3, 4, 0, None)
    load(g, ["h00", "h01", "h02"])
    load(g, ["h01", "h02", "h03"], ordered=False, to=(0,))
    return not deal_out(g)


def mixed(net, how):
    """Helpers and signers do not match in a load. Their lock keys differ if receipts come after a refresh or a new helper takes the stage from E2. If the stage stays on another key, one lock key serves two matrices. E2 is corrupt, and no signer is."""
    g, names = Group(net, 2, 2, 0, 2), ["h00", "h01"]
    if how == "new":
        deal_out(g), load(g, names)
    deal_out(g, erase=how == "key")
    me, did = g.H[2], net.dealing(g.desc)
    K = me.locks(did)[1][:256]
    if how == "key":
        [h.take_up(**x) for h, x in zip(g.H, split(net, g.H, OTHER))]
        g.key = OTHER
    elif how == "late":
        move(g, {0: 0, 1: 0, 2: 0})
    if not (replace(g, 0, 2, stage=did) if how == "new" else all([g.join(j, replaces=True) for j in names])) or how == "late" and not all([wipe(g, i) for i in range(3)]):
        return False
    req = loading(g, names) | dict(stage=did)
    rid, rho, new = H("load", req), g.key.rho, me.lock[1][:256]
    [g.H[i].order(rid=rid, n=99) for i in (0, 2)]
    d, part = sum(g.S[j].unload(req=req) for j in names) % Q, lambda h: h.parts(req=req, d=d)
    if part(g.H[0]) is None:
        return False
    r, on = mod_q((256, 11), "r", rid, d), lambda k, x: inner(r, slotwise(k % Q, x % Q))
    y = sum(g.S[j].unload(req=req, d=d)[1] - F(me.list[j][1], rid, "R", named(net, d)) for j in names) - part(g.H[0])[1] - part(me)[1]
    if how == "key":
        return same((y - on(K, packed(0 * d, 16 * (OTHER.t - KEY.t)))) % Q, on(K, lift(KEY.rho, KEY.s1) - lift(rho, KEY.s1)))
    return same((y + on(K - new, lift(rho, d))) % Q, on(K - new, lift(rho, KEY.s1))) and bool((K - new).any())


def stuck(g, names):
    """No honest step goes on: receipts from all who give them, a batch, a load or a dealing."""
    for got in [h.again() for h in g.H] + [{j: p.again() for j, p in g.S.items()}]:
        [h.erase(receipts=got) for h in g.H if got]
    return not (g.batch(names, [0]) or all(load(g, names) or [0]) or deal_out(g))


def split_stage(net, how):
    """One honest helper erases and another cannot, or two deal on pieces of two loads."""
    g, names = kept(net, 2, 3, 1, None), ["h00", "h01"]
    old = g.S["c00"].shares
    load(g, names)
    if how in ("loads", "old"):
        load(g, ["h00", "h02"], to=(0,) if how == "loads" else ())
        if how == "old":
            echo, rid = g.echo, g.H[0].ordered
            load(g, ["h01", "h02"], to=(1, 2))
            for e, r in ((echo, rid), (g.echo, g.H[0].ordered)):      # helper 0 gets the old echoes first, and then those of the last load
                g.H[0].adopt(rid=r, echoes={J: e[3 - J][J] for J in (1, 2)})
            return not deal_out(g)
        deal_out(g)
        return not (all(load(g, names) or [0]) or deal_out(g))
    if how == "replay":      # a description ends a load at all three, and two helpers deal; the callers order the same load again, and helper 0 gets the old messages
        was = {}
        load(g, ["h00", "h02"], to=(), fix=lambda opened, d, req, true: was.update(opened=dict(opened), d=d, req=req))
        echo, rid = g.echo, g.H[0].ordered
        [h.hold(on=True) for h in g.H]
        told = [h.describe(names={j: prints(g.S[j].seeds) for j in names}, roles=(0, 1, 2), n=g.n + 1) for h in g.H]
        [h.share_out(hashes={i: told[i][1][h.num] for i in h.pair}) for h in g.H[1:]]
        g.n += 2
        [h.hold(on=True) for h in g.H], [h.order(rid=rid, n=g.n) for h in g.H]
        g.H[0].parts(req=was["req"], d=was["d"]), g.H[0].compare(rid=rid, d=was["d"], opened=was["opened"])
        g.H[0].adopt(rid=rid, echoes={J: echo[3 - J][J] for J in (1, 2)})
        [restart(h) for h in g.H]
        return not (all(load(g, names) or [0]) or deal_out(g))
    if how in ("echoes", "values", "crossed"):
        g.n += 1
        word = dict(names={j: prints(g.S[j].seeds) for j in names}, roles=(0, 1, 2), n=g.n)
        told = [h.describe(**word) for h in g.H[:dict(echoes=0, values=3, crossed=1)[how]]]
        load(g, ["h00", "h02"], to=())
        told += [h.describe(**word) for h in g.H[1:] if how == "crossed"]
        if None in told:
            return not (all(load(g, names) or [0]) or deal_out(g))
        echo, rid = g.echo, g.H[0].ordered
        if how == "echoes":
            deal_out(g, erase=False)
        else:
            [h.share_out(hashes={i: told[i][1][h.num] for i in h.pair}) for h in g.H[1:]]
        g.H[0].adopt(rid=rid, echoes={J: echo[3 - J][J] for J in (1, 2)})
        [restart(h) for h in g.H]
        return stuck(g, names) if how == "echoes" else not (all(load(g, names) or [0]) or deal_out(g))
    deal_out(g, ["c00"] + names, erase=False)
    if how == "order":
        g.S["c00"].shares = old
        load(g, ["c00", "h02"], to=(1,))
    if how in ("hold", "again"):
        [h.hold(on=True) for h in g.H]
    if how == "again":
        g.H[0].describe(names=dict(g.desc["S"]), roles=(0, 1, 2), n=g.n), g.H[0].share_out(hashes=g.hashes[0])
    wipe(g, 0)
    if how in ("hold", "again"):
        deal_out(g, names)
    [restart(p) for p in g.H + list(g.S.values())]
    return stuck(g, names)


def moved_seeds(net):
    """A corrupt name registers again between compare and take, and the next dealing shares a false key."""
    g = kept(net, 2, 2, 1, None)
    return all(load(g, TWO, between=lambda: g.again("c00"))) and deal_out(g) and not is_key(recover(g, ["h00", "h01"]))


def described(net):
    """A description, then an ordered load, and values are asked on the old description. The order ends it at the honest helpers before they take the pieces."""
    g = kept(net, 2, 2, 1)
    load(g, TWO)
    g.n += 1
    told = [h.describe(names={j: prints(p.seeds) for j, p in g.S.items()}, roles=(0, 1, 2), n=g.n) for h in g.H]
    load(g, ["h00", "h01"])
    got = [h.share_out(hashes={i: told[i][1][h.num] for i in h.pair}) for h in g.H]
    ok = None not in got and [p.store(desc=told[0][0], sent=[x[i] for x in got]) for i, (_, p) in enumerate(sorted(g.S.items()))]
    return bool(ok) and not is_key(recover(g, ["h00", "h01"]))


def overwritten(net, how):
    """An honest signer stores an older dealing again, or a dealing of strangers. Fewer than T honest signers then hold one dealing."""
    g = Group(net, 3, 3, 2, 2)
    deal_out(g, erase=False)
    old = dict(desc=g.desc, sent=g.sent["h00"])
    deal_out(g)
    if how == "older":
        g.S["h00"].store(**old)
    else:
        Z = Group(net, 1, 0, 0, key=OTHER)
        Z.join("h00", g.S["h00"]), deal_out(Z, erase=False, up=9)
    return g.S["h00"].shares["did"] != g.S["h01"].shares["did"]
