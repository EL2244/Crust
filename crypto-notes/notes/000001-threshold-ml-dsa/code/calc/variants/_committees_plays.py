"""Plays on keys and pools for committees_inputs.py. The cheater stands at place c, and a, b are the places after it. Group a is hidden."""
from collections import defaultdict

from _committees_check import EXP, LOG, at, blocks, lag, sizes, spread, total
from _committees_lead import *

GATE = {b: (m, n) for m, layer in enumerate(CIRCUIT.layers) for n, (b, _) in enumerate(layer)}      # layer and place in it
flip = lambda x, n, size=2: xor(x, bytes(n * size) + b"\xff" * size + bytes(len(x) - n * size - size))
swap_in = lambda xs, p, y: [y if l == p else x for l, x in enumerate(xs)]
good = lambda P: [P.who[p] for p in (P.a, P.b)]
SEEN = defaultdict(int)


def again(first, second):
    """Release up to four attempts, then call one of them in a second session. second() gives this session, or None."""
    w, S = first.w, first.pool.S
    w.allow(S, first.msg), w.allow(S, b"other")
    calls = [(j, *first.listed(j)) for j in first.good()[:4]] if first.scored() else []
    seen = {x[0]: first.rest(n) for n, x in enumerate(calls)} if calls and first.respond(calls) else {}
    s = seen and second()
    both = [j for j in s.good() if j in seen] if s else []
    return bool(both) and s.respond([(both[0], *s.listed(both[0]))]) and w.solved([seen[both[0]], s.rest(0)], S)


def ready(net, C, J=16, **k):
    P = Pool(World(net, C), J=J, **k)
    assert P.make()
    return P


def other(P, K=16):
    s = Session(P, 0, K, b"other")
    return s if s.scored() else None


def one_piece(net, C):
    w = World(net, C, T=1)
    return w.loaded and forges(w.pub, w.p[C].keys[w.gid]["piece"][()][:1280])


def long_share(net, C):
    """A key that fails the check loads. Is one of 2,000 admitted challenges over the bound on one of its shares?"""
    w = World(net, C, good=False)
    cs = [c for c in (ml.sample_in_ball(PS, flow(48, n)) for n in range(5000)) if st.admissible(PS, c)][:2000]
    xs = [x for p in w.p.values() if w.loaded for S in combinations(range(1, 6), 3) if p.i in S for m in S if m != p.i for x in [p.share(p.keys[w.gid], S, m)] if not passes(x.tobytes(), 855)]
    return any(np.sum((ml.times(c, xs[0]) / 3 / SIG)**2) > 0.0855**2 for c in cs if xs)


def restarted(net, C):
    P = ready(net, C)
    stores = [p.save() for p in P.who]
    return again(Session(P, 0, 16), lambda: all([p.restart(store=x) for p, x in zip(P.who, stores) if not p.corrupt]) and other(P))


def foreign_gid(net, C, how):
    w = World(net, C)
    P = Pool(w, gid=b"another key" if how == "toss" else None)
    w.allow(P.S, b"m", gid=b"another key")
    hooks = dict(reveal=lambda p, m: m | dict(gid=b"another key")) if how == "reveal" else {}
    return P.make() and w.forged(Session(P, 0, 16, hooks=hooks).sign(), b"m")


def odd_set(net, last):
    """The cheater, party 1, also acts at the last place, under the number 6 or under its own."""
    w = World(net, 1)
    P = Pool(w, (1, 2, last), who=[w.p[1], w.p[2], w.extra(last)])
    w.allow(P.S, b"m")
    return P.make() and Session(P, 0, 4).scored() and w.naked()


def stranger(net, C):
    w = World(net, C)
    return Pool(w, who=[w.p[1], w.p[2], w.p[4]]).make()


def false_bit(net, C, gate, J=16, word=0xffff, then=None):
    """The cheater adds a word to one of its gates and proves as if nothing had happened."""
    P = Pool(World(net, C), J=J)
    P.who[P.c].flip = {gate: word}
    P.hooks = then(P) if then else {}
    P.make()
    return P.w.unsound(P.pid)


def lists(net, C, first, second, twice=False):
    """The coordinator puts digests of its own at all places of a list."""
    w = World(net, C)
    fake = [[flow(48, n, l) for l in range(3)] for n in range(2)]
    ct = [[ct_of(w.gid, (1, 2, 3), 16, l + 1, n, fake[n][l]) for l in range(3)] for n in range(2)]
    early = []

    def opens(p, m):
        m = m | (dict(ct=ct[0]) if first else {}) | (dict(ct2=ct[1]) if second else {})
        early.append(H("pool", w.gid, (1, 2, 3), 16, m["ct"], m["ct2"], fake[0]))
        return m
    hooks = dict(open=opens, derive=lambda p, m: m | (dict(r=fake[0]) if first else {}), keep=lambda p, m: m | (dict(r2=fake[1]) if second else {}))
    P, R = Pool(w, hooks=hooks), Pool(w, hooks=hooks)
    if twice:
        return P.make() and again(Session(P, 0, 16), lambda: R.make() and other(R))
    return P.make() and all(x.pools[P.pid]["toss"] == H("coins", P.pid, fake[1]) if second else P.pid == early[0] for x in good(P))


def late(net, C, toss, how):
    """The cheater picks a string after it has seen the others, so that pid (toss 0) or toss (toss 1) begins with a zero byte."""
    P, key = Pool(World(net, C)), ("r", "r2")[toss]
    tries = lambda xs: (xs + [flow(48, n)] if how == "long" else swap_in(xs, P.c, flow(48, n)) for n in range(9999))
    ct = lambda r: swap_in(P.state(P.c)["cts"], P.c, ct_of(P.gid, P.S, P.J, C, 0, r[P.c])) if how == "again" else P.state(P.c)["cts"]
    name = lambda r: H("coins", P.pid, r) if toss else H("pool", P.gid, P.S, P.J, ct(r), P.state(P.c)["ct2s"], r)
    pick = cache(lambda: next(r for r in tries([P.out["show"][l]["r2"] if toss else P.out["open"][l] for l in range(3)]) if name(r)[0] == 0))
    if how == "short":
        P.hooks["open"] = lambda p, m: m | dict(ct=m["ct"][:2 + toss], ct2=m["ct2"][:3 - toss])
    if how == "again":
        P.toss(), P.open()
        lists = ct(pick())
        P.toss, P.hooks["open"] = lambda: True, lambda p, m: m | dict(ct=lists)
    P.hooks["keep" if toss else "derive"] = lambda p, m: m | {key: pick()}
    return P.make() and all(x.pools[P.pid]["toss" if toss else "pid"][0] == 0 for x in good(P))


def one_toss(net, C):
    P = ready(net, C)
    return all(x.pools[P.pid]["toss"] == P.pid for x in good(P))


def mine(P, t, w): return piece(t["val"], w, P.c) ^ piece(t["val"], w, P.b)
def rest(P, m): return all(P.layer(n) for n in range(m, LAST + 1)) and P.swap() and P.show() and P.keep()
def value(P, w): return P.w.truth(P.who[P.a].pools[P.pid])[3](w)


def bare(net, C):
    """The cheater reads the second prefix product of the chain off the link between the honest two."""
    P, w = Pool(World(net, C)), CIRCUIT.chain[2]
    t = P.start() and P.state(P.c)
    return rest(P, 1) and words(P.out[0][P.a], 16)[GATE[base(w)][1]] ^ mine(P, t, w) == value(P, w)


def layer_twice(net, C):
    """Place a answers layer 1 on a second string, and the sum of its replies is its hidden piece of a fair bit of the chain. A third request mends its state."""
    P, b = Pool(World(net, C)), base(CIRCUIT.chain[3])
    t, y = P.start() and P.layer(1) and P.state(P.c), dict(CIRCUIT.gates)[b][0][1]
    x, _ = (P.who[P.a].layer(run=P.run(P.a), m=1, bits=z) for z in (flip(P.out[0][P.c], GATE[base(CIRCUIT.chain[2])][1]), P.out[0][P.c]))
    return bool(x) and rest(P, 2) and words(xor(x, P.out[1][P.a]), 16)[GATE[b][1]] ^ mine(P, t, y) == value(P, y)


def one_round(net, C):
    """Place a is told one round twice, and two of its messages lie under one pad."""
    P = Pool(World(net, C))
    x, t = P.who[P.c], P.start() and P.layer(1) and P.state(P.c)
    P.out[1][P.c] = x.hide(t, P.c, 3, P.c, x.hide(t, P.c, 4, P.c, P.out[1][P.c]))
    t["seen"][P.c][-1] = (4, P.c, P.out[1][P.c])
    P.hooks["layer"] = lambda p, m: m | dict(round=m["m"] + 1) if (p - P.a - m["m"] + 2) % 3 == 0 else m
    g, h = ((1 << CIRCUIT.layers[m][0][0],) * 3 for m in (2, 3))
    return rest(P, 2) and words(P.out[1][P.a], 16)[0] ^ words(P.out[2][P.a], 16)[0] ^ mine(P, t, g) ^ mine(P, t, h) == value(P, g) ^ value(P, h)


def one_pad(net, C):
    """Both messages of Prove between the honest two lie under one pad, and the cheater knows one of them."""
    P = Pool(World(net, C))
    if P.proofs() and P.swap():
        x, y, dg = P.out[LAST][P.a]["next"][0], P.out[LAST][P.b]["prev"][0], b"".join(P.state(P.c)["dgs"][P.b])
        return xor(xor(x, y[:len(x)]), dg[:len(x)]) == np.concatenate(P.state(P.a)["levels"]).astype("<u2").tobytes() and P.show() and P.keep()


def fit(P, p, dg=None):
    """The cheater reads the pair of the honest place p and answers with one that passes."""
    x, t, g = P.who[P.c], P.state(P.c), P.c if p == P.a else P.b
    u, s, z = np.frombuffer(x.hide(t, g, 29, p, P.out["swap"][p]["prev" if p == P.a else "next"][0]), "<u2")
    return {"prev" if p == P.a else "next": P.resend(g, 29, np.array([1, u ^ s, z], "<u2").tobytes(), dg or t["dgs"][P.b if p == P.a else P.a])}


def changed(net, C):
    """The network changes a layer between the honest two, and the cheater passes both tests."""
    P, (layer, n) = Pool(World(net, C)), GATE[base(CIRCUIT.coin)]
    P.hooks = dict(show=lambda p, m: m if p == P.c else m | fit(P, p), layer=lambda p, m: m | dict(bits=flip(m["bits"], n)) if (p, m["m"]) == (P.b, layer) else m)
    P.make()
    return P.w.unsound(P.pid)


def hidden_bits(P, bits):
    """The factors of group a in the proof of place a, if its random bits are these. All other pieces follow from what the cheater holds."""
    t, (a, b, c) = P.state(P.c), (P.a, P.b, P.c)
    val = {a: dict(bits), b: t["val"][b], c: t["val"][c]}
    part = lambda g, h, pr: reduce(int.__xor__, (piece(val, x, g) & (piece(val, y, g) ^ piece(val, y, h)) ^ piece(val, x, h) & piece(val, y, g) for x, y in pr))
    for n, pr in CIRCUIT.gates:
        val[a][n] = val[b][n] ^ t["eta"][b][n] ^ part(b, a, pr) ^ t["eta"][c][n] ^ part(a, c, pr)
    return lanes([piece(val, w, a) for _, pr in CIRCUIT.gates for x, y in pr for w in (y, x)], P.J)


def pair_fits(P, v, moved):
    """Does the pair that b sent to the cheater fit the factors v? If a value of level 4 was moved, the cheater does not know the point after it and tries each one."""
    x, t = P.who[P.c], P.state(P.c)
    (tab, rel), first = x.tables(t, P.a), x.draws(t, P.c, "first", P.a)
    (u, l1), (wt, pts), S = tab[True], chain(P.pid, P.S[P.a], t["dgs"][P.a], len(CIRCUIT.gates)), sizes(len(rel))
    vv, hh, last = np.frombuffer(x.hide(t, P.b, 29, P.b, P.out["swap"][P.b]["next"][0]), "<u2").astype(np.int64)
    lin = l1 ^ np.add.reduceat(u * v, np.flatnonzero(np.diff(rel, prepend=-1)), 1) % 2
    lv, one = (prove(u, v, rel, first, pv, wt, lambda n, _: pts[n - 1]) for pv in (0, 1))      # level 5 is affine in the pad of b
    claim, a = total(mul(lag(1, 31, pts[0])[0], np.r_[total(mul(wt, lin)), lv[0]])), spread(v, lag(1, 16, pts[0]))[0]
    for n, L in enumerate(S[:3], 1):
        s, z = (lv[3] ^ np.r_[0xffff, 0 * lv[3][1:]], np.arange(64, 65536)) if n == 3 and moved else (lv[n], pts[n])
        claim, a = total(mul(lag(1, 2 * L - 1, z), np.r_[s[:L - 1], claim ^ total(np.r_[0, s[:L - 1]]), s[L - 1:]])), at(blocks(a, L), lag(1, L, z))
        if n < 3:
            claim, a = claim[0], a[0]
    L, basis = S[3], lag(0, S[3], last)[0]
    pv = mul(vv ^ total(mul(basis[1:], a)), EXP[-LOG[basis[0]] % 65535])
    s = lv[4] ^ mul(pv[:, None], lv[4] ^ one[4])
    return bool((total(mul(lag(0, 2 * L, last)[0], np.c_[s[:, :L], claim ^ total(s[:, 1:L]), s[:, L:]])) == hh).any())


def false_level(net, C, tries=20):
    """The network changes one value of level 4 between the honest two. The pair of b then rules out values of the hidden bits, and in a pool with no change it rules out none."""
    w, want, out = World(net, C), counts(len(CIRCUIT.rel)), []
    for moved in (True, False):
        P = Pool(w)
        P.hooks["swap"] = lambda p, m: m | dict(levels=(flip(m["levels"][0], sum(want[:3])), m["levels"][1])) if moved and p == P.b else m
        if not (P.proofs() and P.swap()):
            return False
        true = {n: P.state(P.b)["val"][P.a][n] for n in [0] + CIRCUIT.rand}
        assert (hidden_bits(P, true) == P.who[P.b].tables(P.state(P.b), P.a)[0][False][0]).all()
        others = [true | dict(zip(CIRCUIT.rand, words(flow(2 * len(CIRCUIT.rand), C, n), 16))) for n in range(tries)]
        out.append((pair_fits(P, hidden_bits(P, true), moved), sum(not pair_fits(P, hidden_bits(P, y), moved) for y in others), P.show() and P.keep()))
        SEEN["moved" if moved else "unmoved"] += out[-1][1]
    SEEN["others"] += tries
    return out[0][0] and out[0][1] > 0 and not out[0][2] and out[1] == (True, 0, True)


def false_coin(net, C, kept=False):
    """Place a gets a changed digest of level 4. Its pair then gives the cheater a sum on hidden bits that no mask covers."""
    P = Pool(World(net, C))
    P.hooks["swap"] = lambda p, m: m | dict(digests=(flip(m["digests"][0], 4, 32), m["digests"][1])) if p == P.a else m
    if not (P.proofs() and P.swap()):
        return False
    x, t = P.who[P.c], P.state(P.c)
    (tab, rel), dg, pv = x.tables(t, P.b), t["dgs"][P.b], x.draws(t, P.b, "second", P.b)[0]
    (wt, pts), false = (chain(P.pid, P.S[P.b], d, len(CIRCUIT.gates)) for d in (dg, swap_in(dg, 4, flip(dg[4], 0, 32))))
    false = false[1]

    def total(levels, u, g):
        true = fold(*tab[False], rel, wt, pts, levels, pv, False)[0]
        return g ^ finish(*fold(*tab[False], rel, wt, false, levels, pv, False), levels[4], false[4])[1][0] ^ mul(u, finish(true, 0, levels[4], false[4])[0][0])

    def model(u, first):
        """The judge runs prover and first verifier again, on these hidden bits and these masks."""
        lin = tab[False][1] ^ np.add.reduceat(u * tab[False][0], np.flatnonzero(np.diff(rel, prepend=-1)), 1) % 2
        shares, pu = cut(first, len(rel))
        return total(prove(u, tab[False][0], rel, first, pv, wt, lambda n, _: pts[n - 1]), *[y[0] for y in finish(*fold(u, lin, rel, wt, false, shares, pu, True), shares[4], false[4])])
    seen = total(t["got"], *np.frombuffer(x.hide(t, P.c, 29, P.a, P.out["swap"][P.a]["prev"][0]), "<u2").astype(np.int64)[:2])
    u = P.who[P.a].tables(P.state(P.a), P.b)[0][True][0]
    P.hooks["show"] = lambda p, m: m | fit(P, p, swap_in(dg, 4, flip(dg[4], 0, 32))) if p == P.a else m
    return seen == model(u, elements(256, "other masks")) != model(1 - u, elements(256, "other masks")) and bool(P.show() and P.keep()) == kept


def one_stream(net, C):
    """One stream of the hidden group serves two proofs, so the pad of one is a share of the other, and a sum on hidden bits loses its mask."""
    P = Pool(World(net, C))
    if not (P.proofs() and P.swap()):
        return False
    x, t, n = P.who[P.c], P.state(P.c), len(CIRCUIT.gates)
    (wa, pts), (wb, _), (tab, rel) = chain(P.pid, P.S[P.a], t["dgs"][P.a], n), chain(P.pid, P.S[P.b], t["dgs"][P.b], n), x.tables(t, P.b)
    last, nodes = lag(0, sizes(len(rel))[3], pts[4])[0], lag(1, 16, np.arange(17, 32))
    seen = int(np.frombuffer(x.hide(t, P.b, 29, P.b, P.out["swap"][P.b]["next"][0]), "<u2")[0]) ^ mul(last[0], t["got"][0][0])
    v, u = (P.who[P.a].tables(P.state(P.a), l)[0][l == P.b] for l in (P.a, P.b))
    model = lambda y: total(mul(last, fold(v[0] ^ y, v[1], rel, wa, pts, t["got"], 0, False)[0])) ^ mul(last[0], total(mul(wb[rel], mul(spread(u[0] ^ y, nodes), spread(tab[False][0], nodes))))[0])      # the judge
    return seen == model(0) != model(1) and P.show() and P.keep()


def mended(P):
    """The network adds the error of the cheater's proof to both pairs."""
    def add(p, m):
        x, t = P.who[P.c], P.state(P.c)
        (u, g), (v, h) = (finish(*s) for s in (x.side(t, P.c, t["dg"]), x.side(t, P.c, t["dg"], t["levels"])))
        side = "next" if p == P.a else "prev"
        return m | {side: (xor(m[side][0], np.array([0, (mul(u, v) ^ g ^ h)[0], 0], "<u2").tobytes()), m[side][1])}
    return dict(show=lambda p, m: m if p == P.c else add(p, m))


def two_chains(P, tries=600):
    """The cheater varies its last level and the last digest for the other verifier, until two pairs fit."""
    @cache
    def search():
        x, t = P.who[P.c], P.state(P.c)
        one, two = x.side(t, P.c, t["dg"]), x.side(t, P.c, t["dg"], t["levels"])
        dgs, last = [t["dg"][:5] + [H(n)] for n in range(tries)], [two[2] ^ np.r_[n, 0 * two[2][1:]] for n in range(tries)]
        u, g = finish(*one[:3], [point("coin", P.pid, P.S[P.c], d) for d in dgs])
        v, h = np.array([np.r_[finish(*two[:2], m, point("coin", P.pid, P.S[P.c], t["dg"][:5] + [x.digest(t, P.c, 5, m.astype("<u2").tobytes())]))] for m in last]).T
        i, j = np.argwhere(mul(u[:, None], v) == g[:, None] ^ h)[0]
        return P.resend(P.c, 28, np.r_[np.concatenate(t["levels"][:4]), last[j]].astype("<u2").tobytes()), P.resend(P.b, 28, b"".join(dgs[i]))
    return dict(swap=lambda p, m: m | dict(levels=search()[0]) if p == P.a else m | dict(digests=search()[1]) if p == P.b else m)


def mirror(net, C):
    P = Pool(World(net, C))
    P.hooks["show"] = lambda p, m: m | dict(next=P.out["swap"][p]["next"]) if p == P.a else m
    return P.make()


def shifted(net, C, at, size=None):
    """e is raised by 64 at the honest places in at: a by the bits from b, b by the bits from the cheater, with or without a changed digest from a."""
    P = Pool(World(net, C))

    def change(p, m):
        x, t, e = P.who[P.c], P.state(P.c), P.e()
        delta = string([sum(((y ^ (y + 64) % 512) >> b & 1) << j for j, y in enumerate(e)) for b in range(9)], 16)
        if p == P.a and "a" in at:
            bits = xor(m["bits"][0], delta)
            return m | dict(bits=(bits, m["bits"][1]), digest=P.resend(P.c, 30, H("shown", P.pid, P.b, bits)))
        if p == P.b and "b" in at:
            bits, true = xor(m["bits"][0], delta)[:size], H("shown", P.pid, P.c, m["bits"][0])
            digest = xor(m["digest"][0], xor(true, H("shown", P.pid, P.c, bits))) if "d" in at else m["digest"][0]
            return m | dict(bits=P.resend(P.b, 30, bits, bare=True), digest=(digest, m["digest"][1]))
        return m
    P.hooks["keep"] = change
    if not P.make() or at != "abd":
        return P.w.unsound(P.pid)
    s, e = Session(P, 0, 16), [(y + 64) % 512 for y in P.e()]
    P.w.allow(P.S, b"m")
    calls = [(j, *s.listed(j)) for j in s.good(e) if j not in s.good()][:1] if s.scored() else []
    return bool(calls) and (s.respond(calls), P.w.rejected())[1]
