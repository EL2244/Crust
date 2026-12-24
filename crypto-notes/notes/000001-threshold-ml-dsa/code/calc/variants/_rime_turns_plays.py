"""Plays for rime_turns_toy.py. A lying coordinator acts with the corrupt parties, whose objects it reads. Honest parties get messages only."""
from _rime_turns_run import *

M, OLD = b"the goal", b"an old message"
five = lambda net, form="gates", schedule="flags", C=(0,), T=3, **k: World(net, "five", T, form, schedule, C, **k)
won = lambda w, r, msg=M: bool(r) and w.valid(msg, r[0])
falls = lambda w: w.ok and set().union(*(w.p[c].pieces for c in w.C)) == set(range(len(w.d.blocks)))


def bare(x, who, j, z, label=None):
    """The sum of the responses of who, less their masks with corrupt workers."""
    label = label or x.g.d.H("mask", x.lb, j)
    return (sum(z[i] for i in who) - sum(x.desk.mask(x.p[c].keys[i], i, c, label) for i in who for c in x.W if c in x.w.C)) % Q


def fits(g, W, i, c, z, hi):
    """True if z answers the challenge c on the nonce with these cells. It reads public values only."""
    return abs(centred((mat_vec(g.a, z, ZETAS) - times(c, g.share_image(W, i)) - ((2 * hi + 1) * Q >> 11)) * g.d.L % Q)).max() < 2**17 * g.d.L


def cells(x, i): return ((x.made[i][1] - x.g.opened(i, x.sds[x.W.index(i)], x.K)[1]) % 1024).reshape(x.K, -1)
def known(w, W, who): return sum(k * w.p[c].pieces[u][:1280] for i in who for u, k in w.d.weights(W, i).items() for c in [next((c for c in w.C if u in w.p[c].pieces), None)] if c is not None)
def lacked(w): return [u for u in range(len(w.d.blocks)) if not any(u in w.p[c].pieces for c in w.C)][0]


def key_from(w, who, xs):
    """Two answers on one nonce give the first part of the piece that the corrupt parties lack. Its public image tests it."""
    xs = [x for x in xs if x and all(x.said.get(i) for i in who)]
    for x, y in combinations(xs, 2):
        for j in range(min(x.K, y.K)):
            if all(j in v.said[i][1] for v in (x, y) for i in who) and x.picks[j][2] != y.picks[j][2]:
                dz = (bare(x, who, j, {i: x.said[i][1][j] for i in who}) - bare(y, who, j, {i: y.said[i][1][j] for i in who})) * w.d.L % Q
                inv = np.array([pow(int(v), Q - 2, Q) for v in ntt((x.picks[j][3] - y.picks[j][3]) % Q, ZETAS)])
                s = (np.concatenate([intt(ntt(p, ZETAS) * inv % Q, ZETAS) for p in dz.reshape(5, 256)]) - known(w, x.W, who)) * pow(w.d.L, -1, Q) % Q
                if abs(centred((w.g.t[lacked(w)] - mat_vec(w.g.a, s, ZETAS)) % Q)).max() <= 4:
                    return True


def parity(w, doubled, c, extra):
    """doubled is twice a sum of responses. True if it gives c times the lacked piece modulo 2, for a c that is not even."""
    true = next(p.pieces[lacked(w)] for p in w.p if lacked(w) in p.pieces)[:1280]
    return bool((c % 2).any()) and ((centred(doubled % Q) - extra - times(c, true)) % 2 == 0).all()


# descriptions and key generation
def short(net, key="five", T=3, C=(0,), S=(0, 1, 2), W=(0, 1), K=8, **k):
    """One honest approval is missing: the last party of S does not approve."""
    w = World(net, key, T, corrupt=C, **k)
    if w.ok:
        w.allow(S[:-1], M)
        return won(w, signs(w, S, W, M, K))


def uncovered(net): return falls(World(net, "Fano", 5, corrupt=(0, 1), blocks=FANO[1:], bound=(3, 1)))
def doubled(net): return falls(five(net, N=3, blocks=singles(3) + [(2,)], bound=(3, 2)))
def no_workers(net): return none_binds(five(net, bound=(1, 2), row="2 of 2 gauss", dist="gauss"))
def sized_badly(net, T): return none_binds(five(net, T=T))


def none_binds(w):
    """True if the key is certified and each honest party refuses Reveal on an approved message for all sets S and W. Each try runs on a copy, so that one commitment serves."""
    if w.ok:
        w.allow(range(w.d.N), M)
        sets = [x for k in range(w.d.N + 1) for x in combinations(range(w.d.N), k)]
        for p in (p for p in w.p if not p.corrupt):
            hd = p.offer()
            cm, sw, _ = p.commit(hd=hd, salt=ZERO, K=1)
            if any(p.clone().reveal(hd=hd, S=S, W=W, cms=[cm] * len(W), total=sw, ctx=CTX, msg=M) for S in sets for W in sets):
                return False
        return True


def walked(net, who):
    """Data of a foreign group make a party or a relying party walk all sets of that group. The party has stored its place and box, so it does not search for its key."""
    a, b = five(net), World(net, "teams", 4)
    r = Relier(net, "relying party")
    r.pid, n = a.d.pid, Desc.walks
    Desc.memo.clear()
    a.m[1].recover(b.data, 1, a.data["certs"][1][0]) if who == "party" else r.take(data=b.data, acks=b.acks)
    return Desc.walks > n


def stored(net):
    """A stored place and box recover the own key."""
    a = five(net)
    return a.m[1].recover(a.data, 1, a.data["certs"][1][0]) is not None


def from_seeds(net, teams):
    """Keys from seeds on another cover. The corrupt parties form the approval keys of parties in their block."""
    triples = list(combinations(range(5), 3))
    C, S, W, x = ((0, 2, 4), (0, 1, 2, 3, 4, 5, 6), (0, 2, 4, 6), dict(N=10, blocks=on_teams(triples, [2] * 5))) if teams else ((0, 1, 2), (0, 1, 2, 3, 4), (0, 1, 2, 4), dict(blocks=triples[1:] + [(0, 1, 2, 3)]))
    w = World(net, "estimates", len(S), corrupt=C, f=3, row="4 of 5 estimates", bound=(7, 4), **x)
    if w.ok:
        seeds = {u: v for c in C for u, v in w.p[c].seeds.items()}
        w.allow(W, M)
        return won(w, signs(w, S, W, M, 20, approve=lambda x: x.keys.update({p: {i: x.desk.ak(seeded(w.g, seeds, p, i), p, x.mu) for i in W} for p in x.rest})))


def repaired(net, p):
    """One honest helper is asked for a repair under a key of the coordinator. Its caller confirms each number that names no honest party."""
    w = World(net, "estimates", 5, corrupt=(0, 1))
    (dk, ek), gid, u = net.pair("kem"), w.g.gid, lacked(w)
    if p not in (2, 3, 4):
        w.p[2].confirmed.add((gid, p, ek))
    if r := w.p[2].help(gid=gid, p=p, ek=ek):
        x = xor(r[2], HK("pad", HK("wrap", net.decaps(dk, r[1]), gid, 2, p, r[1]), n=len(r[2])))
        return any((w.g.image(w.d.piece(x[k:k + 32], w.g.sid, u)) == w.g.t[u]).all() for k in range(0, len(x), 32))


def other_row(net, how):
    """A row for another L or f: the key is certified, and none of 12 honest sessions signs. On its own row the first key signs."""
    w = World(net, "five", 5, f=3, bound=(7, 4), blocks=list(combinations(range(5), 3))) if how == "f" else World(net, "four", 3, row="Fano" if how == "L" else "four blocks")
    if w.ok:
        W = sorted(w.d.work)[0]
        S = tuple(range(5)) if how == "f" else W
        w.allow(S, M)
        n = len(net.refused)
        return signs(w, S, W, M, 18, 12) is None and len(net.refused) == n


def twin(net):
    """One party stands at places 1 and 2. Its caller starts a run at each, and it recovers at each."""
    w = five(net, twins={2: 1})
    if w.ok:
        w.allow((1,), M)
        return won(w, signs(w, (0, 1, 2), (0, 1), M))


def swapped(net, entry):
    """Party 3 deals nothing to party 4. The coordinator puts a ciphertext of its own in place of that of 3, and with entry also the tag and identifier that 3 lists."""
    got = {}

    def lie(w, r, i, reply):
        if (r, i) == (3, 4):
            m, d = w.m[0], w.m[0].d
            ct, key = net.encaps(w.e2[4][0][0], net.rng.bytes(32))
            ps = HK("pair", key, m.v2, 3, 4, ct)
            got["key"], e = d.H("dkg/pairkey", HK("give", ps), n=32), list(reply["entries"])
            if entry:
                e[3] = ([HK("tag", ps, b"")], [e[3][1][0], m.key_id(got["key"], 3, 4)], e[3][2])
                got["e3"] = e
            return dict(entries=e, private=reply["private"] | {3: (ct, b"")})
        return reply
    w = five(net, lie=lie, runs=1)
    if entry and w.p:      # data on the view of party 4, with its certification only
        v = HK("view", HK("view", w.m[0].v2, 3, [HK("entry", e) for e in got["e3"]]), 4, [HK("entry", w.m[l].mine) for l in range(5)])
        public = dict(w.data["public"], ids=[e[1] for e in got["e3"]])
        data = dict(w.data, view=v, public=public)
        r = Relier(net, "relying party")
        r.pid, gid = w.m[0].d.pid, HK("group", w.m[0].d.pid, v, public)
        c, there = w.m[0], [m.recover(data) for m in w.m[1:]]      # all honest parties are shown these data and asked to acknowledge
        w.p[4] = there[-1]
        if r.take(data=data, acks=[net.sign(c.sk, "ack", gid)] + [m.ack(p) for m, p in zip(w.m[1:], there)]) is None or w.p[4] is None:
            return
        w.p[0] = Signer(c, Group.of(c.d, gid, public), 0, c.keys, c.seeds, {u: c.d.piece(c.seeds[u], c.sid, u) for u in c.d.held(0)})
        w.g, w.d, w.ok = w.p[4].g, c.d, True
        w.desk = Desk(net, w.g)
    if w.ok:
        w.allow((4,), M)
        return won(w, signs(w, (0, 3, 4), (0, 4), M, approve=lambda x: x.keys.update({3: {4: x.desk.ak(got["key"], 3, x.mu), 0: x.desk.ak(w.p[0].keys[3], 3, x.mu)}})))


def long_share(net, how):
    """An honest worker answers on a share that fails the key check, or that no key check read."""
    w = World(net, "five", 3, "gates", "masked", (0,), N=13, blocks=singles(13), bound=(15, 4)) if how == "key" else five(net, schedule="masked")
    S, W = (0, 1, 2), ((0, 1) if how == "key" else (1,))
    if w.ok:
        w.allow(S, M)
        x = Session(w, S, W, 8)
        x.name(M), x.approve()
        if how == "alone":
            x.keys = {p: w.p[p].approve(W=(1, 3), ctx=CTX, msg=M) for p in x.rest}
        if x.reveal() and x.steer() is None and x.sign([1]):
            return not w.p[1].passes(W) and any(fits(w.g, W, 1, x.picks[j][3], bare(x, [1], j, {1: z}), cells(x, 1)[j]) for j, z in x.said[1][1].items())


# sessions with gates and tags
def quorum(net, how, form="gates"):
    """Three of five must approve, party 0 is corrupt, and one honest party approves."""
    w, S, W, k = five(net, form), (0, 1, 2), (0, 1), {}
    w.allow((2,) if how == "worker" else (1,), M)
    w.allow((1, 2), OLD)
    mu = w.g.mu(CTX, M)
    if how == "mirror":
        k["approve"] = lambda x: x.keys.update({2: {1: w.p[1].approve(W=(0, 2), ctx=CTX, msg=M)[2], 0: x.desk.ak(w.p[0].keys[2], 2, mu)}})
    if how in ("old", "own W", "wide W"):
        other = {"old": W, "own W": (1, 2), "wide W": (0, 1, 3, 4)}[how]
        k["approve"] = lambda x: x.keys.update({2: (w.p[2].approve(W=other, ctx=CTX, msg=OLD) or {}) | {0: x.desk.ak(w.p[0].keys[2], 2, mu)}})
    S = {"small": W, "T": W, "repeat": (0, 0, 1), "ghost": (0, 1, 9), "apart": (0, 2, 3)}.get(how, S)
    if how == "ghost":
        k["approve"] = lambda x: x.keys.update({9: {i: x.desk.ak(ZERO, 9, mu) for i in W}})
    if how == "T":
        k["reveal"] = dict(T=2)
    if how == "form":
        k.update(reveal=dict(form="tags"), sign=dict(form="gates"))
    if how == "kept S":
        k["sign"] = dict(S=W, keys={})
    if how == "mu":
        return won(w, signs(w, S, W, OLD, approve=lambda x: x.approve(mu=mu), reveal=dict(mu=mu), mu=mu, goal=M))
    if how == "kept mu":
        w.p[1].approved.discard((w.g.gid, CTX, M))
        return won(w, signs(w, S, W, OLD, sign=dict(mu=mu), goal=M))
    if how == "pair":
        return won(w, paired(w, S, W, M))
    return won(w, signs(w, S, W, M, **k))


def two_keys(net, how):
    """Two keys on one description. Parties 1 and 2 approve under the first, and in "carry" party 1 also approves under the second."""
    a = five(net)
    b = five(net, members=a.m)
    a.allow((1, 2), M)
    if how == "carry":
        b.allow((1,), M)
        return won(b, signs(b, (0, 1, 2), (0, 1), M, approve=lambda x: x.keys.update({2: a.p[2].approve(W=x.W, ctx=CTX, msg=M)})))
    return won(b, signs(b, (0, 1, 2), (0, 1), M))


def gates_twice(net):
    """Two states on one message that party 2 has not approved. The coordinator tries each reply as a gate of the other."""
    w = five(net)
    w.allow((1,), M)
    x, y = (Session(w, (0, 1, 2), (0, 1), 8) for _ in "xy")
    return any(v.name(M) or not v.reveal() for v in (x, y)) or w.g.opened(1, xor(x.out[1][0], y.out[1][0]), 8)[0] in (x.cms[1], y.cms[1])


def listed_twice(net):
    """W lists the honest worker twice, so it halves the lacked piece and adds no mask. This list also lies inside a block."""
    w = five(net, schedule="masked")
    w.allow((1, 2), M)
    hd, sd = w.p[1].offer(), net.rng.bytes(48)
    x = Session(w, (0, 1, 2), (1, 1), 8, {1: hd}, {1: w.p[1].commit(hd=hd, salt=ZERO, K=8)})
    x.cms, x.total = [x.cms[0], w.g.opened(1, sd, 8)[0]], x.made[1][1]
    x.name(M)
    x.keys = {p: w.p[p].approve(W=(1, 3), ctx=CTX, msg=M) for p in x.rest}
    if x.reveal():
        x.sds[1] = sd
        x.steer()
        return x.sign() and any(parity(w, 2 * z, x.picks[j][3], times(x.picks[j][3], known(w, x.W, [1]))) for j, z in x.said[1][1].items())


def outside(net):
    """W does not hold the party that is asked."""
    w = five(net)
    w.allow((1, 2), M)
    hd = w.p[1].offer()
    cm, sw, _ = w.p[1].commit(hd=hd, salt=ZERO, K=8)
    return w.p[1].reveal(hd=hd, S=(0, 1, 2), W=(0, 2), cms=[cm, cm], total=sw, ctx=CTX, msg=M) is not None


def chosen(net, how):
    """The honest worker answers a challenge that the coordinator knew before the worker bound it, or fixed after it saw all seeds."""
    w = five(net, schedule="masked")
    w.allow((1,) if how in ("own cm", "own sd") else (1, 2), M)
    return any(chosen_once(net, w, how) for _ in range(3))      # a session may end with no accepted attempt


def chosen_once(net, w, how):
    x, sd = Session(w, (0, 1, 2), (0, 1), 8), net.rng.bytes(48)
    if how == "own cm":
        x.cms[1] = w.g.opened(1, sd, 8)[0]
    x.name(M), x.approve()
    if not x.reveal():
        return
    more = {}
    if how in ("own cm", "own sd"):      # no approver has answered, so the true seed stays shut, and the image follows from the response
        x.sds = [w.p[0].mem[x.hd[0], "reveal"]["sd"], sd]
        x.steer()
        return x.sign([1]) and any(abs(centred(bare(x, [1], j, {1: z}) * 2 % Q)).max() < 2**21 for j, z in x.said[1][1].items())
    hi = cells(x, 1)
    x.steer()
    first = list(x.picks)
    if how == "sum":
        more["total"] = (x.total + 7) % 1024
    else:
        x.sds[0] = sd
    if how == "list":
        more["cms"] = [w.g.opened(0, sd, 8)[0], x.cms[1]]
    x.steer(total=more.get("total"))
    return x.sign([1], **more) and any(first[j] and first[j][2] != x.picks[j][2] and fits(w.g, x.W, 1, x.picks[j][3], bare(x, [1], j, {1: z}), hi[j]) for j, z in x.said[1][1].items())


def other_workers(net):
    """Reveal names the honest worker 2, so the corrupt party 3 counts as the approver. Sign names party 3 as the worker."""
    w, S, W, W2 = five(net, schedule="masked", C=(3,)), (1, 2, 3), (1, 2), (1, 3)
    w.allow((1,), M)
    for _ in range(14):
        x = Session(w, S, W2, 8)
        x.name(M)
        x.ssid, st = w.desk.ssid(x.mu, S, W, x.cms, x.total, None), w.p[3].mem[x.hd[3], "commit"] | dict(W=W2)
        out = w.p[1].reveal(hd=x.hd[1], S=S, W=W, cms=x.cms, total=x.total, ctx=CTX, msg=M)
        x.sds = [xor(out[0], w.desk.gate(x.mu, x.ssid, 1, S, W, [w.desk.ak(w.p[3].keys[1], 3, x.mu)])), st["sd"]]
        x.steer()
        if not x.sign([1], W=W2):
            return
        if any(w.desk.finish(x.picks[j], [z, w.p[3].answer(st, j, x.picks[j][3], w.d.H("mask", x.lb, j))], CTX, M) for j, z in x.said[1][1].items()):
            return True


def many(net, how):
    w = five(net)
    w.allow((1, 2), M)
    for _ in range(6):
        x = Session(w, (0, 1, 2), (0, 1), 40 if how == "K" else 18)
        if not x.ok or x.name(M) or x.approve() or not x.reveal() or x.steer() or not x.sign([1]):
            return
        if how == "K":
            return True
        down = [j for j, b in enumerate(x.said[1][0]) if not b and x.picks[j]]
        z = w.p[1].respond(hd=x.hd[1], want=tuple(down[:1] if how == "flag" else range(x.K))) or {}
        if any(j in down and fits(w.g, x.W, 1, x.picks[j][3], bare(x, [1], j, {1: z[j]}), cells(x, 1)[j]) for j in z):
            return True


def reused(net, copy=False, form="gates"):
    """One commitment serves two approved messages: the state is taken twice, or the process is copied."""
    w = five(net, form, "masked")
    for n in range(12):
        x, xs = Session(w, (0, 1, 2), (0, 1), 8), []
        twin = w.p[1].clone() if copy else w.p[1]
        for msg, p in ((b"a%d" % n, w.p[1]), (b"b%d" % n, twin)):
            w.allow((1, 2), msg)
            y = Session(w, x.S, x.W, 8, x.hd, x.made, {1: p})
            y.name(msg), y.approve()
            xs.append(y if y.reveal() and y.steer() is None and y.sign([1]) else None)
        if key_from(w, [1], xs):
            return True


def framed(net, form):
    """An honest coordinator, honest workers and a corrupt approver that sends false keys."""
    w = five(net, form)
    w.allow((1, 2), M)
    x = Session(w, (0, 1, 2), (1, 2), 4)
    x.name(M), x.approve()
    x.keys[0] = {i: net.rng.bytes(len(v)) for i, v in x.keys[0].items()}
    x.reveal()
    if form == "tags":      # one bit changes on the way
        x.sds[0] = xor(x.sds[0], bytes(47) + b"\x01")
    [w.desk.opens(i, sd, cm, 4) for i, sd, cm in zip(x.W, x.sds, x.cms)]
    return bool(w.desk.named)


def weighed(net):
    """Estimates are weighed by S in place of W, so the accept test reads a vector that fails the key check."""
    w = World(net, "estimates", 5, schedule="flags", corrupt=(0, 1))
    S, W = (0, 1, 2, 3, 4), (0, 1, 2)
    w.allow(S, M)
    x, seen, test = Session(w, S, W, 8), [], w.p[2].accept
    w.p[2].accept = lambda c, v, y, label: seen.append(v) or test(c, v, y, label)      # the harness notes what the test reads
    x.name(M), x.approve()
    return x.reveal() and x.steer() is None and x.sign([2]) and (seen[0] == w.p[2].residual(W, S)).all() and not w.p[2].passes(W, S)


def stale(net, form):
    """An honest coordinator gets false keys from an approver once, and true keys later."""
    w, first = five(net, form), []
    w.allow((1, 2), M)

    def approve(x):
        x.approve()
        if not first:
            x.keys[0] = dict.fromkeys(x.W, ZERO)
        first.append(1)
    return signs(w, (0, 1, 2), (1, 2), M, approve=approve, careful=True) is None


# bound turns
def copied(net, how):
    """Worker 3 is copied beside the corrupt worker 1. Parties 0 and 2 are sound, except in "stuck" and "period", where the source of 0 always gives the same bytes or two strings in turn. The list of handles fits the sets 0, 1, 3 and 1, 2, 3."""
    w, S, S2, W = five(net, "bound", "masked", (1,)), (0, 1, 3), (1, 2, 3), (1, 3)
    P = w.p
    P[0].served = {"stuck": [bytes(48)], "period": [bytes(48), b"1" * 48]}.get(how, []) * 99
    for n in range(12):
        h = {0: P[0].offer(), 1: P[2].offer(), 2: None, 3: P[3].offer()}
        h[2], a, b, hds = h[1], b"a%d" % n, b"a%d" % n if how in ("ssid", "gates") else b"b%d" % n, [h[0], h[1], h[3]]
        w.allow((0, 2, 3), a), w.allow((0, 2, 3), b)
        P[1].mem[h[1], "offer"] = {}
        other = how != "period" and P[0].offer()
        early = how in ("S in tk", "hds in tk", "K in tk", "W in tk")
        if early:
            P[3].served = [net.rng.bytes(48)]
            twin = P[3].clone()
        commit = lambda p, S, W, hds, K: p.commit(hd=hds[S.index(p.i)], salt=ZERO, K=K, S=S, W=W, hds=hds)
        made = {i: commit(P[i], S, W, hds, 8) for i in W}
        twin = twin if early else P[3].clone()
        x = Session(w, S, W, 8, h, made)
        x.name(a)
        if how != "gates":
            x.approve()
        Sy, hy, Ky = S2 if how in ("kept S", "S in tk") else S, h | ({0: other} if how == "hds in tk" else {}), 7 if how == "K in tk" else 8
        Wy = (0, 3) if how in ("kept W", "W in tk") else W
        ly = [hy[i] for i in Sy] if Sy == S else hds
        c, hy = P[1].clone(), hy | {1: ly[Sy.index(1)]}
        c.mem[hy[1], "offer"] = {}
        m2 = {i: (commit(twin, Sy, Wy, ly, Ky) if early else made[3]) if i == 3 else commit(c if i == 1 else P[i], Sy, Wy, ly, Ky) for i in Wy}
        y = Session(w, Sy, Wy, Ky, hy, m2, {3: twin, 1: c})
        if not x.reveal() or not y.ok:
            return
        y.hds = ly
        y.name(b)
        x.steer()
        if how == "gates":      # the seed shows on a session that no approver bound, so the coordinator knows the next challenges ahead
            ahead = w.g.all_picks(y.mu, y.total, [w.g.opened(1, c.mem[hy[1], "commit"]["sd"], 8)[1], w.g.opened(3, x.sds[1], 8)[1]])
            y.approve()
            return y.reveal() and y.steer() is None and y.sign([3]) and any(ahead[j] and ahead[j][2] == y.picks[j][2] for j in y.said[3][1])
        x.sign([3])
        more = {"handle": dict(hd=other), "hds in lk": dict(hd=other, hds=[other] + hds[1:]), "W in lk": dict(W=(1, 4)), "approver S": dict(hd=other, S=(0,), hds=[other])}.get(how, {})
        if how == "period":      # a new Offer brings back the spent handle
            P[0].offer()
        if how == "ssid":
            y.keys = x.keys
        elif how != "tags":
            y.approve(**more)
        if y.reveal():
            if how == "tags":
                y.sds[1] = x.sds[1]
            y.steer(), y.sign([3])
            if key_from(w, [3], [x, y]):
                return True


def shifted(net, how):
    """Two honest workers are copied. A sound party has one handle at its rank in S and one at its rank in S2, the place of a corrupt party in S."""
    key, T, C, S, S2, W, sound = ("Fano", 5, (1, 5), (1, 2, 3, 4, 5), (0, 1, 2, 3, 4), (1, 2, 3), 4) if how == "lk" else ("four", 4, (0, 4), (1, 2, 3, 4), (0, 1, 2, 3), (1, 2, 3), 3)
    w = World(net, key, T, "bound", "masked", C)
    P, who = w.p, [i for i in W if i not in C and i != sound]
    for n in range(40 if how == "lk" else 1):
        a, b, h = b"a%d" % n, b"b%d" % n, {i: P[i].offer() for i in S}
        h[S[-1]] = P[sound].offer()
        P[S[-1]].mem[h[S[-1]], "offer"] = {}
        w.allow(range(len(P)), a), w.allow(range(len(P)), b)
        x = Session(w, S, W, 12, h)
        at, hds = {i: P[i].clone() for i in who}, x.hds
        x.name(a), x.approve()
        if not (x.reveal() and x.steer() is None and x.sign(who)):
            return
        if how == "lk":
            y = Session(w, S, W, 12, h, x.made, at)
            y.name(b), y.approve([5]), y.approve([4], hd=h[5], S=S2)
            if y.reveal() and y.steer() is None and y.sign(who) and key_from(w, who, [x, y]):
                return True
            continue
        return second(w, x, b, at, who, sound, h[4], S2, hds)


def second(w, x, msg, at, who, l, hd, S2, hds):
    """The sound worker l commits again on (S2, hds). True if the copies answer a second session on their old commitments."""
    made = w.p[l].commit(hd=hd, salt=ZERO, K=x.K, S=S2, W=x.W, hds=hds)
    if made is None:
        return
    y = Session(w, x.S, x.W, x.K, x.hd | {l: hd}, x.made | {l: made}, at)
    y.hds = x.hds
    y.name(msg)
    y.approve()
    m = dict(W=y.W, cms=y.cms, total=y.total, ctx=CTX, msg=msg)
    y.out = {i: y.p[i].reveal(hd=y.hd[i], S=S2 if i == l else y.S, **m) for i in y.W}
    if None in y.out.values():
        return
    shut = lambda i, S, hs: [F(w.p[p].keys[i], "TAG", p, y.desk.lk(y.mu, y.ssid, S, y.W, hs), 80)[32:] for p in S if p not in y.W]      # all approvers are corrupt
    y.got, y.sds = (lambda p, i: y.keys[p][i]), []
    for i in y.W:
        sd = y.out[i][0]
        for g in [y.out[o][1][i][32:] for o in y.W if o != i] + (shut(i, *((S2, hds) if i == l else (y.S, y.hds))) if y.desk.uses("approver gates") else []):
            sd = xor(sd, g)
        y.sds.append(sd)
    y.steer()
    return y.sign(who) and x.lb != y.lb


def beside(net, how):
    """Worker 3 is copied beside the sound worker 1, and the approver 0 is corrupt."""
    w, S, W = five(net, "bound", "masked"), (0, 1, 3), (1, 3)
    w.allow(W, M), w.allow(W, OLD)
    x = Session(w, S, W, 8)
    at, new = {3: w.p[3].clone()}, w.p[1].offer()
    x.name(OLD), x.approve()
    if not (x.reveal() and x.steer() is None and x.sign([3])):
        return
    if how != "tags":
        return second(w, x, M, at, [3], 1, new, S, x.hds if how == "handle" else [x.hds[0], new, x.hds[2]])
    sd = net.rng.bytes(48)
    y = Session(w, S, W, 8, x.hd, x.made, at)
    y.cms[0] = w.g.opened(1, sd, 8)[0]
    y.name(M), y.approve()
    y.sds = [sd, x.sds[1]]
    y.steer()
    return at[3].reveal(hd=y.hd[3], S=S, W=W, cms=y.cms, total=y.total, ctx=CTX, msg=M) and at[3].sign(hd=y.hd[3], sds=y.sds, keys={1: ZERO, 0: y.keys[0][3][:32]}) is not None and x.lb != y.lb


def bound_short(net, how):
    w = five(net, "bound")
    w.allow((1,), M), w.allow((2,), OLD)
    S = (0, 1) if how == "small" else (0, 1, 2)
    return won(w, signs(w, S, (0, 1), M, approve=lambda x: x.approve(**(dict(msg=OLD) if how == "old" else {}))))


# late cells
def late_short(net, how, form="late at pass"):
    """One honest approval. The corrupt party 0 opens or holds."""
    w = five(net, form)
    w.allow((1,), M)
    for _ in range(20):
        x = Late(w, (0, 1, 2), *((1, 0) if how == "holder" else (0, 1)), M, 6)
        x.keys[2][0] = x.desk.ak(w.p[0].keys[2], 2, x.mu)
        if how == "role":      # the honest opener is asked as a holder
            return w.p[1].late_hold(hd=x.hd[1], cm=x.cm, sw=x.sw, sd=bytes(48), ds=x.ds, keys={2: ZERO}, **dict(x.m, opener=0)) is not None
        if (sig := x.run()) is False or sig:
            return w.valid(M, sig)


def outsider_opens(net, b=0):
    """The corrupt party 0 stands in S outside W and acts as the opener under the number b. The honest worker 2 is never asked, and only the holder 1 approves.
    The answer is read as it comes, and less the mask that the holder shares with party 0."""
    w, S, W = five(net, "late at pass"), (0, 1, 2), (1, 2)
    w.allow((1,), M)
    mu = w.g.mu(CTX, M)
    for _ in range(10):
        hd, sd, sw = w.p[1].offer(), net.rng.bytes(48), net.rng.integers(0, 1024, 1536 * 6)
        ds, (cm, pad) = w.p[1].commit(hd=hd, salt=ZERO, K=6, role="holder")[0], w.g.opened(b, sd, 6)
        got = w.p[1].late_hold(hd=hd, S=S, W=W, opener=b, cm=cm, sw=sw, sd=sd, ds=ds, keys={0: w.desk.ak(w.p[0].keys[1], 0, mu)}, ctx=CTX, msg=M)
        if got is None:
            return
        ssid, hi = w.desk.late_ssid(mu, W, b, cm, sw, ds), ((sw - pad) % 1024).reshape(6, -1)
        for j, (x, z) in w.p[1].late_give(hd=hd, want=tuple(got)[:4]).items():
            pick = w.g.pick(mu, (hi[j] + x[0]) % 1024)
            mask = w.desk.mask(w.p[0].keys[1], 1, 0, w.desk.late_label(ssid, j, pick[2]))
            if any(parity(w, 2 * y, pick[3], times(pick[3], known(w, W, [1]))) for y in (z, z - mask)):
                return True


def told_number(net):
    """The honest opener 1 is told the number of the corrupt party 0, which stands in S outside W and makes the cells. The honest worker 2 is never asked, and only the opener approves."""
    w, S, W = five(net, "late at pass"), (0, 1, 2), (1, 2)
    w.allow((1,), M)
    mu = w.g.mu(CTX, M)
    for _ in range(10):
        hd = w.p[1].offer()
        cm, sw = w.p[1].commit(hd=hd, salt=ZERO, K=6, role="opener")[:2]
        got = {j: (net.rng.integers(0, 1024, 1536), ZERO) for j in range(6)}
        ds = [w.desk.digest(0, j, ZERO, got[j][0]) for j in range(6)]
        if (out := w.p[1].late_open(hd=hd, S=S, W=W, opener=0, ds=ds, ctx=CTX, msg=M)) is None:
            return
        ssid = w.desk.late_ssid(mu, W, 0, cm, sw, ds)
        sd = xor(out, w.desk.gate(mu, ssid, 1, S, W, [w.desk.ak(w.p[0].keys[1], 0, mu)]))
        hi = ((sw - w.g.opened(1, sd, 6)[1]) % 1024).reshape(6, -1)
        for j, z in (w.p[1].late_test(hd=hd, sd=sd, got=got, most=4) or {}).items():
            pick = w.g.pick(mu, (hi[j] + got[j][0]) % 1024)
            mask = w.desk.mask(w.p[0].keys[1], 1, 0, w.desk.late_label(ssid, j, pick[2]))
            if any(parity(w, 2 * y, pick[3], times(pick[3], known(w, W, [1]))) for y in (z, z - mask)):
                return True


def outsider_holds(net, form):
    """The honest holder 1 lies outside W. True if it tests on a vector that fails the key check and shows a set flag."""
    w, S, W, seen = five(net, form), (0, 2, 3), (0, 2), []
    w.allow((1, 3), M)
    test = w.p[1].accept
    w.p[1].accept = lambda c, v, y, label: seen.append(v) or test(c, v, y, label)      # the harness notes what the test reads
    for _ in range(20):
        hd = {i: w.p[i].offer() for i in (0, 1)}
        ds, made = w.p[1].commit(hd=hd[1], salt=ZERO, K=6, role="holder")[0], w.p[0].commit(hd=hd[0], salt=ZERO, K=6, role="opener")
        sd, keys = w.p[0].mem[hd[0], "commit"]["sd"], {3: w.p[3].approve(W=(0, 1), ctx=CTX, msg=M)[1]}
        got = w.p[1].late_hold(hd=hd[1], S=S, W=W, opener=0, cm=made[0], sw=made[1], sd=sd, ds=ds, keys=keys, ctx=CTX, msg=M)
        if got is None or got:
            return bool(got) and (seen[-1] == w.p[1].residual(W)).all() and not w.p[1].passes(W)


def opener_outside(net):
    """The honest opener 1 lies outside W, in the second form. True if it sets a flag on a vector that fails the key check."""
    w, S, W = five(net, "late at call"), (0, 2, 3), (2, 3)
    w.allow((1,), M)
    mu, ds = w.g.mu(CTX, M), [bytes(64)] * 6
    for _ in range(20):
        hd = w.p[1].offer()
        cm, sw = w.p[1].commit(hd=hd, salt=ZERO, K=6, role="opener")[:2]
        if (out := w.p[1].late_open(hd=hd, S=S, W=W, opener=1, ds=ds, ctx=CTX, msg=M)) is None:
            return
        sd = xor(out, w.desk.gate(mu, w.desk.late_ssid(mu, W, 1, cm, sw, ds), 1, S, W, [w.desk.ak(w.p[0].keys[1], 0, mu)]))
        got = {j: next(ct for ct in iter(lambda: net.rng.bytes(48), None) if admissible(PS, sample_in_ball(PS, ct))) for j in range(6)}
        if any(w.p[1].late_test(hd=hd, sd=sd, got=got, most=4) or ()):
            return not w.p[1].passes(W)


def late_stuck(net):
    """A key with f = 2 is certified in a late form, and none of 12 sessions of honest parties signs, since the third worker has no role."""
    w, S, W = World(net, "four", 5, "late at pass"), (0, 1, 2, 3, 4), (0, 2, 3)
    if w.ok:
        w.allow(S, M)
        for _ in range(12):
            x = Late(w, W[:2], 0, 2, M, 12)
            x.S, x.W, x.rest = S, W, [1, 4]
            x.keys, x.m = {p: w.p[p].approve(W=W, ctx=CTX, msg=M) for p in x.rest}, x.m | dict(S=S, W=W)
            if x.run(4) is not None:
                return False
        return True


def late_chosen(net, how):
    """The holder 0 is corrupt, and all approve the old message. The opener answers on cells that came after its seed or on a challenge for another message, or it sets a flag on a challenge outside the filter.
    In the play early the approver has not approved, and the opener sets a flag behind its shut gate."""
    w = five(net, "late at pass" if how == "cells" else "late at call")
    w.allow((1,) if how == "early" else (1, 2), OLD)
    for _ in range(30):
        x = Late(w, (0, 1, 2), 0, 1, OLD, 6)
        x.open()
        st = w.p[0].mem[x.hd[0], "commit"] | dict(W=x.W)
        own = {j: w.p[0].cells(st, j) for j in range(6)}
        if how == "cells":
            new = {j: ((c + 5) % 1024, salt) for j, (c, salt) in own.items()}
            z = w.p[1].late_test(hd=x.hd[1], sd=x.sd, got=new, most=4) or {}
            picks = {j: w.g.pick(x.mu, (x.hi[j] + new[j][0]) % 1024) for j in z}
            return any(fits(w.g, x.W, 1, picks[j][3], bare(x, [1], j, {1: z[j]}, x.desk.late_label(x.ssid, j, picks[j][2])), x.hi[j]) for j in z)
        picks = {j: p for j in range(6) for p in [w.g.pick(w.g.mu(CTX, M), (x.hi[j] + own[j][0]) % 1024)] if p}
        got = {j: p[2] for j, p in picks.items()}
        if how == "filter":
            got = {j: next(ct for ct in iter(lambda: net.rng.bytes(48), None) if not admissible(PS, sample_in_ball(PS, ct))) for j in range(6)}
        flags = w.p[1].late_test(hd=x.hd[1], sd=x.sd, got=got, most=4)
        if how in ("filter", "early"):
            if flags is None or any(flags):
                return flags is not None
            continue
        z = flags and w.p[1].late_call(hd=x.hd[1], got={j: own[j] for j in [j for j in got if flags[j]][:4]})
        if z is None:
            return
        for j in z:
            if w.desk.finish(picks[j], [z[j], w.p[0].answer(st, j, picks[j][3], x.desk.late_label(x.ssid, j, got[j]))], CTX, M):
                return True


def late_split(net, how):
    """Both workers are honest. They are led to two challenges on one session name, and the masks cancel unless they read the challenge."""
    w = five(net, "late at pass")
    w.allow((1, 2), M)
    for _ in range(20):
        x = Late(w, (0, 1, 2), 1, 2, M, 6)
        true, false = x.ds, [(net.rng.integers(0, 1024, 1536), ZERO) for _ in range(6)]
        if how == "digests":
            x.ds = [x.desk.digest(1, j, salt, c) for j, (c, salt) in enumerate(false)]
        x.open()
        sd, sw = net.rng.bytes(48) if how == "cm" else x.sd, (x.sw + (how == "sw")) % 1024
        if (got := x.hold(sd=sd, sw=sw)) is None:
            return
        zb = w.p[2].late_test(hd=x.hd[2], sd=x.sd, got={j: false[j] if how == "digests" else got[j] for j in got}, most=4) or {}
        za = w.p[1].late_give(hd=x.hd[1], want=tuple(zb))
        seen = ((sw - w.g.opened(2, sd, 6)[1]) % 1024).reshape(6, -1)
        for j in zb:
            ca = w.g.pick(x.mu, (seen[j] + got[j][0]) % 1024)[3]
            cb = w.g.pick(x.mu, (x.hi[j] + (false[j] if how == "digests" else got[j])[0]) % 1024)[3]
            if parity(w, 2 * (za[j][1] + zb[j]), ca + cb, times(ca, known(w, x.W, [1])) + times(cb, known(w, x.W, [2]))):
                return True


def late_three(net):
    """Three workers on the Fano plane. The third is honest, lacks the hidden piece and is never asked. Two honest parties approve, where three are due."""
    w, S, W = World(net, "Fano", 5, "late at pass", corrupt=(0, 1)), (0, 1, 2, 3, 4), (0, 2, 3)
    for _ in range(60 if w.ok else 0):
        w.allow((2, 4), M)
        hd, mu = {l: w.p[l].offer() for l in (0, 2)}, w.g.mu(CTX, M)
        ds, (cm, sw, _) = w.p[2].commit(hd=hd[2], salt=ZERO, K=12, role="holder")[0], w.p[0].commit(hd=hd[0], salt=ZERO, K=12, role="opener")
        st, keys = w.p[0].mem[hd[0], "commit"], {p: w.p[p].approve(W=W, ctx=CTX, msg=M)[2] for p in (1, 4)}
        got = w.p[2].late_hold(hd=hd[2], S=S, W=W, opener=0, cm=cm, sw=sw, sd=st["sd"], ds=ds, keys=keys, ctx=CTX, msg=M)
        for j, (x, z) in w.p[2].late_give(hd=hd[2], want=tuple(got)[:4]).items():
            pick = w.g.pick(mu, (w.p[0].cells(st | dict(salts=ds), j)[0] + x[0]) % 1024)
            mask = w.desk.mask(w.p[0].keys[2], 0, 2, w.desk.late_label(w.desk.late_ssid(mu, W, 0, cm, sw, ds), j, pick[2]))
            if w.desk.finish(pick, [z, mask, st["y"][j][:1280], times(pick[3], known(w, W, [0, 3])) * pow(6, -1, Q)], CTX, M):
                return True
