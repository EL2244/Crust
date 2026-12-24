"""Parts of helped_adders_inputs.py: moves on the check, the link and the name of a batch."""
from _adders_plays import *


def refit(inp, i, kind, honest, zero=False):
    """The corrupt helpers list, in part i, the points that fit those of the honest ones."""
    for x in inp:
        L = x["lists"] = [list(y) for y in x["lists"]]
        for j in set(range(len(L))) - set(honest):
            L[j][i] = extend(honest, [L[a][i] for a in honest], j + 1, kind)


def false(net, how, at="opened"):
    """True if an honest helper passes a batch that holds a false value. The moves on lists are made at the lists of the rows, or at the last list beside false ANDs."""
    world(net, *((7, 2) if how == "misfit" else (5, 2)))
    big, lie = (1 << ELL) - 1, {"xi": {"sum0": 5}, "xi2": {"sum1": 5}, "D": {"D": 5}, "a": {"a": 1}, "both": {"sum1": 5, "D": -5}}.get(how, {"sum0": 5})
    if how == "fitted":
        lie["e"] = lambda s, Z, nu, e, k: ([(x + 5 * r) % Q for x, r in zip(e, s.r0)], k)
    if how == "long":      # a number that fits modulo q and modulo the order of the exponent
        lie["e"] = lambda s, Z, nu, e, k: ([x + big * (5 * r * pow(big, -1, Q) % Q) for x, r in zip(e, s.r0)], k)
    if how == "and" or at == "last":
        lie = {"send": lambda s, o: [x ^ np.uint8(1) if s.round == 18 and i == 0 else x for i, x in enumerate(o)]}
    if how == "image":
        lie = {"value": lambda y, v: v ^ np.uint8(2) if y == "top0" else v}
    if how == "misfit":
        lie = {"told": lambda o: o | {6: o[6][:-1] + [o[6][-1] ^ np.uint8(o[6][-1].dtype == np.uint8)]}}
    if how == "whole":
        lie = {"off": next(v for v in range(8, 32) if OUT[v] == 0)}
    if how in ("a0", "u0"):
        lie = {"value": lambda y, v: v ^ np.uint8(next(z for z in range(1, 32) if OUT[z] == 0)) if y == how else v}
    if how == "g":
        lie = None

    def change(b, name, inp):
        if name == "reply" and how == "g" and b.p[4].ops[0][0] == "out":
            [x.update(sums=[x["sums"][0] ^ np.uint8(1)]) for x in inp]
        if name == at and how == "zeros":
            [x.update(lists=[[0 * z for z in y] for y in x["lists"]]) for x in inp]
        if name == at and how == "mended":
            for x in inp:
                L = x["lists"] = [list(y) for y in x["lists"]]
                L[0][0] = (L[0][0] - value([y[0] for y in L[:3]], S3, "q") * inv(lag((1, 2, 3))[0])) % Q
        if name == at and how == "each":      # each honest helper sees a list of value 0 through its own point
            for j, x in enumerate(inp):
                L = x["lists"] = [list(y) for y in x["lists"]]
                pts = [L[j][0], 0 * L[j][0], 0 * L[j][0]]
                for i in range(5):
                    L[i][0] = extend((j, -1, 9), pts, i + 1)
    b = Batch(net, lie=lie, change=change)
    return b.passed() and (how not in ("whole", "a0", "u0") or false_g(b)) and (at != "last" or not net.verdict(b.rid)["and"])


def false_g(b): return bool(((b.true(lambda x: x.xi[0]) + b.p[4].g[0] - sum(x.piece[0] for x in b.p)) % 8).any())


def late_blind(net):
    """Two honest helpers open the first coin before the third has taken the second dealing. A dealer then fits its blinds to wires outside the image."""
    world(net)
    b = Batch(net, lie={"value": lambda y, v: v ^ np.uint8(2) if y == "top0" else v}, stop="echo1", change=lambda b, name, inp: name == "echo1" and inp[4].update(held=inp[4].pop("part")))
    net.refused.pop()
    last, o = b.inp["echo1"][0][4], b.out["echo1"][0]
    e = [np.zeros_like(x) for x in o[0]["sums"]]
    pts = [b.p[j].echo2(macs={i: o[i]["macs"][j] for i in range(4) if i != j}, sums=e) for j in range(4)]
    if None in pts:
        return False
    lists = pts + [[extend(S3, [x[0] for x in pts[:3]], 5)]]
    coin = H("coin", H("common", b.p[0].dg, lists), 1, [value([x[0] for x in pts[:3]], S3, "q")])
    x = b.p[0]
    err = [TR[xsum(MUL[theta(x.pt["top0", 0].size, coin, t), 2])] for t in range(LT)]
    one = MUL[E.inv(lage((3, 4, 5))[2]), int(np.argmax(TR))]
    i = [y for y, (k, _) in x.p.second(0).items() if 4 not in x.follow(0, x.many(k, y))].index("z")
    last["held"][0][i] = last["held"][0][i] ^ (np.array(err) * one).astype(np.uint8)
    last["macs"][0] = H("mac", x.keys[4], 0, 4, (x.rid, "first", b.p[4].dg, (x.told[4], last["held"][0])))
    o[4] = b.p[4].echo1(macs=last["macs"], part=last["held"])
    b.stop, b.change = None, lambda b, name, inp: name == "opened" and refit(inp, 3, "e", (2, 3, 4))
    b.rest(pts + [b.p[4].echo2(macs={i: o[i]["macs"][4] for i in range(4)}, sums=e)])
    return b.passed()


def known_coin(net):
    """The lists of the first coin are replaced by zeros, so a dealer knows the coin before it deals its blinds."""
    world(net)

    def change(b, name, inp):
        x = b.p[0]
        if name == "echo1":
            coin = H("coin", H("common", H("common", x.dg, [np.zeros((1, 5), np.int64), np.zeros((1, 5, D2), np.uint8)]), [[np.zeros(1, np.int64)]] * 5), 1, [np.zeros(1, np.int64)])
            err = [TR[xsum(MUL[theta(x.pt["top0", 0].size, coin, t), 2])] for t in range(LT)]
            i = [y for y, (k, _) in x.p.second(0).items() if 4 not in x.follow(0, x.many(k, y))].index("z")
            inp[4]["part"][0][i] = inp[4]["part"][0][i] ^ (np.array(err) * MUL[E.inv(lage((3, 4, 5))[2]), int(np.argmax(TR))]).astype(np.uint8)
            inp[4]["macs"][0] = H("mac", x.keys[4], 0, 4, (x.rid, "first", x.dg, (x.told[4], inp[4]["part"][0])))
        if name == "echo2":
            [y.update(sums=[0 * s for s in y["sums"]]) for y in inp]
        if name == "coin1":
            [y.update(lists=[[0 * l[0]] for l in y["lists"]]) for y in inp]
        if name == "opened":
            refit(inp, 3, "e", (2, 3, 4))
    return Batch(net, lie={"value": lambda y, v: v ^ np.uint8(2) if y == "top0" else v}, change=change).passed()


def picked_coin(net):
    """One wire of dealer 0 is outside the image. Helper 0 hears the other points of the first coin, and lists the point for which all weights miss this wire."""
    world(net)
    miss = bytes(v for v in range(256) if not TR[MUL[[0, OFF[0], OFF[1], OFF[0] ^ OFF[1]][v & 3], 2]])
    good = lambda c: all(first(1, "[%r, 'image', %d]" % (c, t)) in miss for t in range(LT))
    b = Batch(net, lie={"value": lambda y, v: v ^ (2 * (np.arange(len(v)) == 0)).astype(np.uint8) if y == "top0" else v},
              change=lambda b, name, inp: name == "coin1" and pick(inp, b.p[0].dg, "['H', 'coin', %r, 1, [%s]]", good))
    return b.passed() and int(b.true(lambda x: x.dealt_values["top0", 0], "e")[0]) not in IN


def split_and(net):
    """The reply of one AND is split among the honest helpers, so that its wire leaves the image. True if a helper passes with a false g."""
    world(net)
    move = lambda w, t: MUL[w[0], IN[t[0]]] ^ MUL[w[1], IN[t[1]]] ^ MUL[w[2], IN[t[2]]]
    D = next(t for t in np.ndindex(8, 8, 8) if move(lage((3, 4, 5)), t) and not OUT[move(lage((3, 4, 5)), t)])

    def change(b, name, inp):
        if name == "reply" and b.p[4].round == 3:
            for j, t in zip((2, 3, 4), D):
                inp[j]["sums"] = [inp[j]["sums"][0] ^ np.uint8(t)] + inp[j]["sums"][1:]
            for x in b.p[:2]:      # the corrupt helpers move their points to fit
                x.recv = lambda sums, x=x: (x.__dict__.pop("recv"), [y ^ move(lage((3, 4, 5), x.me + 1), D) if i == 0 else y for i, y in enumerate(x.recv(sums))])[1]
    b = Batch(net, change=change)
    return b.passed() and false_g(b)


def split_coin(net):
    """Each honest helper is given a first coin of its own. True if all three list points under it."""
    def change(b, name, inp):
        for j in (2, 3, 4) if name == "coin1" else ():
            l = inp[j]["lists"][j][0]
            inp[j]["lists"] = [[extend((j, 5, 6), [l, l + 1, l + j], i + 1)] for i in range(5)]
    world(net)
    b = Batch(net, change=change, stop="echo3")
    return all(x is not None for x in b.out["echo3"][0]) and len({x.coin for x in b.p[2:]}) == 3


def no_blind(net):
    world(net)
    b = Batch(net, stop="echo3")
    return int(value([x[1] for x in b.out["echo3"][0][:3]], S3, "q")[0]) == b.true(lambda x: x.bare)


def altered(net, how):
    """The coordinator changes a list or a reply on its way. True if an honest helper passes."""
    def change(b, name, inp):
        for j, x in enumerate(inp):
            if name == "inputs" and how == "places":
                L = x["lists"] = [dict(y) for y in x["lists"]]
                L[3].update(places=[(0, 0), (0, 0)], new=[(np.zeros(19, np.uint8), np.zeros(3, np.uint8))] * 2)
            if name == "listed" and how == "e":
                x["lists"] = [dict(y, e=[(y["e"][0] + (i == 3) - (i == 4)) % Q, y["e"][1]]) for i, y in enumerate(x["lists"])]
    world(net)
    return Batch(net, change=change).passed()


def unlike(net, how):
    """Honest helpers are given unlike tasks under one name."""
    world(net, form="reuse" if how == "donors" else "plain")
    if how == "count":
        return Batch(net, tasks={4: dict(n=2)}).passed()
    if how == "donors":
        b = Batch(net, 2)
        for a in b.hand(S3, (0, 1)):
            a.ask("close"), a.frees()
        return Batch(net, donors={0: (b.rid, 0)}, tasks={4: dict(donors={0: (b.rid, 1)})}).passed()
    r, rows, rhs, S = net.ring, [], [], (1, 2, 3)      # helper 4 reads the key of holder 2 where the others read that of holder 1
    l4, K = lag((1, 2, 0), 5), lambda i: sum(lag((1, 2, 0), 5)[j] * net.nodes[j].rec["K"][i] for j in (0, 1))
    base = (K(2) - K(1) - l4[2] * net.nodes[1].rec["Kown"]) % Q
    for _ in range(6):
        b = Batch(net, 6, signers=(0, 1, 2, 3), tasks={4: dict(signers=[1, 2, 3, 4])})
        for a in b.ok and b.hand(S, range(6)) or ():
            if a.one(MSG) and a.two() and a.three() is not None:
                g, V = a.name["group"], r.slots(a.psi, (a.psi2 + 16 * r.by(a.c, a.t)) % Q)
                known = (sum(l4[j] * r.slots(b.p[j].xi[g], b.p[j].xw[g]) for j in (0, 1)) + l4[2] * V) % Q
                y = (sum(m["one"][1] for m in a.o) - a.g1[1]) * inv(b.p[4].Lq) - int((base * known % Q).sum())
                rows.append(np.concatenate([l4[2] * known.ravel(), -l4[2] * r.fwd(a.c)[0]]) % Q), rhs.append(y % Q)
    if len(rows) < 32:
        return False
    x = gauss(np.array(rows[:32]), np.array(rhs[:32]))
    K2 = (base + l4[2] * x[:24].reshape(3, 8)) % Q
    unit = (K2 * np.concatenate([np.full((1, 8), 8), 16 * r.A(a.rho)[:, 0] % Q]) % Q).sum(0) % Q
    return wins(net, r.back((x[24:] * np.array([inv(v) for v in unit]) % Q)[None]))


def gauss(A, y):
    A = np.concatenate([A, y[:, None]], 1) % Q
    for i in range(len(A)):
        p = i + int(np.argmax(A[i:, i] > 0))
        A[[i, p]] = A[[p, i]]
        A[i] = A[i] * inv(A[i, i]) % Q
        f = A[:, i].copy()
        f[i] = 0
        A = (A - f[:, None] * A[i]) % Q
    return A[:, -1]


def replay(net, task=True, nonces=True):
    """After a restart of all parties the callers are given the old task again, and the coordinator names the old nonces again."""
    world(net)
    b = Batch(net)
    a = shown(b)
    [net.restart(j) for j in range(5)]
    b2 = Batch(net, tasks={j: dict(name=b.task["name"]) for j in range(5) if task}, change=lambda c, name, inp: name == "names" and nonces and inp.__setitem__(slice(None), b.inp["names"][0]))
    return pair(net, a, shown(b2, msg=b"second"))


def over_cap(net):
    world(net)
    b = Batch(net, CAP + 1, stop="coin1")
    return b.alive is not None and any(z >> 66 for x in b.p[2:] if hasattr(x, "f") for z in x.zed(x.val, x.me))


def odd_list(net):
    world(net)
    return any(b.ok and (b.hand(S), b.sent[4])[1] for L, S in (((0, 0, 1), (0, 0, 1)), ((0, 1), (0, 1))) for b in [Batch(net, signers=L)])


def probe(net, how):
    """Two bits of equal weight in a mask piece of an honest dealer are flipped, in its list or by a told point. The link holds exactly if the bits differ."""
    world(net)
    seen = []

    def change(b, name, inp):
        n = 3 * int((b.p[3].p.dit[1] == 3).sum()) if name in ("dealt", "inputs") else 0
        flip = pack5(np.isin(np.arange(2 * n), (0, n)))
        if name == "inputs" and how == "list":
            [x.update(lists=[dict(y, m1=y["m1"] ^ flip) if i == 3 else y for i, y in enumerate(x["lists"])]) for x in inp]
        if name == "inputs" and how == "one":      # helper 2 alone hears the changed list
            inp[2]["lists"] = [dict(y, m1=y["m1"] ^ MUL[E.inv(lage((3, 4, 5))[0])][flip]) if i == 3 else y for i, y in enumerate(inp[2]["lists"])]
        if name == "dealt" and how == "told":
            i = [y for y, (k, _) in b.p[0].p.first(3).items() if 2 not in b.p[0].follow(3, b.p[0].many(k, y))].index("m1")
            inp[2]["part"][3][i] = inp[2]["part"][3][i] ^ MUL[E.inv(lage((3, 4, 5))[0])][flip]
        if name == "opened":
            refit(inp, 2, "e", (2, 3, 4))
    for _ in range(8):
        b = Batch(net, change=change)
        seen.append((b.passed(), hasattr(b.p[3], "val") and b.p[3].val["m", 1][0, 0] == 1))
    return {x for x, _ in seen} == {True, False} and all(x == y for x, y in seen)
