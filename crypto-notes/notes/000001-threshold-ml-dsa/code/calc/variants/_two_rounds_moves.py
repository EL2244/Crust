"""Plays for two_rounds_inputs.py on the rules of the design: the switch, the link, the hand-offs and true openings."""
from _two_rounds_lead import *

inv = lambda x, m: pow(int(x), -1, m)
last = lambda W: list(W.C.values())[-1]
KINDS = (("helped", 2, 3), ("any", 3, 4), ("plain", 3, 3))


def solve(A, b, p):
    """The solution of A x = b modulo p, or None if the columns are dependent."""
    A = np.c_[A, b] % p
    for c in range(A.shape[1] - 1):
        r = c + int(np.argmax(A[c:, c] != 0))
        if not A[r, c]:
            return None
        A[[c, r]] = A[[r, c]]
        A[c] = A[c] * inv(A[c, c], p) % p
        x = A[:, c].copy()
        x[c] = 0
        A = (A - np.outer(x, A[c])) % p
    return A[:A.shape[1] - 1, -1]


def whole(A, b):
    """The solution over the integers, by least squares and two steps on the residue."""
    x = np.zeros(A.shape[1], np.int64)
    for _ in range(3):
        x += np.rint(np.linalg.lstsq(A.astype(float), (b - A @ x).astype(float), rcond=None)[0]).astype(np.int64)
    return x


def switched(C, pts):
    """The values m, from points of the masks for each prime."""
    return crt([(at(C["slots"], x, p).T.ravel()[C["where"]] + C["sums"]["m", i]) % p for i, (x, p) in enumerate(zip(pts, PS))])


def signs(W, C, **k):
    for a in C.get("live", ()):
        W.sign(C, (a,), **k)
    return W.rejected()


def error(W, kind, K, one=False):
    idx, sizes = places(kind, K)
    x = np.zeros(sum(sizes), np.int64)
    x[idx[:1 if one else K, 0]] = UNIT
    return x


def false_link(W, seed, how):
    """A corrupt rounder moves the window by one nat."""
    kind, T, N = (("helped", 3, 5), ("helped", 3, 5), ("plain", 5, 5))[seed] if how == "cap" else (KINDS + (("helped", 2, 5),))[seed]
    W.start(kind, T, N, (2, 3) if how == "cap" else (2,))
    K = 1 if how == "cap" else 4
    e = obj(error(W, kind, K)) * M // P
    W.p[2].evil["error"] = e
    hit = lambda B, l, t: B["chi"][l][t] @ np.array(e[sum(B["sizes"][:l]):][:B["sizes"][l]], np.int64)
    if how == "cap":
        for j in (2, 3):
            W.p[j].evil["refuse"] = lambda B, no, j=j: np.stack([(x := hit(B, l, slice(None)) != 0) & (x.cumsum() % 2 == j % 2) & (x.cumsum() <= 2 * R0) for l in range(len(B["sizes"]))]).astype(np.int64)
    if how == "fit":
        weight = lambda B, p: inv(basis(B["slots"], B["who"], p)[:, 1].sum(), p)
        W.p[2].evil["link"] = lambda B, x: {(i, l): y if i == "P" else (y - P % PS[i] * (hit(B, l, B["open"][l]) % PS[i]) * weight(B, PS[i])) % PS[i] for (i, l), y in x.items()}
    for _ in range(8 if how == "cap" else 1):
        C = W.prepare(K, told=dict(bound=[P * M] * 2) if how == "told" else None)
        if signs(W, C) or "cap over all" in {r for _, _, r in W.refused}:
            break
    return W.rejected()


def false_sums(W, seed, how):
    """The coordinator reports other sums in P4, which move the window by one nat."""
    kind, T, N = ("any", 3, 4) if how == "subset" else KINDS[seed]
    bad = 4 if how == "subset" else 2
    W.start(kind, T, N, (bad,), early=kind == "helped" or seed != 2 or how == "subset")
    delta, got = np.r_[error(W, kind, 4), 0], {}
    moved = lambda g: int(powers(g, len(delta) - 1) @ obj(delta[:-1]) % P)

    def sums(j, m):
        C = last(W)
        if how in ("first", "subset") and not got:
            got[1] = W.p[1].gamma(bid=C["bid"], sums=None if how == "first" else m["sums"])
            got[1] and got.update(g=int(at([0], {1: got[1]["entry"], bad: W.state(C, bad)["gamma"][:1]}, P)[0][0]))
        return None if how == "subset" and j == 1 else dict(sums=(m["sums"] + delta - np.r_[0 * delta[1:], moved(got["g"]) if "g" in got else 0]) % P)

    def check(j, m):
        g = int(at([0], m["entries"], P)[0][0])
        got["shift"] = moved(g)
        if how == "fit":
            W.p[bad].evil["agree"] = moved(g) * inv(weigh(bad, last(W)["holders"], P), P) % P
        return m
    opened = lambda j, m: m | dict(entries={l: (x + got["shift"]) % P for l, x in m["entries"].items()}) if how == "lists" else m
    C = W.prepare(lie=dict(gamma=sums, check=check, opened=opened))
    return signs(W, C, **(dict(S=(2, 3, 4)) if how == "subset" else {}))


def stalls(W, seed, how):
    """Nobody cheats, and the batch or its first list fails."""
    kind, T, N = dict(last=("helped", 3, 7), weights=("helped", 2, 5)).get(how) or (("helped", 2, 5) if how == "factor" and seed == 1 else KINDS[seed])
    C = W.start(kind, T, N, ()).prepare(1, S=(5, 6, 7) if how == "last" else None)
    return not C["ready"] or not W.two(W.one(C, (0,)))


def read(W, seed, how):
    """Points of the masks at honest parties show, and with the opened D the statistic values. A second H3 at the helper counts if other bytes come back."""
    T, N, bad = dict(g=(3, 5, (2, 3)), one=(2, 3, (1,)), slots=(2, 5, (2,)), pad=(2, 5, (2,))).get(how, (2, 3, (2,)))
    W.start("helped", T, N, bad)
    dealt = {}
    for j in bad:
        W.p[j].evil["lanes"] = lambda B, i, x, j=j: dealt.setdefault((j, i), {l: np.r_[j + 1, j + 2, y[2:]] if how == "lane" else np.r_[j + 1, y[1:]] for l, y in x.items()} if how in ("g", "one", "lane") else x)
    make = lambda: W.prepare(1, upto="opened", told=dict(slots=(2, 6)) if how == "slots" else None, S=(2,) if how == "short" else None, lie=dict(hand=lambda j, m: dict(S=(2,))) if how == "named" else {})
    C = make()
    if C["stop"] != "upto":
        return False
    own, x = [{j: W.state(C, j)["rho"][i] for j in bad} for i in range(7)], C["hand"][N]["x"]
    if how == "slots":
        m = crt([(np.repeat(own[i][2], 2)[C["where"]] + C["sums"]["m", i]) % p for i, p in enumerate(PS)])
        return W.near(C, m[C["where"] % 2 == 0], C["where"] % 2 == 0)
    if how == "pad":
        both = np.r_[0:256, 257:383]
        for i, p in enumerate(PS):
            for h in (4, 5):
                y, L = C["fit"][h]["x"]["m", i][both].reshape(-1, 2), basis(C["slots"], C["who"], p)[:, h - 1]
                own[i][h] = np.zeros_like(own[i][2])
                own[i][h][C["where"][both][::2] // 2] = (y[:, 0] - y[:, 1]) * inv(L[1] - L[0], p) % p
        return W.near(C, switched(C, own)[both], both)
    if how == "numbers":
        d = [at([0], {2: own[i][2][:127] - own[i][2][257:], 3: x[i][0][:127] - x[i][0][257:]}, p)[0] + C["sums"]["m", i][:127] - C["sums"]["m", i][257:] for i, p in enumerate(PS)]
        return W.near(C, crt(d), slice(127), (obj(C["said"][257:384]), obj(C["engine"].V[257:])))
    if how == "digest":
        D = make()
        d = [at([0], {2: own[i][2] - W.state(D, 2)["rho"][i], 3: x[i][0] - D["hand"][3]["x"][i][0]}, p)[0] + C["sums"]["m", i] - D["sums"]["m", i] for i, p in enumerate(PS)]
        return W.near(C, crt(d), slice(None), (obj(D["said"][:-1]), obj(D["engine"].V)))
    if how == "again":
        y = W.p[3].hand(bid=C["bid"])
        assert y or not W.drop
        return bool(y) and not same(x, y["x"])
    for i, p in enumerate(PS):
        strip = prf(W, W.p[2].store["pair"][3], W.state(C, 2), p, C["names"][0]) if how in ("named", "short") else 0
        own[i][N] = dict(g=x[i][1 + 2 * LN if how == "g" else 0] - x[i][1 + LN], one=x[i][1] - x[i][0], lane=x[i][2 + LN] - x[i][1 + LN]).get(how, x[i][0] + strip) % p
    return W.near(C, switched(C, own))


def alone(W, seed):
    """3 of 5 with the one signer 3, whose weight at 0 beside parties 1 and 2 is 1. These corrupt helpers round their part of each mask into the sums, and the link passes."""
    W.start("helped", 3, 5, (1, 2))
    part = lambda C, k: (3 * obj(W.state(C, 1)[k]) - 3 * obj(W.state(C, 2)[k])) % P

    def summed(j, m):
        C = last(W)
        if j == 1:
            C["sums"] |= {("m", i): np.array((C["sums"]["m", i] + part(C, "mask") * M // P) % p, np.int64) for i, p in enumerate(PS)} | dict(P=np.array((C["sums"]["P"] - part(C, "ymask")) % P, np.int64))
        return m | dict(sums=C["sums"])
    C = W.prepare(8, S=(3,), lie=dict(summed=summed))
    for a in range(4 if C["ready"] else 0):
        end = W.sign(C, (a,))
        W.sign(C, (a,))
        if end:
            c = end["x"]["pick"][3]
            z = at([0], end["pts"] | {j: (W.state(C, j)["hat"][a] + times(c, W.p[j].store["s1"])) % Q for j in (1, 2)}, Q)[0]
            W.released += [(C["bid"], a, C["engine"].passes(a, c))] * np.array_equal(z, (C["engine"].hat[a, :1280] + times(c, KEY.s[:1280])) % Q)
    assert W.seen or not W.drop
    return W.rejected() or W.twice()


def top(W, seed):
    """With a mask of low degree the lists of the link show the top coefficient of each polynomial of masks."""
    C = W.start("helped", 2, 5).prepare(1, upto="opened")
    B, out = W.state(C, 2), []
    for i, p in enumerate(PS):
        lead = lambda xs: np.array([inv(math.prod(x - y for y in xs if y != x), p) for x in xs])
        c = np.pad(B["chi"][0][B["open"][0]], ((0, 0), (0, 1))).reshape(-1, 129, 2)
        t = solve((c[:, :, 1] - c[:, :, 0]) * (P % p) * inv(6, p), lead((1, 2, 3, 4)) @ np.array([C["link"][j]["entry"][i, 0] for j in (1, 2, 3, 4)]), p)
        if t is None:
            return False
        D = C["sums"]["m", i][:256].reshape(-1, 2)
        out.append((3 * B["rho"][i][:128] + 24 * t[:128] + D[:, 1] + 2 * D[:, 0]) % p)
    return W.near(C, crt(out), np.arange(1, 256, 2), (-2 * obj(C["said"][:256:2]), -2 * obj(C["engine"].V[:256:2])))


def exact(W, seed, how):
    """The masks y of the honest rounder drop out of the link, which gives its rounding errors, and then the masks modulo P."""
    kind = "helped" if how != "seed" else "plain"
    C = W.start(kind, 3 - (kind == "helped"), 3).prepare(1, upto="opened")
    B = W.state(C, 2)
    if how == "lanes":
        key = W.p[2].key({k: B[k] for k in ("rid",)}, 1)
        return all(np.array_equal(gen(key, B["rid"], ("lanes", p)).integers(0, p, LN + NF[i])[:LN], W.p[1].batches[C["bid"]]["D"][i]) for i, p in enumerate(PS))
    Z = [dict(zip(t, z)) for t, z in zip(B["open"], W.p[2].lifts(B, {j: x["entry"] for j, x in C["link"].items()}))]
    if how == "seed":
        y = gen(W.p[2].key({k: B[k] for k in ("rid",)}, 1), B["rid"], ("offsets", 0)).integers(-B["links"][0]["W"], B["links"][0]["W"] + 1, R)
        A, b = B["chi"][0][B["open"][0]], np.array([Z[0][t] - int(y[t]) - int(B["y"][0][t]) for t in B["open"][0]], np.int64)
    else:
        t = np.intersect1d(*B["open"])
        y = lift((C["sums"]["P"][0] - C["sums"]["P"][1]) % P, crt([C["sums"]["y", i][0] - C["sums"]["y", i][1] for i in range(7)]))
        if np.abs(y).max() > 2**60:
            return False
        A, b = np.c_[B["chi"][0][t], -B["chi"][1][t]], np.array([Z[0][k] - Z[1][k] - y[k] for k in t], np.int64)
    return np.array_equal((obj(C["said"][:-1]) - obj(whole(A, b)) * inv(M, P)) % P, C["engine"].V)


def outer(W, seed, named=False, early=False):
    """3 of 7 after the commit point, by the setting or by the form that the task names: the two helpers that test no tags take a false coin. With early the same lie comes before the commit point, and needs D to open."""
    W.start("helped", 3, 7, (2, 3), early=named)
    C = W.prepare(1, form=W.form | dict(early=early), upto="opened" if early else "link", lie=dict(refuse=lambda j, m: m | dict(entries={l: (x + 1) % P for l, x in m["entries"].items()}) if j > 5 else m))
    if C["stop"] != "upto":
        return False
    B, pts = W.state(C, 2), [{j: W.state(C, j)["rho"][i] for j in (2, 3)} for i in range(7)]
    coin = H("coin", (at([0], {j: x["entry"] for j, x in C["coin 1"].items()}, P) + 1) % P, H(B["base"], "summed", dict.fromkeys(C["who"])))
    other = B | dict(chi=[chi(H(coin, l), x["n"], x["cap"]) for l, x in enumerate(B["links"])])
    for i, p in enumerate(PS):
        for h in (6, 7):
            part = [solve(W.p[2].term(other, i, l, h) - W.p[2].term(B, i, l, h), C["link"][h]["entry"][i, l] - at([h], {j: C["link"][j]["entry"][i, l] for j in C["holders"]}, p)[0], p) for l in (0, 1)]
            if any(x is None for x in part):
                return False
            pts[i][h] = np.concatenate(part)
    return W.near(C, switched(C, pts))


def repeated(W, seed):
    """Two batches that deal after the commit point."""
    W.start(*KINDS[1 + seed], early=False)
    C, D = W.prepare(1, upto="summed"), W.prepare(1, upto="summed")
    return W.near(C, crt([C["sums"]["m", i] - D["sums"]["m", i] for i in range(7)]), slice(None), (obj(D["said"][:-1]), obj(D["engine"].V)))


def single(W, seed):
    """Two batches after the commit point, beside a corrupt party c that does not round. The messages of the two honest rounders and the points of c give a sum on their rounding errors."""
    kind, T, c = (("any", 3, 4), ("plain", 3, 3))[seed]
    W.start(kind, T, c, (c,), early=False)
    C, D = W.prepare(1, upto="summed"), W.prepare(1, upto="summed")
    a, b = c - 2, 2 * c - 2
    seen = lambda C, B: crt([(a * C["fit"][1]["x"]["m", i] + b * C["fit"][2]["x"]["m", i] - 2 * B["rho"][i]) % p for i, p in enumerate(PS)]) * P + 2 * M * obj(B["mask"])
    true = lambda C: a * obj(W.p[1].batches[C["bid"]]["e"]) + b * obj(W.p[2].batches[C["bid"]]["e"])
    return np.array_equal(mid(seen(C, W.state(C, c)) - seen(D, W.state(D, c)), P * M), true(C) - true(D))


def roundings(W, seed):
    """Any 3 of 4 after the commit point: parties 1 and 3 are each told that they round beside party 2."""
    C = W.start("any", 3, 4, early=False).prepare(upto="fit", told=lambda j: dict(rounders=(2, 3) if j == 3 else (1, 2)))
    if C["stop"] != "upto" or not C["fit"][3]["x"]:
        return False
    B, me = W.state(C, 2), W.p[2]
    pad = lambda l, m, label: me.pad(lambda x: me.key(B, x, "pads"), (2, l), m, B["n"], label)
    d = crt([(C["fit"][1]["x"]["m", i] - C["fit"][3]["x"]["m", i] + pad(1, p, "masks") - pad(3, p, "masks") + (weigh(2, (2, 3), p) - weigh(2, (1, 2), p)) * B["rho"][i]) % p for i, p in enumerate(PS)])
    gap = obj((mulp(B["mask"], weigh(2, (2, 3), P) - weigh(2, (1, 2), P)) + pad(3, P, "switch") - pad(1, P, "switch")) % P) * M
    j, x = mid(d - gap // P, M), W.p[1].batches[C["bid"]]["a"] * M % P
    sure = (j == 2) | (j == -1)
    sure[C["idx"][:, 0]] = False
    return sure.sum() > 50 and ((x < gap % P) == (j == 2))[sure].all()


def slot(W, seed, how, **form):
    """2 of 5: a corrupt signer deals a lane with 0 and 1 in its slots, and reads the part of v in one slot. With an aim it draws the first coin before it deals, and lists the point that gives this coin."""
    W.start("helped", 2, 5, **form)
    got, aim = {}, W.rng.integers(0, P, (1, 5)) if how in ("aimed", "two holders") else None

    def lanes_(B, i, x):
        p = PS[i]
        coef = gen(got["coin"], p, "lanes").integers(0, p, (NF[i], 2 * LN))[:, LN] if got.get("coin") else np.zeros(NF[i], np.int64)
        return {l: np.r_[l * inv(6, p), y[1:LN], y[LN:] - coef * l * inv(6, p)] % p for l, y in x.items()}

    def early(j, m):
        C = last(W)
        if how == "early" and not got:
            got["lists"] = {l: W.p[l].coin(bid=C["bid"], which=0, entries={}, tags={}) for l in C["holders"]}
            if None not in got["lists"].values():
                C["early coin"] = got["lists"]
                got["coin"] = H("coin", at([0], {l: x["entry"] for l, x in got["lists"].items()}, P), W.state(C, 2)["th"])
        if aim is not None:
            got["coin"] = H("coin", aim, H(C["rid"], "held", dict.fromkeys(C["who"])))
        return m

    def listed(j, m):
        C = last(W)
        if aim is not None and "point" not in got:
            rest = sum(mulp(y, weigh(l, C["holders"], P)) for l, y in m["entries"].items() if l != 2)
            got["point"] = mulp((aim[0] - rest) % P, inv(weigh(2, C["holders"], P), P))
            got["tags"] = {l: W.p[2].tag(l, W.state(C, 2), "coin", 2, l, H(got["point"])) for l in C["holders"] if l != 2}
        return m if aim is None else m | dict(entries=m["entries"] | {2: got["point"]}, tags=m["tags"] | {2: got["tags"].get(j)})

    def reply(L):
        """On two holders the sum for signer 1 is its key times its own point of the coin, plus a known term."""
        B = W.state(L["C"], 2)
        own = B["kappa"][L["coin"]]
        point = mulp((L["kappa"][0] + own) % P, inv(2, P))
        return point[None], L["mac"] | {1: (L["mac"][1] - fmul(((point - own) % P).reshape(3, 5), B["keys"][1][1]).ravel()) % P}
    W.p[2].evil["lanes"] = lanes_
    level = lambda j, m: m | dict(entries={l: {k: 0 * y if k[0] == "lane" else y for k, y in x.items()} for l, x in m["entries"].items()}) if how == "lists" else m
    two = how == "two holders"
    return part(W, W.prepare(1, count=2 if two else None, lie=dict(deal=early, fit=listed, summed=level)), reply if two else lambda L: ())


def part(W, C, reply=lambda L: ()):
    """Lane 0 of signer 2 gives the part of v in slot 1."""
    L = C["ready"] and W.one(C, (0,))
    L = L and W.two(L, *reply(L))
    if not L:
        return False
    B, (v, labels, _), w, k = W.state(C, 2), W.read(L, 0, {}), weights(L["chain"][0]), C["idx"][0]
    F, one = (2 * (obj(w) @ B["phi"][k]) + P) // (2 * P), C["where"][k] % 2
    got = crt([(labels[2][i][0] - B["seeds"][0]["K"][i][0] - B["D"][i][0] * (B["pub"][i][k] @ w + F) + B["pub"][i][k] @ (w * one)) % p for i, p in enumerate(PS)])
    return abs(mid(int(got) * P // M - obj(C["engine"].V[k]) @ obj(w * one), P)) < 2**20


def bent(W, seed):
    """2 of 7: signer 2 moves the point that it deals to signer 1 on each polynomial of masks, and fits its switch and its lists of the link to the moved points.
    The label of signer 1 then belongs to a false value u, whose row opens."""
    W.start("helped", 2, 7)
    rest = (1, 3, 4, 5, 6, 7)
    off = lambda C, p: np.array([pow(2, t % 6, p) for t in range(sum(C["polys"]))])                     # the error in the points of signer 1
    wide = lambda C, p: basis(C["slots"], C["who"], p)[:, 0]                                            # its weights in the switch and in H3
    link = lambda C, p: basis(C["slots"], rest, p)[:, 0].sum() * basis((1,), C["slots"], p)[0] % p      # and in the link

    def dealt(j, m):
        C = last(W)
        W.p[2].evil["error"] = crt([spread(C, off(C, p), (wide(C, p) - link(C, p)) % p, p) for p in PS])
        return m

    def fitted(B, x):
        cut = np.cumsum([0] + B["polys"])
        return {(i, l): y if i == "P" else (y + int(basis((2,), rest, PS[i])[0][0]) * (W.p[2].term(B, i, l, 1) @ off(B, PS[i])[cut[l]:cut[l + 1]] % PS[i])) % PS[i] for (i, l), y in x.items()}
    W.p[2].evil.update(bend={("mask", 1): 1}, link=fitted)
    C = W.prepare(8, lie=dict(deal=dealt))
    for a in C.get("live", ()):
        L, B, Z = W.two(W.one(C, (a,))), W.state(C, 2), lambda l: math.prod(l - z for z in C["slots"])
        (v, labels, body), x, ident, made = W.read(L, 0, {}), L["chain"][0], (C["rid"], a), C["made"][a]
        t = [int(spread(C, off(C, p), wide(C, p), p)[C["idx"][a]] @ weights(x) % p) * Z(1) * inv(Z(2), p) % p for p in PS]
        u = int(crt([v - y for y in t]))
        d = u * G // M
        top = {1: walk((ident, 1), made["table"][1], u, (labels[1] - np.array([y * B["lane"][i][1][:LN] for i, y in enumerate(t)])) % PV), 2: B["seeds"][a]["top"][d]}
        shown = {g: (made["rows"][g][d] - sum(cover((ident, h), d, g, top[h]) for h in top)) % P for g in top}
        z = at([0], {g: (body[g] - short(1280, Q, "z", L["dg2"], a, shown[g])) % Q for g in top}, Q)[0]
        W.released += [(C["bid"], a, C["engine"].passes(a, x["pick"][3]))] * np.array_equal(z, (C["engine"].hat[a, :1280] + times(x["pick"][3], KEY.s[:1280])) % Q)
    return W.rejected()


def wiped(W, seed):
    """2 of 3: honest signer 1 runs H3 again on a ready batch, which takes the sums of the coordinator out of its shares. The coordinator adds them to v and to the label, and the row opens."""
    C = W.start("helped", 2, 3).prepare(8)
    for a in C["live"] if W.p[1].hand(bid=C["bid"]) else ():
        L, B = W.two(W.one(C, (a,))), W.state(C, 2)
        (v, labels, body), x, ident, made = W.read(L, 0, {}), L["chain"][0], (C["rid"], a), C["made"][a]
        h = np.array([y[:1 + LN, C["idx"][a]] @ weights(x) for y in C["h3"]]) % PV
        u = int(crt([v + int(y) for y in h[:, 0]]))
        d = u * G // M
        top = {1: walk((ident, 1), made["table"][1], u, (labels[1] + h[:, 1:]) % PV), 2: B["seeds"][a]["top"][d]}
        shown = {1: (made["rows"][1][d] - sum(cover((ident, g), d, 1, top[g]) for g in top)) % P, 2: B["seeds"][a]["s1"]}
        z = at([0], {g: (body[g] - short(1280, Q, "z", L["dg2"], a, shown[g])) % Q for g in top}, Q)[0]
        W.released += [(C["bid"], a, C["engine"].passes(a, x["pick"][3]))] * np.array_equal(z, (C["engine"].hat[a, :1280] + times(x["pick"][3], KEY.s[:1280])) % Q)
    assert W.released or not W.drop
    return W.rejected()


def shifted(W, seed, sign):
    """Nobody is corrupt. The labels belong to v plus or less the public part of o, and the coordinator walks all tables at this value."""
    C = W.start("helped", 2, (3, 5)[seed], ()).prepare(8)
    pub = public(C, C["said"][:-1])[0]
    for a in C["live"]:
        L = W.two(W.one(C, (a,)))
        (v, labels, body), x, ident, made = W.read(L, 0, {}), L["chain"][0], (C["rid"], a), C["made"][a]
        u = int(crt([v + sign * int(y[C["idx"][a]] @ weights(x)) for y in pub]))
        d, top = u * G // M, {g: walk((ident, g), made["table"][g], u, labels[g]) for g in C["S"]}
        shown = {g: (made["rows"][g][d] - sum(cover((ident, h), d, g, top[h]) for h in top)) % P for g in top}
        z = at([0], {g: (body[g] - short(1280, Q, "z", L["dg2"], a, shown[g])) % Q for g in top}, Q)[0]
        W.released += [(C["bid"], a, C["engine"].passes(a, x["pick"][3]))] * np.array_equal(z, (C["engine"].hat[a, :1280] + times(x["pick"][3], KEY.s[:1280])) % Q)
    return W.rejected()


def cells(W, seed, to=(1,), **form):
    """Speaker 2 deals its keys of P5 again, and the two sets of rows give the bits b_d. They leave one or two cells of r for each attempt, before any request.
    If party 1 alone takes the dealing, its pads must repeat. If parties 1 and 3 take it, only the pads with party 2 stay in their sums."""
    C = W.start(*KINDS[2 * seed], **form).prepare(4)
    B = W.state(C, 2)
    W.p[2].evil["again"] = "again"
    new = W.p[2].keys(bid=C["bid"])
    reply = W.dealt(C, C["keys"] | {2: new})
    y = {j: W.p[j].rows(bid=C["bid"], **reply(j)) for j in to}
    if None in y.values():
        return False
    key, A, found = lambda x, j: W.p[2].mask(B, 2, j, x["points"][j][0], -1)[0][0], admitted(B["emax"]), []
    gap, digest = {j: int(key(new, j)) - int(key(C["keys"][2], j)) for j in (1, 3)}, H(B["th"], "P5", *[reply(1).get("parts")] * bool(C["private"]))
    for a in C["live"]:
        row = lambda x, j: x["made"][a][(CUT + 4) * (j in C["Sp"]):].reshape(-1, G, 2)[C["Sp"].index(2)][:, 0]
        pad = lambda bd: W.p[2].pad(W.p[2].store["pair"].get, C["holders"], P, (G, 2), "rows", (bd,), a, 2)[:, 0]
        own, moved = np.array(A @ obj(B["bits"][a]) % P, np.int64), sum(row(y[j], j) - row(C["rows"][j], j) for j in to) % P
        if to == (1,):
            bits = at([0], {1: mulp(moved, inv(gap[1] * weigh(1, C["holders"], P) % P, P)), 2: own}, P)[0]
        else:
            zero, two = at([0, 2], {j: [x % P] for j, x in gap.items()}, P)[:, 0]
            bits = mulp((moved + pad(digest) - pad(C["bd"]) + mulp(own, int(two) * weigh(2, C["holders"], P) % P)) % P, inv(zero, P))
        left = np.flatnonzero((A == bits[:, None]).all(0))
        found.append(len(left) <= 2 and C["engine"].bits[a].argmax() in left)
    return all(found)


def left_out(W, seed):
    """Any 3 of 4: the dealing of P5 from party 1 reaches nobody, or all but party 3. Two sets, with and without party 1, are then asked on each attempt."""
    cut = lambda j, m: dict(points={g: x for g, x in m["points"].items() if g != 1 or seed and j != 3})
    C = W.start("any", 3, 4).prepare(8, lie=dict(rows=cut))
    for a, S in enumerate(((1, 2, 3), (1, 2, 4)) * 2 if C["ready"] else ()):
        [W.sign(C, (a,), S=x) for x in (S, (2, 3, 4))[::1 if a < 2 else -1]]
    assert W.seen or not W.drop
    return W.rejected() or W.twice()


def bare(x): return {k: bare(y) for k, y in x.items() if k not in ("tag", "tags")} if isinstance(x, dict) else x


def judge(W, seed, cheat=True):
    """End after P2, and the replay. Gives the parties that it names."""
    W.start(*(KINDS + (("helped", 2, 5), ("helped", 3, 7)))[seed], bad=(2,) if cheat else ())
    W.p[2].evil["error"] = int(cheat)
    return replay(W, W.prepare(1, upto="fit"))


def replay(W, C):
    shown, named = {j: W.p[j].end(bid=C["bid"]) for j in C["who"]}, set()
    for j, x in shown.items():
        s = Signer(W, j, True, W.p[j].store | dict(nonces=set(), pair=dict.fromkeys(C["who"], b"")))
        tape = iter([C["task"][j]["nonce"], b"", x["early"]])
        s.fresh, s.key, s.setting = lambda: next(tape, b"other"), lambda B, l, use=0: x["keys"][l], W.form
        again = [(getattr(s, what)(bid=C["bid"], **m), out) for l, what, m, out in C["sent"] if l == j]
        named |= {j} if any(not same(bare(a), bare(b)) for a, b in again) else set()
    return named


def coins(W, seed, how):
    """A coin of a list shows before its round 1."""
    T, N, bad = (3, 5, (2, 3)) if how == "g" else (2, 3, (2,))
    C = W.start("helped", T, N, bad).prepare(2)
    B, h, x = W.state(C, 2), N, C["rows"][N]["x"]
    dealt = lambda g, out: W.p[g].mask(W.state(C, g), g, h, out["points"][h][0], -1)[1]
    own = {j: W.state(C, j)["kappa"][1] for j in bad}
    if how == "coin":
        k0 = at([h], {0: W.one(C, (0,))["kappa"][0], 2: B["kappa"][0]}, P)[0]
        point = x["coin"][1] - x["coin"][0] + k0
    else:
        if how == "g":
            d, y = dealt(2, C["keys"][2]) - dealt(3, C["keys"][3]), x[2][1] - x[3][1]
        else:
            W.p[2].evil["again"] = "again"
            new = W.p[2].keys(bid=C["bid"])
            y = W.p[h].rows(bid=C["bid"], points={1: C["keys"][1]["points"][h], 2: new["points"][h]})
            if not (y and y["x"]):
                return False
            d, y = dealt(2, C["keys"][2]) - dealt(2, new), x[2][1] - y["x"][2][1]
        e, r = P**5 - 2, np.array([1, 0, 0, 0, 0])
        while e:
            r, d, e = fmul(r, d % P) if e & 1 else r, fmul(d % P, d % P), e >> 1
        point = fmul(y.reshape(3, 5) % P, r).ravel()
    return np.array_equal(at([0], own | {h: point % P}, P)[0], C["engine"].all["kappa"][0][1])


def resent(W, seed):
    """The helper is asked for the hand-off of H5 again, on the same dealings. The play works if other bytes come back."""
    C = W.start("helped", 2, 3).prepare(2)
    y = W.p[3].rows(bid=C["bid"], points={g: C["keys"][g]["points"][3] for g in (1, 2)})
    assert y or "helper erases" not in W.drop
    return bool(y) and not same(y["x"], C["rows"][3]["x"])


def untagged(W, seed):
    """The coordinator moves the points that the honest signer deals to the helper, and offers a false coin."""
    lie = dict(rows=lambda j, m: dict(points=m["points"] | {1: ([(x + 1) % P for x in m["points"][1][0]], m["points"][1][1])}) if j == 3 else m)
    C = W.start("helped", 2, 3).prepare(1, lie=lie)
    L = C["ready"] and W.one(C, (0,))
    return bool(L and W.two(L, (L["kappa"] + 1) % P, {j: (x + 1) % P for j, x in L["mac"].items()}))


def fewer(W, seed):
    C = W.start("any", 3, 4).prepare(2, who=(1, 2, 3))
    return C["ready"] and (W.sign(C, (0,)), W.sign(C, (0,)), W.twice())[2]


on = lambda f, *a, n=2: [lambda W, s=s: f(W, s, *a) for s in range(n)]
THREE = ("one dealing of P5", "H5 once", "helper erases")
TABLE = (("early with helpers", "A, with helpers the link runs before the commit point: the statistic values", on(outer, n=1)),
         ("form of the task", "A, the form in the task equals the setting: the same", on(outer, True, n=1)),
         ("seed of its own", "A, the early seed is no run key: Delta, or the statistic values", on(exact, "lanes", n=1) + on(exact, "seed", n=1)),
         ("draws in the replay", "A, draws come from the early seed: an honest rounder is named", on(lambda W, s: bool(judge(W, s) - {2}), n=3)),
         ("holders hold the signers", "A, holders are the signers and the least others: an honest batch fails", on(stalls, "last", n=1)),
         ("rounders, copies in the hash of the task", "A, rounders are formed and the task is hashed whole: a bit on more than 50 masks", on(roundings)), ("slots", "A, slots are formed: half of the statistic values", on(read, "slots")),
         ("bounds", "A, bounds are formed: a rejected response", on(false_link, "told", n=3)),
         ("degree of the link's mask", "A, the degree of the mask of the link: sums of two statistic values", on(top)),
         ("late streams read the digest", "A, late streams read the digest: differences of the statistic values of two batches", on(repeated)),
         ("late pads read the digest", "A, so do late pads: a sum on the rounding errors of two honest rounders, over two batches", on(single)),
         ("echo before the coin", "A, the echo before a coin: the part of v in one slot", on(slot, "early")), ("test of lanes", "A, the test of lanes: the same", on(slot, "late")),
         ("fit of a coin", "A, Fit on the first expanded coin: the same", on(slot, "aimed")), ("count of holders", "A, 2f + 1 holders: the same", on(slot, "two holders")),
         ("fit of masks", "A, the test of fit on masks: a rejected response", on(bent)),
         ("place for each slot", "A, a place in the pad for each slot: the statistic values", on(read, "pad")), ("masks for each link", "A, masks for each link: the statistic values", on(exact, "links")),
         ("cap over all", "A, the cap counts all rounders: a rejected response", on(false_link, "cap", n=3)), ("kept repetitions only", "A, refused repetitions stay shut: an honest batch fails", on(stalls, "kept", n=3)),
         ("fit of the link", "A, the lists of the link fit: a rejected response", on(false_link, "fit", n=4)), ("factor P", "A, the factor P: an honest batch fails", on(stalls, "factor", n=3)),
         ("bound of the link", "A, the bound of the link: a rejected response", on(false_link, "plain", n=3)),
         ("signers from the task", "A, H3 takes the signers from the task: the statistic values", on(read, "named")), ("H3 reads the digest", "A, its PRF reads the digest: differences over two batches", on(read, "digest")),
         ("numbers over the batch", "A, the number in the whole batch: differences of two statistic values", on(read, "numbers")), ("H3 names g", "A, g: the statistic values", on(read, "g")),
         ("H3 names the lane", "A, the lane: the same", on(read, "lane")), ("name of the lane of ones", "A, a name for the lane of ones: the same", on(read, "one")),
         ("public part once", "B, the public part joins once: a rejected response, with nobody corrupt", on(shifted, 1)), ("g adds the public part", "B, g adds its key times the public part: the same", on(shifted, -1)),
         ("public part in round 2, H3 once, erasure at H3", "A and B, the public part in round 2, one run of H3 and its erasure together: a rejected response", on(wiped)),
         ("gamma after the sums", "A, no point of gamma before the sums: a rejected response", on(false_sums, "first", n=3)), ("all holders, dealings from all N", "A, all holders list in P4 and all N deal in P5: the same", on(false_sums, "subset", n=3)),
         ("fit in P4", "A, Fit in P4: the same", on(false_sums, "fit", n=3)), ("agree", "A, Agree: the same", on(false_sums, "plain", n=3)), ("own in P4, auth in P4", "A, Own and Auth in P4 together: the same", on(false_sums, "lists", n=3)),
         ("one dealing of P5", "A, one dealing of P5: one or two cells of r for each attempt, before any request", on(cells)),
         (", ".join(THREE), "A, that rule, one hand-off of H5 and the erasure together: a coin ahead", on(coins, "again")), ("H5 names the coin", "A, its PRF names the coin: the same", on(coins, "coin")),
         ("H5 names g", "A, it names g: the same", on(coins, "g")), ("weights of H5", "A, weights over the holders: an honest list fails", on(stalls, "weights")))
IDLE = (("T signers", "the count of signers with helpers, on sets under T", on(read, "short", n=1) + on(alone, n=1)), ("all N", "all N as holders", on(fewer, n=1)),
        ("own in P4", "Own alone in P4", on(false_sums, "lists", n=1)), ("auth in P4", "Auth alone in P4", on(false_sums, "lists", n=1)),
        ("rounders", "formed rounders alone", on(roundings, n=1)), ("copies in the hash of the task", "the copies in the hash alone", on(roundings, n=1)),
        ("all holders", "all holders in P4 alone", on(false_sums, "subset", n=1)), ("dealings from all N", "dealings from all N alone", on(left_out)),
        ("H3 once, erasure at H3", "the single run of H3, also with no erasure", on(read, "again", n=1) + on(wiped)),
        ("public part in round 2", "the public part in round 2 alone", on(shifted, 1, n=1) + on(shifted, -1, n=1) + on(lambda W, s: signs(W, W.start("helped", 2, 3).prepare(8)), n=1)),
        ("H5 once, helper erases", "the single hand-off of H5, also with no erasure", on(resent, n=1)), ("tag of P5", "the tag of P5 alone", on(untagged, n=1))) + tuple(
            (", ".join(x for x in THREE if x != y), "two of the three rules on H5, for the coin, with '%s' kept" % y, on(coins, "again", n=1)) for y in THREE[1:])
HONEST = [lambda W, s=s: judge(W, s) == {2} and judge(W, s, False) == set() for s in range(3)]
