"""Plays for smoothed_inputs_toy.py on the steps of the secret rounding, on the engine on seeds with no ideal part, and on three steps of key generation."""
from _inputs_kit import xor
from _rounding_world import *

SLOTS = (0, Q - 1)
inv = lambda x: B.inv(x)
unpack = lambda x: np.unpackbits(np.ascontiguousarray(x).view(np.uint8), bitorder="little")[:6144]
assert (unpack(E.pack((np.arange(6144) % 3 % 2).astype(np.uint8))) == np.arange(6144) % 3 % 2).all()


def four(net, form_="coarse", T=2, C=(4,), **more): return World(net, describe(4, T, 1, form_, **dict(L=40) | more), C)
def eng(w, a, j): return w.p[j].batch[a.rid].eng
def false(w): return lambda a: any(x.step == "top" and (x.w1 != a.true[x.k]).any() for x in w.did("top"))


def bare(net, how):
    """The reply D shows the sum of the honest indices on an attempt that is then released."""
    code, N, f, C = {"twice": ((1, 1), 4, 1, (4,)), "code": ((1, 3, 2), 5, 2, (3, 5)), "first": ((1,), 4, 1, (4,))}[how]
    w = World(net, describe(N, f + 1, f, "coarse", code=code), C)
    S = (1,) + C
    a = w.kid and w.batch(w.request(S, 1, dict(dealers=(4, 4)) if how == "twice" else {}, **(dict(first=4) if how == "first" else {})))
    if not a or not w.opens(w.finish(a, 0, w.top(a, 0, w.agree(b"m")))):
        return False
    m, V = 1536 // max(code).bit_length(), a.roles["dealers"]
    own = lambda n: E.word(eng(w, a, V[n]).know(B, "src", ("a", n), 11 * m, V[n]).reshape(11, m))
    true = rows(sum(w.p[j].batch[a.rid].W.ravel() for j in w.all), 1536 // m)
    D = a.seen["D"].reshape(-1, m)
    if how == "code":      # the cheaters hold both seeds of supports, and the honest dealer cancels between the rows
        X0 = lambda t, j, U: E.word(eng(w, a, j).piece(U, B, "src", ("X0", t), 11 * m).reshape(11, m))
        return ((D[0] + own(0) + X0(0, 5, (3, 4)) - D[1] - own(2) - X0(1, 3, (4, 5)) - true[0] + true[1]) % 2**11 == 0).all()
    return ((D[0] + sum(own(n) for n in range(len(V))) - true[0]) % 2**11 == 0).all()


def fewer(net, how):
    """A set of holders prepares, and a role lies outside it. True if the honest sum of indices shows on a released attempt."""
    N, f, C, S, roles, more = (4, 1, (4,), (2, 4), {}, dict(first=1)) if how == "first" else (6, 2, (5, 6), (2, 5, 6), dict(dealers=(1, 6)), {})
    w = World(net, describe(N, f + 1, f, "coarse", few=N - 1), C)
    a = w.batch(w.request(S, 1, roles, makers=w.all[1:], **more))
    if not a or not w.opens(w.finish(a, 0, w.top(a, 0, w.agree(b"m")))):
        return False
    x = a.seen["D"] + E.word(eng(w, a, N).know(B, "src", ("a", f - 1), 11 * 1536, N).reshape(11, 1536))
    if how == "dealer":      # holder 1 subtracts nothing, and a cheater holds the seed of the support
        x = x + E.word(eng(w, a, 5).piece((1, 6), B, "src", ("X0", 0), 11 * 1536).reshape(11, 1536))
    return ((x - sum(w.p[j].batch[a.rid].W.ravel() for j in w.all[1:])) % 2**11 == 0).all()


def at_zero(fam, ring, points, x=0):
    """The value at x of the polynomial through these points."""
    parts = [ring.sc(E.weight(fam, x, j, tuple(points)), v) for j, v in points.items()]
    return np.bitwise_xor.reduce(parts) if fam == 0 else sum(parts) % Q


def tagged(net, how):
    """A false w1 passes the tags of all honest signers, who then answer on it."""
    two = how in ("target", "attempt", "dealt", "slope")
    w = four(net, "fine" if how == "arc" else "coarse", 3 if two else 2, lasting=how in ("attempt", "dealt", "slope"), code=(1, 1) if how == "arc" else (1,))
    S = (1, 2, 4) if two else (1, 4)
    a = w.batch(w.request(S, 2))
    if not a:
        return False
    Mp, out, c, lam = w.agree(b"m"), w.p[4].batch[a.rid].out, w.p[4], np.array([[2, 0, 0, 0, 0]], np.uint64)
    t = w.top(a, 0, Mp, **(dict(targets=list(S)) if how == "own" else {}))
    a.true, tau, L, more = {0: t.w1}, lambda v, k=0: a.seen["top", v][k:k + 1], lambda j: E.weight(0, 0, j, S), {}
    scale = lambda x, by: unpack(K2.mul(by, E.pack(x)))
    if how == "arc":
        more = dict(arc=out.arc[0] + 1)
    elif how == "bits":
        t.w = t.w.copy()      # a point x at place i packs as the bit 1 at place i + 64
        t.w[:64], t.w[64:128] = t.w[:64] ^ 2 * t.w[64:128], 0
    elif how == "plain":
        t.w = t.w ^ (np.arange(6144) == 5)
    elif how in ("dealt", "slope"):      # the cheater reads its points of the lasting keys as the keys, or takes off the slope that its own key shows
        flip, r = (np.arange(6144) == 5).astype(t.w.dtype), c.rec(w.kid)
        t.w, t.tag = t.w ^ flip, {v: x ^ K2.dot(r["kappa"][v] ^ (r["kappa"][4] ^ r["own kappa"]) * np.uint64(how == "slope"), E.pack(flip)) for v, x in t.tag.items()}
    elif how == "own":      # all shares of the mask show, so <kappa, w1> shows
        dot = tau(1) ^ t.tag[1] ^ t.sent[1]["tags"].get(1, 0 * tau(1))
        t.w, t.tag[1] = scale(t.w, lam), t.tag[1] ^ K2.mul(lam ^ E.ONE, dot)
    elif how == "target":      # the message toward the cheater shows the pad, and then the share of the mask of the other honest signer
        mu4 = at_zero(0, K2, {0: t.tag[4] ^ c.top_share(c.batch[a.rid], 0, 4), 4: out.top[4].mu[:1]}, 1), at_zero(0, K2, {0: t.tag[4] ^ c.top_share(c.batch[a.rid], 0, 4), 4: out.top[4].mu[:1]}, 2)
        for v, j in ((1, 2), (2, 1)):
            point = K2.sc(inv(L(j)), t.sent[j]["tags"][v] ^ t.sent[j]["tags"][4] ^ K2.sc(L(j), mu4[j - 1]))
            t.tag[v] = t.tag[v] ^ K2.mul(lam ^ E.ONE, tau(v) ^ at_zero(0, K2, {j: point, 4: out.top[v].mu[:1]}))
        t.w = scale(t.w, lam)
    else:      # two attempts under one pad show <kappa, w + w'> for a lasting key
        u = w.top(a, 1, Mp)
        for v, j in ((1, 2), (2, 1)):
            point = K2.sc(inv(L(j)), t.sent[j]["tags"][v] ^ u.sent[j]["tags"][v])
            t.tag[v] = t.tag[v] ^ K2.mul(lam, tau(v) ^ tau(v, 1) ^ at_zero(0, K2, {j: point, 4: out.top[v].mu[:1] ^ out.top[v].mu[1:]}))
        t.w = t.w ^ scale(t.w ^ u.w, lam)
    w.answer(a, 0, t, **more)
    return len(w.did("top")) == len(set(S) - w.C) and false(w)(a)


def short(net):
    """The window of the tags has 2f members, and the sum toward a cheater gives 11 exact equations in s2."""
    w = four(net, "fine")
    a = w.batch(w.request((1, 4), 1, {"low window": (1, 4)}))
    if not a:
        return False
    t = w.top(a, 0, w.agree(b"m"))
    sent = w.answer(a, 0, t)
    (psi, tag), r, b = w.low(a, sent), w.p[4].rec(w.kid), w.p[4].batch[a.rid]
    ch, L = ntt(w.did("top")[0].c), lambda j: E.weight(2, 0, j, (1, 4))
    at1 = lambda zero, four_: at_zero(2, F, {0: zero, 4: four_}, 1)
    K1 = at1(r["own K"], r["K"][4])      # the point of its tag key at the honest member
    got = a.seen["low", 4] + tag[4] + b.token[0].own - F.dot(F.sc(L(4), r["K"][4]), E.slots(b.out.x[0])) - F.dot(F.sc(L(1), K1), at1(E.slots(psi), E.slots(b.out.x[0])))
    by = (F.sc(L(1) * E.weight(2, 1, 0, (0, 4)) % Q, K1) - r["own K"]) % Q
    return by.any() and (got % Q == 16 * F.total(F.sc(ch, F.mul(by, E.slots(w.key.s2.ravel() % Q)))) % Q).all()


def lifts(w, a, k, z, w1):
    """The number of false lifts in a release."""
    v = (image(w.rec["A"], z) - times(w.did("release")[-1].c, w.rec["t"])) % Q
    X = (16 * v + 8 * G + centre((a.psi.reshape(6, 256) - 16 * v - 8 * G) % Q)) % (16 * Q)
    return int((X // Q != w1).sum())


def lowered(net, how):
    """Fine forms: a release that the true low part does not allow, a release with a false lift, or s2 from a release."""
    w = four(net, "fine")
    lo, hi = window(w.d)

    def long(psi, tag):
        """3,072 residues inside the window. The tag reads them with no transform and with its key twice, so two halves that sum to the transform of psi pass."""
        x = ntt(psi.reshape(6, 256)).T % Q
        half = np.where(((x - Q // 2) % Q < lo) | ((x - Q // 2) % Q >= hi), Q // 4, Q // 2)
        return dict(psi=np.concatenate([half, (x - half) % Q]).ravel())
    lie = {"tag": lambda psi, tag: dict(psi=np.clip(psi, lo, hi - 1)), "early": lambda psi, tag: dict(psi=psi, early=np.clip(psi, lo, hi - 1)), "range": lambda psi, tag: dict(psi=psi + Q * ((psi < lo) * 1 - (psi >= hi))),
           "long": long, "empty": lambda psi, tag: dict(psi=np.clip(psi, lo, hi - 1), tag=np.zeros((0, 11), np.int64))}.get(how)
    for n in range(8 if how == "places" else 3):
        a = w.batch(w.request((1, 4), 3, **(dict(row=dict(b=8)) if how == "places" else {})))
        for k in range(3):
            t = w.top(a, k, w.agree(b"%d %d" % (n, k)))
            if not t:
                break
            big = ball(mu_of(w.rec, form(b"", b"%d %d" % (n, k))), t.w1)[1] - 58000 * (np.arange(256) == 0)
            z = w.finish(a, k, t, lie, **(dict(c=big) if how == "challenge" else {}))
            if not w.opens(z):
                continue
            if how == "challenge":
                v = (image(w.rec["A"], z) - times(w.did("release")[-1].c, w.rec["t"])) % Q
                return (np.rint(centre(a.psi.reshape(6, 256) - 16 * v - 8 * G) / (16 * 58000)) == w.key.s2).all()
            if lifts(w, a, k, z, t.w1) if how == "places" else a.psi.min() < lo or a.psi.max() >= hi:
                return True
    return False


def points(net, how):
    """Packed Low among honest signers. Bare points under two challenges give points of s2, and two such points give s2."""
    w = World(net, describe(5, 3, 1, "packed"), (5,))
    a = w.batch(w.request((1, 2, 3), 2))
    out, r, got = w.p[5].batch[a.rid].out, w.p[5].rec(w.kid), {}
    for k, odd in enumerate((3, 1)):
        t = w.top(a, k, {j: w.agree(b"b" if how == "message" and j == odd else b"a") for j in a.S})
        if how == "top":
            t.w = {j: t.w ^ ((np.arange(6144) == 5) & (j == odd)) for j in a.S}
        sent = w.answer(a, k, t)
        if any(x is None for x in sent.values()):
            return False
        c = {j: w.p[j].did[-1].c for j in a.S}
        rest = [j for j in a.S if j != odd]
        at = {j: sent[j]["psi"] for j in rest} | {5: (out.xp[k] - 16 * intt(ntt(c[rest[0]]) * ntt(r["s2p"]) % Q)) % Q}
        gap = (sum(v * lagrange(at, j, Q, odd) % Q for j, v in at.items()) - sent[odd]["psi"]) % Q
        got[odd] = intt(ntt(gap) * E.powq(16 * ntt(c[odd] - c[rest[0]]) % Q, Q - 2) % Q)
    got[5] = r["s2p"]
    return (centre(np.concatenate([sum(v * lagrange(got, j, Q, s) % Q for j, v in got.items()) for s in SLOTS])) == w.key.s2).all()


def thin(net):
    """A dealer gives the packed form of s2 at a degree that is too low by one. The point of a cheater is then a known sum of the two slots."""
    w = World(net, describe(5, 3, 1, "packed"), (5,))
    return (centre(w.p[5].rec(w.kid)["s2p"]) == 6 * w.key.s2[:3] - 5 * w.key.s2[3:]).all()


def low_points(net):
    """A dealer gives the points of the engine at a degree under f. The point of a cheater is then s2."""
    w = four(net, "fine")
    return (centre(w.p[4].rec(w.kid)["s2"]) == w.key.s2).all()


def slot(net):
    """A slot of packed Low lies on the point of a cheater, who so holds three polynomials of s2."""
    w = World(net, describe(5, 3, 1, "packed", slots=(0, 5)), (5,))
    return w.kid is not None and (centre(w.p[5].rec(w.kid)["s2p"]) == w.key.s2[3:]).all()


def covering(net):
    """A model apart from the parties: five holders, f = 1, seeds for a family of three pairs, two slots. One packed Low shows the point of the holder beside the cheater."""
    rng, fam = net.rng, ((1, 2), (3, 4), (1, 5))
    net.met.add("covering degree")
    s2, part = rng.integers(-4, 5, (6, 256)), {U: rng.integers(0, Q, (2, 3, 256)) for U in fam}
    pts = share(rng, [s2[:3], s2[3:]], 2 + ("covering degree" not in net.drop), 5, Q, SLOTS)
    phi = lambda U, a, z: lagrange((a,) + U + tuple(x for x in SLOTS if x != a), a, Q, z)
    x = lambda j, of: sum(part[U][i] * phi(U, a, j) % Q for U in of if j not in U for i, a in enumerate(SLOTS)) % Q
    ch = ntt(M.sample_in_ball(rng.bytes(48)))
    psi = (x(4, fam) - 16 * intt(ch * ntt(pts[4]) % Q)) % Q
    point = intt(ntt((x(4, [U for U in fam if 3 not in U]) - psi) % Q) * E.powq(16 * ch % Q, Q - 2) % Q)
    wt = [lagrange((SLOTS[1], 3, 4), u, Q) for u in (SLOTS[1], 3, 4)]
    return ((s2[:3] - wt[0] * s2[3:] - wt[1] * pts[3] - wt[2] * point) % Q == 0).all()


def mixed(net):
    """Unpacked Low on two values of w1. The sum of Low and the sum toward the tag of a cheater mix two challenges with unequal weights, which gives 11 exact equations in s2."""
    w, S = four(net, "fine", 3), (1, 2, 4)
    a = w.batch(w.request(S, 1))
    t = w.top(a, 0, w.agree(b"m"))
    t.w = {j: t.w ^ ((np.arange(6144) == 5) & (j == 2)) for j in S}
    sent = w.answer(a, 0, t)
    if any(x is None for x in sent.values()):
        return False
    r, b = w.p[4].rec(w.kid), w.p[4].batch[a.rid]
    gap = ntt(w.p[2].did[-1].c - w.p[1].did[-1].c)      # both challenges are public
    low, all_, a0, a4 = E.weight(2, 0, 2, (1, 2)), E.weight(2, 0, 2, S), E.weight(2, 2, 0, (0, 4)), E.weight(2, 2, 4, (0, 4))
    dot, by = lambda y: F.total(F.sc(gap, y)), lambda y: F.mul(r["own K"], E.slots(y.ravel() % Q))
    got = a.seen["low", 4] + sent[1]["tags"][4] + sent[2]["tags"][4] + b.token[0].own - F.dot(r["own K"], E.slots((sent[1]["psi"] + sent[2]["psi"]) % Q))
    got = (got - 16 * ((low * a4 % Q * dot(by(r["s2"])) - all_ * a4 % Q * dot(r["sigma"][4])) % Q)) % Q
    true = 16 * a0 * (low - all_) % Q * dot(by(w.key.s2)) % Q
    return true.any() and (got == true).all()


def senders(net):
    """Low from one honest sender that stands twice, who so shows a bare point. True if a release follows that the true low part does not allow."""
    w = four(net, "fine")
    a, (lo, hi) = w.batch(w.request((1, 4), 3, dict(low=(1, 1)))), window(w.d)
    for k in range(3 if a else 0):
        t = w.top(a, k, w.agree(b"m"))
        if not t:
            break
        sent, r = w.answer(a, k, t), w.p[4].rec(w.kid)
        psi = at_zero(2, P, {1: sent[1]["psi"], 4: (w.p[4].batch[a.rid].out.x[k] - 16 * times(w.did("top")[-1].c, r["s2"]).ravel()) % Q})
        if isinstance(w.p[1].release(rid=a.rid, k=k, psi=np.clip(psi, lo, hi - 1), tag=sent[4]["tags"][1]), np.ndarray) and (psi.min() < lo or psi.max() >= hi):
            return True
    return False


def lows(net, how):
    """Low twice on one attempt, or a short window in the adder. True if two answers differ or a sum opens."""
    w = four(net, "fine", 3)
    a = w.batch(w.request((1, 2, 4), 1, {"add window": (1, 4)} if how == "add" else {}))
    if not a:
        return False
    t = w.top(a, 0, w.agree(b"m"))
    if how == "twice":
        x, y = (w.answer(a, 0, t)[1] for _ in range(2))
        return y is not None and (x["psi"] != y["psi"]).any()
    return w.opens(w.finish(a, 0, t))


class Seeds(Party):
    """Step 1 of key generation, on given pair keys."""

    def __init__(s, net, j, d, pairs, corrupt):
        super().__init__(net, j, corrupt)
        s.j, s.d, s.pairs, s.all, s.stage, s.stored = j, d, pairs, range(1, d["N"] + 1), None, None

    def pad(s, l, *label): return flow(32, s.pairs[min(l, s.j), max(l, s.j)], s.run, label)
    def maker(s, U): return min(set(s.all) - set(U))
    def mac(s, a, b): return s.pad(a + b - s.j, "echo", a, b, H([s.k[U] for U in s.sets if a not in U and b not in U]))

    def hello(s):
        s.nonce, s.stage = s.fresh(64), None
        return s.nonce

    @step("nonces", "f?")
    def start(s, nonces, f=None):
        s.need(run_nonce=len(nonces) == s.d["N"] and s.nonce is not None and nonces[s.j - 1] == s.nonce)
        s.nonce, s.stage = None, "named"
        f = s.d["f"] if "run f" not in s.net.drop or f is None else f
        s.net.met.add("run f")
        s.run, s.sets = H(s.d, nonces), list(combinations(s.all, f))
        s.k = {U: s.fresh() for U in s.sets if s.maker(U) == s.j}
        return {(U, l): xor(k, s.pad(l, "send", U, s.j, l)) for U, k in s.k.items() for l in s.all if l not in U and l != s.j}

    @step("parts")
    def take(s, parts):
        if s.stage is None or parts.keys() | {U for U in s.sets if s.maker(U) == s.j} != {U for U in s.sets if s.j not in U}:
            raise Refused("fields")
        s.need(one_take=s.stage == "named", maker=all(by == s.maker(U) != s.j for U, (by, _) in parts.items()))
        s.stage = "taken"
        s.k |= {U: xor(x, s.pad(by, "send", U, by, s.j)) for U, (by, x) in parts.items()}
        return {l: s.mac(s.j, l) for l in s.all if l != s.j}

    @step("macs")
    def store(s, macs):
        if s.stage != "taken":
            raise Refused("held")
        s.need(echo=macs == {l: s.mac(l, s.j) for l in s.all if l != s.j})
        s.stage, s.stored = "stored", dict(s.k)
        return True


def seeds(net, how=None):
    """A set-up among five with two cheaters. Gives the seeds of an honest run, or True if all honest parties store and the cheaters know all seeds or two copies differ."""
    d, C = describe(5, 3, 2, "coarse"), (1, 2)
    pairs = {x: net.rng.bytes(32) for x in combinations(range(1, 6), 2)}
    p = {j: Seeds(net, j, d, {x: k for x, k in pairs.items() if j in x}, j in C) for j in range(1, 6)}
    nonces = [x.hello() for x in p.values()]
    sent = {j: x.start(nonces=nonces, **(dict(f=1) if how == "f" else {})) for j, x in p.items()}
    if None in sent.values():
        return False
    parts = {l: {U: (j, x) for j, m in sent.items() for (U, to), x in m.items() if to == l} for l in p}
    if how == "maker":
        k = p[1].fresh()
        [parts[l].update({C: (1, xor(k, p[1].pad(l, "send", C, 1, l)))}) for l in (3, 4, 5)]
    if how == "echo":
        parts[3][2, 5] = (1, xor(parts[3][2, 5][1], bytes([1] * 32)))
    if how in ("twice", "again"):      # a cheater draws the seed of (2, 3), and gives its honest holders 4 and 5 two copies
        copy_ = {l: p[1].fresh() for l in (4, 5)}
        put = lambda l, x: parts[l] | {(2, 3): (1, xor(x, p[1].pad(l, "send", (2, 3), 1, l)))}
        parts |= {l: put(l, copy_[9 - l]) for l in copy_}
    macs = {j: x.take(parts=parts[j]) for j, x in p.items()}
    if None in macs.values():
        return False
    if how in ("twice", "again"):      # both take the other copy, in the same run or in a new one on the recorded nonces, and the recorded MACs then fit
        if how == "again" and None in [p[l].hello() and p[l].start(nonces=nonces) for l in copy_] or None in [p[l].take(parts=put(l, copy_[l])) for l in copy_]:
            return False
        for l in copy_:
            p[1].k[2, 3] = copy_[l]
            macs[1][l] = p[1].mac(1, l)
    if how == "echo":      # the cheater fits its MAC to the copy of each receiver
        keep, p[1].k[2, 5] = p[1].k[2, 5], p[3].k[2, 5]
        macs[1][3], p[1].k[2, 5] = p[1].mac(1, 3), keep
    ok = all([p[j].store(macs={l: m[j] for l, m in macs.items() if l != j}) for j in p if how is None or j not in C])
    if how is None:
        return ok and {j: x.stored for j, x in p.items()}
    if how in ("echo", "twice", "again"):
        return ok and any(p[a].stored[U] != p[b].stored[U] for a, b in combinations((3, 4, 5), 2) for U in p[a].stored.keys() & p[b].stored.keys())
    known = net.known | {k for j in C for k in p[j].k.values()}
    return ok and all(k in known for j in (3, 4, 5) for k in p[j].stored.values())


def masked(net, V=(4, 4), n=64):
    """Step 3 of key generation: a small shared number opens under the masks of its dealers. True if the cheater reads it, or, for an honest list, if the run passes."""
    keys = E.Keys(4, 1, net.rng.bytes(8))

    def prog(s):
        try:
            Party(net, s.j, s.j == 4).need(key_dealers=len(set(V)) == 2)
        except Refused as e:
            net.refused.append((s.j, "key", e.args[0]))
            raise E.Stop("roles")
        zero, x = B.zero(n), s.draw(B, "src", "s", 5 * n).reshape(5, n)
        ops = [list(x) + [zero] * 20] + [list(s.draw(B, "src", ("F", i), 23 * n, J).reshape(23, n)) + [zero] * 2 for i, J in enumerate(V)]
        own = [s.know(B, "src", ("F", i), 23 * n, J) for i, J in enumerate(V)]
        out = yield from E.adder(s, "sum", ops, 25)
        e = s.gate("open", B, "z", [], np.concatenate(out))
        yield
        return dict(z=E.word(e.e.reshape(25, n)), x=x, own=own)
    out, _ = E.run(keys, keys.request(keys.all), prog)
    if any(isinstance(o, str) for o in out.values()):
        return False
    true = E.word(E.value(B, {j: out[j].x.ravel() for j in (1, 2)}, (1, 2)).reshape(5, n))
    return V != (4, 4) or (out[4].z - sum(E.word(o.reshape(23, n)) for o in out[4].own) == true).all()


class Opener(Party):
    """Step 7 of key generation, on given points of t and given pair keys."""

    def __init__(s, net, j, run, point, pairs): super().__init__(net, j); s.j, s.run, s.point, s.pairs = j, run, point, pairs
    def mac(s, a, b): return flow(32, s.pairs[min(a, b), max(a, b)], s.run, "last echo", a, b, s.t, s.lists if s.keeps("lists in echo") else 0)

    @step("lists")
    def open(s, lists):
        if sorted(lists) != [1, 2, 3, 4, 5]:
            raise Refused("fields")
        at = lambda x: sum(lists[j] * lagrange((1, 2, 3), j, Q, x) % Q for j in (1, 2, 3)) % Q
        s.need(own_point=(lists[s.j] == s.point).all(), degree_of_t=all((at(j) == lists[j]).all() for j in (4, 5)))
        s.t, s.lists = at(0), lists
        return {l: s.mac(s.j, l) for l in lists if l != s.j}

    @step("macs")
    def store(s, macs):
        s.need(echo=macs == {l: s.mac(l, s.j) for l in s.lists if l != s.j})
        return s.t


def opened(net, how=None):
    """Five holders at f = 2 open t. True if all store the t of the adversary, or the true t in an honest run. For the degree, holder 1 lists a false point, as a cheater may."""
    t, evil = net.rng.integers(0, Q, (2, 6, 256))
    pts, pairs = share(net.rng, [t], 2, 5, Q), {x: net.rng.bytes(32) for x in combinations(range(1, 6), 2)}
    if how == "degree":
        pts[1] = (pts[1] + (evil - t) * pow(lagrange((1, 2, 3), 1, Q), -1, Q)) % Q
    p = {j: Opener(net, j, b"run", pts[j], {x: k for x, k in pairs.items() if j in x}) for j in pts}
    through = lambda at: {l: sum(v * lagrange(at, a, Q, l) % Q for a, v in at.items()) % Q for l in pts}
    lists = lambda j: through({0: evil, 6: t, j: pts[j]}) if how == "bent" else through({0: evil, 6: t, 7: t}) if how == "own" else pts
    macs = {j: x.open(lists=lists(j)) for j, x in p.items()}
    if any(m is None for m in macs.values()):
        return False
    got = [x.store(macs={l: m[j] for l, m in macs.items() if l != j}) for j, x in p.items()]
    return all(x is not None and (x == (evil if how else t)).all() for x in got)


def engine():
    P_ = lambda f, *a: [lambda net: f(net, *a)]
    table = (("packed degree", "the degree of a dealt packed s2: 768 exact sums on s2 show", P_(thin)), ("slots", "slots apart from points: the same", P_(slot)),
             ("dealt points", "the degree of other dealt points: s2 shows", P_(low_points)), ("dealt points", "the same, beside a lasting tag key: a false w1 is answered", P_(tagged, "dealt")),
             ("own coins", "coins of its own for each dealt value: the same", P_(tagged, "slope")),
             ("code", "the test of the code: a difference of two honest sums shows", P_(bare, "code")), ("dealers", "distinct dealers: the honest sum shows", P_(bare, "twice")),
             ("first", "the party that subtracts the last summand is formed: the same", P_(bare, "first")), ("first", "the same, where a set prepares and the first holder lies outside it", P_(fewer, "first")),
             ("roles in the set", "dealers lie in the set that prepares: the same", P_(fewer, "dealer")), ("windows", "windows of 2f + 1: exact equations in s2 show", P_(short)),
             ("tag, top in pads", "the tag, and w1 in the pads of unpacked Low: the same", P_(mixed)), ("covering degree", "the degree of a dealt packed s2 on a covering: 768 exact sums on s2 show", P_(covering)),
             ("row", "the places of the adder from the row: a false lift is released", P_(lowered, "places")),
             ("tag", "the tag on w1: a false w1 is answered", P_(tagged, "plain")), ("form", "bits in their one form: the same", P_(tagged, "bits")), ("arc", "the arc from the own view: the same", P_(tagged, "arc")),
             ("targets", "no share toward oneself: the same", P_(tagged, "own")), ("target in pads", "the target in the pads of tags: the same", P_(tagged, "target")),
             ("attempt in pads", "the attempt in the pads, beside a lasting tag key: the same", P_(tagged, "attempt")),
             ("tag", "the tag on w1 before packed Low: s2 shows", P_(points, "top")), ("message in pads", "the message in the pads of Top, before packed Low: the same", P_(points, "message")),
             ("challenge", "c from the own w1 and message: s2 shows", P_(lowered, "challenge")), ("low tag", "the tag on the low part: a refused attempt is released", P_(lowered, "tag")),
             ("tagged value", "the window reads the tagged value: the same", P_(lowered, "early")), ("low count", "the counts in the last reply of Low: the same", P_(lowered, "long") + P_(lowered, "empty")),
             ("run f", "f of a set-up from the description: the cheaters hold all seeds", P_(seeds, "f")), ("maker", "the rule names who draws a seed: the same", P_(seeds, "maker")),
             ("echo", "the MACs on common seeds: unequal copies are stored", P_(seeds, "echo")), ("one take", "seeds are taken once in a run: the same", P_(seeds, "twice")),
             ("run nonce", "the own nonce in a set-up, on given pair keys: the same", P_(seeds, "again")), ("key dealers", "distinct dealers of masks for the key: the masked number shows", P_(masked)),
             ("own point", "the own point of t: all store a t of the adversary", P_(opened, "own")), ("degree of t", "the degree of the points of t: the same", P_(opened, "degree")),
             ("lists in echo", "the lists in the last Echo: the same", P_(opened, "bent")))
    idle = (("senders", "the test on senders in Low", P_(senders)), ("low once", "one answer in Low", P_(lows, "twice")), ("top in pads", "w1 in the pads of unpacked Low alone", P_(mixed)),
            ("windows", "full windows in the adder (the check then fails)", P_(lows, "add")), ("low range", "the ranges in the last reply of Low (the window lies inside the range)", P_(lowered, "range")))
    return table, idle
