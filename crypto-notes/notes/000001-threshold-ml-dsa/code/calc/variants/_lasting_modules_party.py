"""Parties of the toy for proofs/glaze-lasting-setup-modules.md. Each ordered pair runs base transfers, which serve the trees with no run between."""
from _inputs_kit import Party, Refused, step, xor
from _lasting_modules_kit import *

K, R, TAU, N1 = 2, 2, 3, DEG
W = (R + 1) * DEG
NSK, NV = K * DEG, K * DEG + 3 * DEG
PAIRS = [(0, 0), (0, 1), (1, 1)]
UP1, UP2 = 2 ** 26, Q // PR
FORM = dict(rows=12, small=1.2, noise=64, value=4 * PR, c1=6, c2=6, open=8, hand=8, y=(16, 1024, 2 ** 14, 1024, 2 ** 14, 1024), w=2 ** 16, g=2 ** 17, gg=2 ** 24, k1=32, k2=16, t=8, k=2, d=1, bits=4, matrix="B")
SIZE = (NSK + 2 * K * R * DEG, 2 * K * W, W, W, TAU + TAU * R * DEG, TAU * W)
WIDE = max(SIZE)
cols = lambda f: [100 + c for c in range(2 * f["k"] - 1 + f["d"])]
spots = lambda f: list(range(1, f["k"] + 1))
rows_of = lambda f, xs: [through(spots(f), (list(xs[i:i + f["k"]]) + [0] * f["k"])[:f["k"]]) for i in range(0, len(xs), f["k"])]
kids = lambda tw, x: (H("l", tw, x), H("r", tw, x))
fold = lambda xs: functools.reduce(xor, xs)
cut = lambda x, c: np.asarray(x, np.int64) >> c
read = lambda x, c, n=1: ((np.asarray(x).astype(object) << c) + (n << c >> 1)) % Q
red = lambda x: np.array([int(v) % Q for v in np.asarray(x).ravel()], np.int64)
lift = lambda d: np.concatenate([[d], np.zeros(DEG - 1, np.int64)])


def bound(f, l):
    own = (f["small"] ** 2, f["noise"] ** 2 + 4 ** f["c1"] / 12, f["value"] ** 2 / 3, f["noise"] ** 2 + 4 ** f["c2"] / 12, f["value"] ** 2 / 30, f["noise"] ** 2 + 4 ** f["c2"] / 12)[l]
    return 4 * f["rows"] * (f["y"][l] ** 2 + SIZE[l] / 2 * own)


def toss1(f, seed):
    x = np.frombuffer(flow(f["rows"] * WIDE, seed, "Pi"), np.uint8).reshape(f["rows"], WIDE).astype(np.int64)
    return (x & 1) - (x >> 1 & 1), res(NSK, Q, seed, "omega1")


def layout(n, i, f, more=()):
    """Where each part lies in the first matrix of party i."""
    out, at_ = {}, 0
    for name, size in [("one", SIZE[0])] + [(("X", j), W) for j in range(n) if j != i] + [("five", SIZE[4])] + [(("y", x), f["rows"]) for x in [0, 1] + [(l, j) for j in range(n) if j != i for l in (2, 3)] + [4, 5]] + [("Y1", 1)] + list(more):
        out[name], at_ = slice(at_, at_ + size), at_ + size
    return out, at_


def weights(f, n, i, label, pi, om1, chi, beta, more=()):
    """The weights on the first matrix of party i, with the claims in their order: sums, each partner, the grower, rho1."""
    bb, bt = public(label, R + 1)
    where, size = layout(n, i, f, more)
    out, m = np.zeros(size, np.int64), f["rows"]
    c0, c1 = chi[:m], chi[m:]
    on = lambda c, count: mm(c[None, :], pi[:, :count])[0]
    back = lambda mat, g: mm(g[None, :], mat)[0]
    g, one = -on(c1, SIZE[1]), on(c0, SIZE[0])
    for a in range(K):
        left, right = back(bt, g[a * W:(a + 1) * W]), back(bb, g[(K + a) * W:(K + a + 1) * W])
        s, u, v = slice(a * DEG, (a + 1) * DEG), NSK + a * R * DEG, NSK + (K + a) * R * DEG
        second = add(right[:DEG], mul(-UP1, g[(K + a) * W:(K + a) * W + DEG]))
        if "s2" in where:
            out[where["s2"]][s], second = mul(beta[0], second), 0
        one[s] = add(one[s], left[:DEG], second)
        one[u:u + R * DEG], one[v:v + R * DEG] = add(one[u:u + R * DEG], left[DEG:]), add(one[v:v + R * DEG], right[DEG:])
    put = lambda name, b, x: out.__setitem__(where[name], add(out[where[name]], mul(b, x)))
    put("one", beta[0], one), put(("y", 0), beta[0], c0), put(("y", 1), beta[0], c1)
    pair = add(on(c0, W), back(bt, -on(c1, W)))
    for b, j in zip(beta[1:], [j for j in range(n) if j != i]):
        put(("X", j), b, pair), put(("y", (2, j)), b, c0), put(("y", (3, j)), b, c1)
    g, five = -on(c1, SIZE[5]), on(c0, SIZE[4])
    for d in range(TAU):
        right = back(bb, g[d * W:(d + 1) * W])
        five[d] = add(five[d], right[0], mul(-UP2, g[d * W]))
        if "Dx" in where:
            out[where["Dx"]][d * (DEG - 1):(d + 1) * (DEG - 1)] = mul(beta[-2], add(right[1:DEG], mul(-UP2, g[d * W + 1:d * W + DEG])))
        v = TAU + d * R * DEG
        five[v:v + R * DEG] = add(five[v:v + R * DEG], right[DEG:])
    put("five", beta[-2], five), put(("y", 4), beta[-2], c0), put(("y", 5), beta[-2], c1)
    first = np.zeros(SIZE[0], np.int64)
    first[:NSK] = om1
    put("one", beta[-1], first), put("Y1", beta[-1], np.array([1]))
    return out


class Member(Party):
    """One run of one party. host holds what its runs share. bend holds the changes of a corrupt party."""

    def __init__(s, net, i, n, t, keys, corrupt=False, absent=0):
        super().__init__(net, i, corrupt)
        s.i, s.n, s.t, s.keys, s.host, s.at, s.bend, s.closed = i, n, t, keys, dict(stores=[], open=None), -2, {}, False
        s.others, s.m, s.drawn = [j for j in range(n) if j != i], n - t + (1 if s.forms("powers") else 2) + (0 if s.forms("members of the run") else absent), n >= t + 2
        s.more = tuple(x for x, rule in ((("s2", NSK), "one piece"), (("Dx", TAU * (DEG - 1)), "constant D")) if not s.forms(rule))      # values that a looser layout would hold

    def need(s, **tests):
        try:
            super().need(**tests)
        except Refused:
            s.closed = True
            raise

    def turn(s, number):
        s.need(close=not s.closed, one_run=s.host["open"] is s, order=s.at == number - 1)
        s.at = number

    def forms(s, rule): return s.corrupt and rule not in s.net.drop or s.keeps(rule)
    def has(s, rule): return s.corrupt or s.keeps(rule)
    def bent(s, name, x): return s.bend.get(name, lambda y: y)(x)
    def stream(s, rule, j, count, on, *label): return res(count, Q, s.keys[j], on, *label) if s.forms(rule) else np.zeros(count, np.int64)
    def pad(s, rule, count, label): return add(*[(1 if s.i < j else -1) * s.stream(rule, j, count, s.dg, label) for j in s.others])
    def way(s, a, b): return (a, b) if s.forms("direction") else ()
    def tag(s, j, src, dst, *m): return H("tag", s.keys[j], src, dst, s.dg, m)
    def tagged(s, box): return {j: (m, s.tag(j, s.i, j, m)) for j, m in box.items()}
    def read(s, box):
        s.need(tag=lambda: sorted(box) == s.others and all(t == s.tag(j, j, s.i, m) for j, (m, t) in box.items()))
        return {j: m for j, (m, t) in box.items()}
    def gauss(s, w, count, rule=None): return np.rint(s.net.rng.normal(size=count) * w).astype(np.int64) if rule is None or s.has(rule) else np.zeros(count, np.int64)
    def names(s, j, which): return H("matrix", s.sid, j if s.forms("owner in leaves") else 0, which)
    def after(s, j): return [(j + u) % s.n for u in range(1, s.t)]
    def before(s): return [(s.i - u) % s.n for u in range(1, s.t if s.forms("checkers") else 2)]
    def echo(s, which): return {j: s.tag(j, s.i, j, "echo", which) for j in s.others}
    def echoed(s, tags, which): return sorted(tags) == s.others and all(tags[j] == s.tag(j, j, s.i, "echo", which) for j in s.others)

    @step("form")
    def start(s, form):
        s.need(task=form == FORM, no_store=not s.host["stores"])
        s.f, s.nonce, s.at, s.host["open"] = form, s.fresh(), -1, s
        return s.nonce

    @step("nonces")
    def named(s, nonces):
        s.turn(0)
        s.need(own_nonce=len(nonces) == s.n and nonces[s.i] == s.nonce)
        s.sid = H("sid", s.f, nonces)
        s.dg = H(s.sid)
        return True

    def sample(s, left, x, c, stepv=0):
        bb, bt = public(s.label, R + 1)
        m = mm(bt if left else bb, red(x)[:, None])[:, 0]
        if not left:
            m[:DEG] = add(m[:DEG], mul(-stepv, red(x[:DEG])))
        return m, cut(add(m, s.gauss(s.f["noise"], W)), c)

    @step("matrix?")
    def upload(s, matrix=None):
        s.turn(1)
        f = s.f
        s.label = f["matrix"] if s.keeps("matrix") or matrix is None else matrix
        small = lambda count: s.gauss(f["small"], count)
        s.s, u, v = s.bent("s", small(NSK)), [small(R * DEG) for _ in range(K)], [small(R * DEG) for _ in range(K)]
        u, v = s.bent("u", u), s.bent("v", v)
        s.s2 = s.bent("s2", s.s)
        s.X, s.Y = ([np.concatenate([y[a * DEG:(a + 1) * DEG], x[a]]) for a in range(K)] for x, y in ((u, s.s), (v, s.s2)))
        pairs = [s.sample(True, x, f["c1"]) for x in s.X] + [s.sample(False, y, f["c1"], UP1) for y in s.Y]
        s.maps, s.sent = np.concatenate([p[0] for p in pairs]), s.bent("sent", np.concatenate([p[1] for p in pairs]))
        a = s.gauss(f["value"], DEG)
        s.hx = s.bent("hx", {j: np.concatenate([s.gauss(f["value"], DEG) if s.has("fresh a") else a, small(R * DEG)]) for j in s.others})
        s.D = s.bent("D", s.gauss(f["value"], TAU))
        s.gy = s.bent("gy", [np.concatenate([lift(d), small(R * DEG)]) for d in s.D])
        held = {j: s.sample(True, x, f["c2"]) for j, x in s.hx.items()}
        grown = [s.sample(False, y, f["c2"], UP2) for y in s.gy]
        s.hmap, s.hsent = {j: x[0] for j, x in held.items()}, s.bent("hsent", {j: x[1] for j, x in held.items()})
        s.gmap, s.gsent = np.concatenate([x[0] for x in grown]), s.bent("gsent", np.concatenate([x[1] for x in grown]))
        s.y = s.bent("y", {x: s.gauss(f["y"][x[0] if isinstance(x, tuple) else x], f["rows"], "masks y") for x in [0, 1] + [(l, j) for j in s.others for l in (2, 3)] + [4, 5]})
        s.Y1, s.YY = (int(res(1, Q, s.fresh())[0]) if s.has(rule) else 0 for rule in ("Y1", "Y"))
        if not s.has("two masks"):
            s.YY = s.Y1
        s.one, s.five = np.concatenate([s.s, *u, *v]), np.concatenate([s.D, *[y[DEG:] for y in s.gy]])
        s.values = red(np.concatenate([s.one, *[s.hx[j] for j in s.others], s.five, *s.y.values(), [s.Y1], *[s.s2 if x == "s2" else np.concatenate([y[1:DEG] for y in s.gy]) for x, _ in s.more]]))
        s.second = s.bent("second", red(np.concatenate([s.s, [s.Y1, s.YY]])))
        how = dict(spare=s.has("spare points"), m0=s.has("mask m0"), m1=s.has("mask m1"), salts=s.has("salts"))
        s.mats = [Matrix(s.values, f["k1"], f["t"], s.names(s.i, 0), s.fresh, bend=s.bend.get("table", lambda x: x), **how), Matrix(s.second, f["k2"], f["t"], s.names(s.i, 1), s.fresh, **how)]
        s.secret = [s.fresh() for _ in range(6)]
        s.mine = (s.bent("roots", [m.root for m in s.mats]), [H("com", s.sid, s.i, u, x) for u, x in enumerate(s.secret)])
        points = s.deal(res(-(-NV // s.m), Q, s.fresh()) if s.has("constants") else np.zeros(-(-NV // s.m), np.int64), s.sid) if s.drawn else {}
        return dict(sum=s.sent, hand=s.tagged({j: (s.hsent[j], s.gsent) for j in s.others}), list=s.mine, points=points)

    def deal(s, constants, on):
        """Polynomials with these constants and with points from pair keys at the T - 1 parties after the dealer."""
        s.under, s.over = (on if s.forms(rule) else b"" for rule in ("name in points", "name in covers"))
        seeded = {j: res(len(constants), Q, s.keys[j], s.under, "point", s.i, j) for j in s.after(s.i)}
        xs = [0] + [j + 1 for j in seeded]
        lag = lambda x: [functools.reduce(lambda o, l: o * (x - l) * inv(z - l) % Q, [l for l in xs if l != z], 1) for z in xs]
        value = lambda j: add(*[mul(c, y) for c, y in zip(lag(j + 1), [constants, *seeded.values()])])
        s.own = value(s.i)
        return s.bent("points", {j: add(value(j), s.stream("cover", j, len(constants), s.over, "cover", s.way(s.i, j))) for j in s.others if j not in seeded})

    def taken(s, total_, count, weigh):
        parts = [weigh(s.i, s.own)] + [weigh(j, res(count, Q, s.keys[j], s.under, "point", j, s.i) if s.i in s.after(j) else -s.stream("cover", j, count, s.over, "cover", s.way(j, s.i))) for j in s.others]
        return add(total_, *parts)

    @staticmethod
    def weigh(m): return lambda j, x: np.stack([mul(pow(j + 1, e, Q), x) for e in range(m)], 1).ravel()[:NV]

    @step("sums", "lists", "shared")
    def listed(s, sums, lists, shared):
        s.turn(2)
        s.need(own_place=len(lists) == s.n and lists[s.i] == s.mine, counts=len(sums) == SIZE[1] and len(shared) == NV * s.drawn, ranges=all(0 <= x < s.n << (61 - s.f["c1"]) for x in sums))
        if s.drawn:
            s.r = s.taken(shared, -(-NV // s.m), s.weigh(s.m))
        s.S, s.lists = red(read(sums, s.f["c1"], s.n)), lists
        s.rest = add(s.S, -red(read(s.sent, s.f["c1"])))
        s.old, s.dg = s.dg, H(s.dg, sums, lists)
        return True

    @step("box")
    def handed(s, box):
        s.turn(3)
        s.dg, now = s.old, s.dg
        try:
            box = s.read(box)
        finally:
            s.dg = now
        s.need(counts=all(len(a) == W and len(b) == SIZE[5] for a, b in box.values()), ranges=all(0 <= x < 1 << (61 - s.f["c2"]) for a, b in box.values() for x in (*a, *b)))
        s.inL, s.inR = ({j: red(read(x[u], s.f["c2"])) for j, x in box.items()} for u in (0, 1))
        return True

    DUE = (3, 6, 8, 10, 16, 18)

    @step("which")
    def open(s, which):
        s.need(close=not s.closed, **{"toss_%s_late" % "1234AB"[which]: s.at == s.DUE[which]})
        return (s.secret[which], s.echo(which))

    def toss(s, which, opened):
        s.need(secrets=len(opened) == s.n and opened[s.i][0] == s.secret[which], echo=lambda: s.echoed({j: opened[j][1].get(s.i) for j in s.others}, which),
               commitments=lambda: all(H("com", s.sid, j, which, x[0]) == s.lists[j][1][which] for j, x in enumerate(opened)))
        s.seed = seed(s.dg if s.forms("digest in toss") else b"", which, [x[0] for x in opened])
        s.dg = H(s.dg, s.seed)
        return s.seed

    @step("opened")
    def project(s, opened):
        s.turn(4)
        f = s.f
        s.pi, s.om1 = toss1(f, s.toss(0, opened))
        s.need(G1=all(np.linalg.norm(s.pi[:, :n].astype(float), 2) ** 2 <= (n ** 0.5 + f["rows"] ** 0.5 + 6) ** 2 / 2 for n in SIZE) if f["rows"] else True)
        phase = lambda sent, c, maps: mid(read(sent, c) - maps.astype(object))
        on = lambda key, x: s.y[key].astype(object) + s.pi[:, :len(x)].astype(object) @ np.asarray(x).astype(object)
        z = {0: on(0, s.one), 1: on(1, phase(s.sent, f["c1"], s.maps)), 4: on(4, s.five), 5: on(5, phase(s.gsent, f["c2"], s.gmap))}
        for j in s.others:
            z[2, j], z[3, j] = on((2, j), s.hx[j]), on((3, j), phase(s.hsent[j], f["c2"], s.hmap[j]))
        s.z = s.bent("z", {x: mid(v).astype(np.int64) for x, v in z.items()})
        s.need(own_test=all(norm2(v) <= bound(f, x[0] if isinstance(x, tuple) else x) for x, v in s.z.items()))
        return dict(sum=np.concatenate([s.z[0], s.z[1]]), hand=s.tagged({j: np.concatenate([s.z[2, j], s.z[3, j], s.z[4], s.z[5]]) for j in s.others}))

    @step("z", "roots?")
    def summed(s, z, roots=None):
        s.turn(5)
        late = [] if s.forms("second root at step 1") else roots or []      # roots of second matrices that a looser order would take after toss 1
        s.lists = [([x[0][0], y], x[1]) for x, y in zip(s.lists, late)] or s.lists
        m = s.f["rows"]
        s.need(counts=len(z) == 2 * m)
        s.zrest = z.astype(object) - np.concatenate([s.z[0], s.z[1]])
        s.need(G2_sums=all(norm2(s.zrest[l * m:(l + 1) * m]) <= (s.n - 1) * bound(s.f, l) for l in (0, 1)))
        s.old, s.dg = s.dg, H(s.dg, z, *late)
        return True

    @step("box")
    def shown(s, box):
        s.turn(6)
        s.dg, now, m = s.old, s.dg, s.f["rows"]
        try:
            s.inz = s.read(box)
        finally:
            s.dg = now
        s.need(counts=all(len(x) == 4 * m for x in s.inz.values()), G2_holder=all(norm2(x[l * m:(l + 1) * m]) <= bound(s.f, l + 2) for x in s.inz.values() for l in (0, 1)),
               G2_grower=all(norm2(x[l * m:(l + 1) * m]) <= bound(s.f, l + 2) for x in s.inz.values() for l in (2, 3)))
        return True

    def form(s, z, samples):
        m = s.f["rows"]
        return dot(s.chi, add(red(z), np.concatenate([np.zeros(m, np.int64), -mm(s.pi[:, :len(samples)], samples[:, None])[:, 0]]))) if m else 0

    def on(s, j, beta): return weights(s.f, s.n, j, s.label, s.pi, s.om1, s.chi, beta, s.more)

    @step("opened")
    def claim(s, opened):
        s.turn(7)
        s.chi = res(2 * s.f["rows"], Q, s.toss(1, opened), "chi")
        unit = np.eye(s.n + 2, dtype=np.int64)
        s.true = [dot(s.on(s.i, b), s.values) for b in unit]
        s.claims = s.bent("claims", list(s.true))
        return s.claims

    @step("claims")
    def claimed(s, claims):
        s.turn(8)
        m = s.f["rows"]
        s.need(own_place=len(claims) == s.n and claims[s.i] == s.claims, counts=all(len(c) == s.n + 2 for c in claims))
        place = lambda j: 1 + [x for x in range(s.n) if x != j].index(s.i)
        s.need(G3_sums=sum(claims[j][0] for j in s.others) % Q == s.form(s.zrest, s.rest),
               G3_holder=all(claims[j][place(j)] == s.form(s.inz[j][:2 * m], s.inL[j]) for j in s.others),
               G3_grower=all(claims[j][-2] == s.form(s.inz[j][2 * m:], s.inR[j]) for j in s.others))
        s.all, s.dg = claims, H(s.dg, claims)
        return True

    @step("opened")
    def answer(s, opened):
        s.turn(9)
        x = s.toss(2, opened)
        s.gamma, s.beta = res(len(s.mats[0].lines), Q, x, "gamma"), res(s.n + 2, Q, x, "beta")
        s.w1 = functools.lru_cache(None)(lambda j: s.on(j, s.beta))
        return s.bent("answer", s.mats[0].answer(s.gamma, s.w1(s.i)))

    def took(s, answers, k, goal):
        s.need(all_answers=sorted(answers) == sorted(s.before()), counts=all(len(a) == k and len(b) == 2 * k - 1 for a, b in answers.values()),
               answer_sum=all(total(b, k) == goal(j) for j, (a, b) in answers.items()))
        s.answers = answers

    @step("answers")
    def answered(s, answers):
        s.turn(10)
        s.took(answers, s.f["k1"], lambda j: dot(s.beta, arr(s.all[j])))
        return True

    @step("opened")
    def reveal(s, opened):
        s.turn(11)
        s.where = pick(s.toss(3, opened), s.f["k1"], s.f["t"])
        return s.bent("leaves", s.mats[0].open(s.where))

    def test(s, leaves, which, gamma, weights_):
        k, t = s.f["k1" if which == 0 else "k2"], s.f["t"]
        places, ext = code(k)[:2]
        s.need(all_answers=sorted(leaves) == sorted(s.answers))
        for j, xs in leaves.items():
            s.need(counts=len(xs) == t and all(len(v) == len(gamma) + 2 for _, v, _ in xs), depth_of_paths=all(len(p) == (8 * k).bit_length() - 1 for _, _, p in xs),
                   paths=lambda: all(climb(s.names(j, which), c, *x) == s.lists[j][0][which] for c, x in zip(s.where, xs)))
            w = mm(lines(weights_(j), k, t, lambda c: np.zeros((c, t), np.int64)), ext[:, s.where])
            q0, q1 = s.answers[j]
            s.need(lines=all((dot(gamma, v[:-2]) + int(v[-2]) - at(q0, places[c])) % Q == 0 for c, (_, v, _) in zip(s.where, xs)),
                   claims_at_places=all((dot(w[:, u], v[:-2]) + int(v[-1]) - at(q1, places[c])) % Q == 0 for u, (c, (_, v, _)) in enumerate(zip(s.where, xs))))

    @step("leaves")
    def revealed(s, leaves):
        s.turn(12)
        s.test(leaves, 0, s.gamma, s.w1)
        return s.echo("pass")

    @step("tags", "dealers?")
    def products(s, tags, dealers=None):
        s.turn(13)
        s.need(pass_echo=s.echoed(tags, "pass"))
        f, part = s.f, lambda x, a: x[a * W:(a + 1) * W]
        s.dealers = [[(x + u) % s.n for u in range(s.t)] for x in range(NV - NSK)] if s.keeps("dealers") or dealers is None else dealers
        deals = np.array([s.i in d for d in s.dealers])
        s.w, g = s.gauss(f["w"], NV - NSK, "w") * deals, s.gauss(f["g"], NV - NSK, "g") * deals
        own = lambda a, b: mul(UP1, ringmul(red(s.X[a][:DEG]), red(s.Y[b][:DEG])))
        sigma = np.concatenate([add(inner(part(s.rest, a), red(s.Y[b])), -inner(part(s.rest, K + b), red(s.X[a])), own(a, b)) for a, b in PAIRS])
        s.term = add(sigma, mul(UP1, red(s.w)), red(g))
        out = cut(add(s.term, s.pad("product pad", NV - NSK, "product")), f["open"])
        s.K = {j: res(TAU * DEG, PR, s.fresh()).reshape(TAU, DEG) if s.has("K") else np.zeros((TAU, DEG), np.int64) for j in s.others}
        if not s.has("fresh K"):
            s.K = {j: np.repeat(x[:, :1], DEG, 1) for j, x in s.K.items()}
        s.b = {j: s.net.rng.integers(2, size=DEG) for j in s.others}
        made = {j: cut(np.concatenate([add(inner(s.inL[j], red(y)), mul(UP2, s.K[j][d]), red(s.gauss(f["gg"], DEG, "grower's mask"))) for d, y in enumerate(s.gy)]), f["hand"]) for j in s.others}
        box = s.bent("made", {j: (made[j], (s.b[j] - s.hx[j][:DEG]) % PR) for j in s.others})
        s.part = s.bent("part", red(np.concatenate([s.s, -s.w])))
        move = add(s.part, -mul(weight(s.i, range(s.n)), s.r), s.pad("move pad", NV, "move" if s.forms("two pads") else "product")) if s.drawn else None
        return dict(sum=out, hand=s.tagged(box), move=move, points=None if s.drawn else s.deal(s.part, s.dg))

    def leaf_rows(s, j, h, c, leaves, count):
        streams = [res(count, Q, "set-up", s.sid, j, h, c, u, x) if x else np.zeros(count, np.int64) for u, x in enumerate(leaves)]
        x = np.stack(streams, 1)
        return x if s.forms("place of a row") else np.repeat(x[:1], count, 0)

    def string(s, j, h, t, x): return H("ot", s.sid, j, h, t, [int(y) % PR for y in x])

    @step("sum", "box", "dealt")
    def commit(s, sum, box, dealt):
        s.turn(14)
        f, box = s.f, s.read(box)
        s.need(counts=len(sum) == NV - NSK and len(dealt) == NV and all(len(a) == TAU * DEG and len(d) == DEG for a, d in box.values()))
        s.o = red([(2 * int(x) + UP1) // (2 * UP1) for x in mid(read(sum, f["open"], s.n))])
        s.share = add(s.r + 0 if s.drawn else s.taken(np.zeros(NV, np.int64), NV, lambda j, x: x), dealt, np.concatenate([np.zeros(NSK, np.int64), s.o]))
        s.dg = H(s.dg, sum, dealt if s.drawn else None)
        s.zz = {}
        for j, (made, d) in box.items():
            v = np.stack([add(red(read(made[u * DEG:(u + 1) * DEG], f["hand"])), -inner(s.inR[j][u * W:(u + 1) * W], red(s.hx[j])), red(s.gauss(f["gg"], DEG, "dither"))) for u in range(TAU)])
            s.zz[j] = (2 * v.astype(object) + UP2) // (2 * UP2) % PR
        s.held = s.bent("share", s.share[:NSK].copy())
        m = [int(x) for x in res(2 * f["k"] - 1, Q, s.fresh())]
        m[0] = (m[0] + (int(s.pad("pad in M", 1, "M")[0]) - total(m, f["k"])) * inv(f["k"])) % Q
        m0 = list(res(f["k"], Q, s.fresh())) if s.has("row mask") else [0] * f["k"]
        s.rows = rows_of(f, s.held) + rows_of(f, [s.bent("Yrow", s.YY)]) + [m0, m]
        s.vecs = s.bent("vecs", np.array([[at(r, c) for c in cols(f)] for r in s.rows], np.int64))
        s.tags, out, s.ind = {}, {}, {j: d for j, (_, d) in box.items()}
        for h in s.others:
            trees, diffs, s.tags[h] = [], [], []
            for c in range(len(cols(f))):
                level, sums = [s.fresh()], []
                for depth in range(f["bits"]):
                    t, tw = c * f["bits"] + depth, (s.sid, s.i, h, c, depth)
                    level = [y for x in level for y in kids(tw, x)]
                    sums.append([xor(fold(level[u::2]), s.string(s.i, h, t, s.K[h][:, t] + (u - int(s.ind[h][t])) * s.D)) for u in (0, 1)])
                marks = [H("mark", s.sid, c, x) for x in level]
                trees.append((sums, fold(marks), H(marks)))
                rs = s.leaf_rows(s.i, h, c, level, len(s.rows))
                diffs.append(add(s.vecs[:, c], -mm(rs, np.ones((len(level), 1), np.int64))[:, 0]))
                s.tags[h].append(mm(rs, np.arange(len(level))[:, None])[:, 0])
            out[h] = (s.bent("trees", trees), diffs)
        return s.tagged(out)

    def rebuild(s, j, c, sums, bits, zz):
        level, hole = [None], 0
        for depth, pair in enumerate(sums):
            t, tw = c * s.f["bits"] + depth, (s.sid, j, s.i, c, depth)
            level = [y for x in level for y in (kids(tw, x) if x else (None, None))]
            level[2 * hole + bits[t]] = fold([pair[bits[t]], s.string(j, s.i, t, zz[:, t])] + [x for x in level[bits[t]::2] if x])
            hole = 2 * hole + 1 - bits[t]
        return level, int(hole)

    @step("box")
    def hold(s, box):
        s.turn(15)
        s.digit, s.key = {}, {}
        for j, (trees, diffs) in s.read(box).items():
            s.need(depth_of_trees=len(trees) == len(diffs) == len(cols(s.f)) and all(len(x[0]) == s.f["bits"] for x in trees) and all(len(x) == len(s.rows) for x in diffs))
            s.digit[j], s.key[j] = [], []
            for c, (sums, folded, digest) in enumerate(trees):
                level, hole = s.rebuild(j, c, sums, s.b[j], s.zz[j])
                marks = [H("mark", s.sid, c, x) if x else None for x in level]
                marks[hole] = fold([folded] + [x for x in marks if x])
                s.need(tree_check=H(marks) == digest)
                s.digit[j].append(hole)
                s.key[j].append(add(mm(s.leaf_rows(j, s.i, c, level, len(diffs[c])), (hole - np.arange(len(level)))[:, None])[:, 0], mul(hole, diffs[c])))
        s.at = 16
        return True

    def toss_a(s, x):
        f, n = s.f, s.n
        s.om, s.om0, gam = res(NSK, Q, x, "omega"), res(NSK, Q, x, "zero"), res(n - s.t, Q, x, "word")
        s.link, s.gamma2 = int((res(1, Q, x, "link") if s.forms("labels of toss A") else s.om)[0]) if s.forms("link of matrices") else 0, res(len(s.mats[1].lines), Q, x, "gamma")
        word = lambda j: weight(j, range(n)) * (j + 1) * at(gam, j + 1) % Q if s.forms("degree") else 0
        s.ws = lambda j: add(mul(weight(j, range(n)), s.om), mul(word(j), s.om0))
        s.wa = [[int(b)] for b in res(len(s.rows) - 2, Q, x, "beta")] + [[1], [0]]
        s.wb = functools.lru_cache(None)(lambda j: rows_of(f, s.ws(j)) + rows_of(f, [1]) + [[0], [1]])
        s.w2 = np.concatenate([add(mul(s.link, s.om1), s.om), [s.link, 1]])

    def sums(s, ws, xs): return [sum(at(w, x) * int(t) for w, t in zip(ws, xs[c])) % Q for c, x in enumerate(cols(s.f))]

    @step("opened")
    def tie(s, opened):
        s.turn(17)
        s.toss_a(s.toss(4, opened))
        poly = lambda ws: plus(*[times(w, r) for w, r in zip(ws, s.rows)])
        s.mine = (s.bent("row", poly(s.wa)[:s.f["k"]]), s.bent("R", poly(s.wb(s.i))), s.bent("rho", (dot(s.om, s.second[:NSK]) + int(s.second[-1])) % Q))
        hashes = s.tagged({h: (H(s.sums(s.wa, s.tags[h])), H(s.sums(s.wb(s.i), s.tags[h]))) for h in s.others})
        return dict(list=s.mine, hashes=hashes, answer=s.bent("answer2", s.mats[1].answer(s.gamma2, s.w2)))

    @step("lists", "hashes", "answers")
    def tied(s, lists, hashes, answers):
        s.turn(18)
        f, hashes = s.f, s.read(hashes)
        s.need(own_place=len(lists) == s.n and lists[s.i] == s.mine, counts=all(len(a) == f["k"] and len(b) == 2 * f["k"] - 1 for a, b, _ in lists))
        for j in s.others:
            want = lambda poly, ws: H([(s.digit[j][c] * at(poly, x) - y) % Q for (c, x), y in zip(enumerate(cols(f)), s.sums(ws, s.key[j]))])
            s.need(row_test=hashes[j][0] == want(lists[j][0], s.wa), columns=hashes[j][1] == want(lists[j][1], s.wb(j)))
        s.need(tie_sum=sum(total(b, f["k"]) - c for _, b, c in lists) % Q == 0)
        s.took(answers, f["k2"], lambda j: (s.link * s.all[j][-1] + lists[j][2]) % Q)
        s.dg = H(s.dg, lists)
        return True

    @step("opened")
    def reveal2(s, opened):
        s.turn(19)
        s.where = pick(s.toss(5, opened), s.f["k2"], s.f["t"])
        return s.bent("leaves2", s.mats[1].open(s.where))

    @step("leaves")
    def revealed2(s, leaves):
        s.turn(20)
        s.test(leaves, 1, s.gamma2, lambda j: s.w2)
        return s.echo("last")

    @step("tags")
    def store(s, tags):
        s.turn(21)
        s.need(last_echo=s.echoed(tags, "last"), no_store_at_the_write=not s.host["stores"])
        s.host["stores"].append((H(s.dg), s.sid))
        return True


def seed(dg, which, secrets): return hashlib.sha256(dg + bytes([which]) + b"".join(secrets)).digest()
