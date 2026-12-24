"""Parties and a coordinator for corner_short_session_toy.py, on the small ring of _lasting_session.py."""
import _lasting_session as base
from _inputs_kit import Net, controls

base.NC, base.NS = 12, 96
from _lasting_session import *
from lasting_levers_toy import FRAME, near_vector, root

NS, BAD, BITS, HALF, IM = 96, (4, 5), 6, pow(2, -1, P), 16
B1 = 2.5 * M * (SY**2 + S_G**2 * NS * (SIG**2 + 4**CUT / 12))
LONG = O([Q // 7 + 12345 * i for i in range(NS)])
PRODS = [(j, j) for j in range(12)] + [(0, 1), (3, 4)] + [(a, b) for a in range(3) for b in range(3, 6)]
NAMES = dict(a0=(0, 0), a1=(1, 0), r0=(2, 0), a2=(3, 0), a3=(4, 0), r1=(5, 0), m1=(0, 1), m2=(3, 1), m3=(4, 1), w=(5, 1))
PLACE = {(k, x): DEG * j + 2 * k + y for k in (0, 1) for x, (j, y) in NAMES.items()}
FREE = [x for x in range(NS) if x not in PLACE.values()]
PLACE.update({(k, "sp", l, i): FREE[33 * k + 11 * l + i] for k in (0, 1) for l in range(3) for i in range(11)} | {(k, x): FREE[66 + 2 * k + e] for k in (0, 1) for e, x in enumerate(("u", "mu"))})
SRC, LOW, WIDTH = ["a0", "a1", "a2", "a3"], 4, 4
value = lambda b: b[0] + b[0] * b[1] * (b[2] + b[1] * b[2] * b[3] * (2 + b[0] * b[1] * b[2] * b[3]))
gmat = lambda seed: np.rint(np.random.default_rng(list(seed)).normal(0, S_G, (M, NS))).astype(int).astype(object)


def mix(*parts):
    out = {}
    for c, f in parts:
        for x, v in f.items():
            out[x] = (out.get(x, 0) + c * v) % P
    return out


def times(f, g): return mix(*[(c * d, {y if x is None else x if y is None else tuple(sorted((x, y), key=NAMES.get)): 1}) for x, c in f.items() for y, d in g.items()])


def forms(sq, known, twice=False):
    """The openings that can be built, by the name of their mask. With twice, the mask m2 also serves the wire of m3."""
    out = dict(r0={("a0", "a1"): 1, "r0": -1}, r1={("a2", "a3"): 1, "r1": -1})
    if sq is None:
        return out
    f = [HALF * pow(root(v) or 1, -1, P) % P for v in sq]
    b = [{x: f[i], None: HALF} for i, x in enumerate(SRC)]
    both = lambda i, r: mix((HALF, b[i]), (HALF, b[i + 1]), (1, {None: f[i] * f[i + 1] * known[r] - HALF * HALF, r: f[i] * f[i + 1]}))
    m3 = "m2" if twice else "m3"
    out.update(m1=mix((1, both(0, "r0")), (-1, {"m1": 1})), m2=mix((1, times(b[1], both(2, "r1"))), (-1, {"m2": 1})), m3=mix((1, times(both(0, "r0"), both(2, "r1"))), (1, {None: 2, m3: -1})),
               w=mix((1, b[2]), (1, {("m2", "m3"): 1, "w": -1})))
    if "w" in known:
        inner_ = {None: known["w"] + known["m2"] * known["m3"], "w": 1, "m3": known["m2"], "m2": known["m3"]}
        out["u"] = mix((1, b[0]), (1, times({None: known["m1"], "m1": 1}, inner_)), (-1, {"u": 1}))
    return out


def lane(seed, fs, pairs=True):
    """Weights on openings and on squares, and ten forms whose squares add up to the products and squares."""
    psi = {m: int(res(1, P - 1, "psi", seed, m)[0]) + 1 if pairs or m[0] != "r" else 0 for m in fs}
    g = mix(*[(psi[m], {x: c for x, c in f.items() if isinstance(x, tuple)}) for m, f in fs.items()])
    at, out, on = lambda x, y: g.get((x, y), g.get((y, x), 0)), [], {}
    halves = lambda X, Y: [mix((HALF, X), (HALF, Y)), mix((IM * HALF, X), (-IM * HALF, Y))]
    p = at("r0", "r1")
    if p == 0:
        return None
    X, Y = {"r0": p, **{z: at("r1", z) for z in SRC}}, {"r1": 1, **{z: at("r0", z) * pow(p, -1, P) % P for z in SRC}}
    out += halves(X, Y)
    q = {(x, y): (at(x, y) * (x != y) - X[x] * Y[y] - X[y] * Y[x] * (x != y)) % P for i, x in enumerate(SRC) for y in SRC[i:]}
    for i, x in enumerate(SRC):
        om = int(res(1, P - 1, "omega", seed, x)[0]) + 1
        form = {x: om, **{z: q[x, z] * pow(2 * om, -1, P) % P for z in SRC[i + 1:]}}
        on[x] = (om * om - q[x, x]) % P
        q.update({(y, z): (q[y, z] - form[y] * form[z] * (1 + (y != z))) % P for j, y in enumerate(SRC[i + 1:]) for z in SRC[i + 1 + j:]})
        out.append(form)
    return psi, on, out + halves({"m1": 1}, {z: at("m1", z) for z in ("m2", "m3", "w")}) + halves({"m2": at("m2", "m3")}, {"m3": 1})


def products(a, ct, f):
    x, out = cut(inner(a, f[:RANK * DEG])), []
    for j, k in PRODS:
        t = sum(mul((mul(a[j][u], a[k][v]) + (mul(a[j][v], a[k][u]) if u != v else 0)) % Q, y) for (u, v), y in zip(PAIRS, cut(f[RANK * DEG:])))
        out.append((t - mul(cut(ct)[j], x[k]) - mul(cut(ct)[k], x[j])) % Q)
    return np.concatenate(out)


pairs = lambda x, y: np.concatenate([mul(cut(x)[j], cut(y)[k]) for j, k in PRODS])
turn3 = lambda b, v: v.reshape(-1, 3).dot(b.T).reshape(-1) % Q


class Short(Signer):
    stock, disk_stock = (), ()

    @step()
    def absent(s):
        """A step of the base session that this session does not have. Each message for it is malformed."""
        raise Refused("fields")

    start = toss1 = project = toss2 = early = program1 = program2 = toss3 = toss4 = final = done = check = accept = absent

    @step()
    def stocked(s):
        s.need(tag_on_the_store=s.st["seal"] == H("seal", s.st["name"], s.st["f"]))
        seed = s.fresh()
        s.stock = {**dict(s.stock), H("nonce", seed): seed}
        s.disk_stock = dict(s.stock)
        return H("nonce", seed)

    def restart(s): s.stock, s.at = {} if s.keeps("stock in memory") else dict(s.disk_stock), None

    @step("S", "early", "nonces")
    def upload(s, S, early, nonces):
        if nonces.get(s.i) not in s.disk_stock:
            raise Refused("fields")
        s.need(spent_once=nonces[s.i] in s.stock, size=len(S) >= T and len(set(S)) == len(S) and s.i in S, unmarked=not s.st["marks"] & set(S))
        seed, s.stock = s.disk_stock[nonces[s.i]], {x: y for x, y in s.stock.items() if x != nonces[s.i]}
        s.S, s.o, s.early = S, [j for j in S if j != s.i], early
        s.sid = s.dg = H("sid", s.st["name"], S, early, nonces)
        rng = np.random.default_rng(list(H("draws", seed, s.sid if s.uses("draws name sid") else 0)))
        s.gauss = lambda w, n: O(np.rint(rng.normal(0, w, n)))
        s.a, s.f, s.nz, s.pad = vec(s.st["name"], s.sid), weight(S, s.i) * s.st["f"] % Q, s.gauss(SIG, NS), s.zs(NS, Q, "upload", s.sid)
        s.ax = inner(s.a, s.f[:RANK * DEG])
        sa = (s.ax + s.nz + s.pad) % Q
        s.ct = (sa >> CUT << CUT) + 2 ** (CUT - 1)
        s.ph, s.y, s.rnd, s.at, s.told = s.nz - (sa - s.ct), s.gauss(SY, M), [H("piece", seed, s.sid)], 1, False
        s.zeta = s.zs(M, Q, "first", s.sid) * s.uses("first pad"), s.zs(M, Q, "second", s.sid)
        s.sh = slots(s.ph)
        s.leaf = {(k, x): (s.sh[s.at_(k, x)] + s.zs(1, P, "leaf", s.sid, k, x)[0]) % P for k in (0, 1) for x in ("u", "mu")}
        s.net.book[s.sid, s.i] = (s.y + s.zeta[0]) % Q, s.zeta[1], s.leaf
        return dict(ct=sa >> CUT, cm=[H("cm", s.sid, s.i, 0, s.rnd[0])])

    def at_(s, k, *x): return PLACE[(0 if x[0] == "sp" and not s.uses("own spare set") or x[0] == "mu" and not s.uses("own mask of a link") else k, *x)]
    def listed(s): return [H("sample", s.net.book[s.sid, j][:2]) for j in s.S] if s.uses("samples in the digest") else 0
    def nodes(s): return [H("node", s.net.book[s.sid, j][2]) for j in s.S] if s.uses("nodes in the digest") else 0
    def first(s, ct, cm): return H("view", s.dg, (ct, cm, s.nodes(), s.listed()))

    def keep(s):
        """The values under the listed samples and the leaves under the listed nodes, which the ideal claims and proofs read."""
        s.samples = {j: [x if x is None else x.copy() for x in s.net.book[s.sid, j][:2]] for j in s.S}
        s.leaves = {j: dict(s.net.book[s.sid, j][2]) for j in s.S}

    def weight_(s, d1, rnd): return int(res(1, P - 1, "link", H("seed", d1 if s.uses("digest in the seed") else s.sid, rnd))[0]) + 1
    def chi(s, j, c): return res(2 * M, Q, "chi", s.d1, j, c if s.uses("list in the hash") else 0).reshape(2, M)
    def true(s, j): return (s.samples[j][0] + turn3(s.b, s.samples[j][1]) - s.G.dot(inner(s.a, weight(s.S, j) * s.net.world[0][j]["f"][:RANK * DEG] % Q))) % Q

    def once(s):
        """The order of steps lets a second request for the list through, so that the mark which Upload clears is the test that refuses it."""
        s.turn(1, 2)
        s.need(one_list_for_a_run=not s.told)

    @step("ct", "cm")
    def test(s, ct, cm):
        s.once()
        s.need(own_commitment=cm.get(s.i) == [H("cm", s.sid, s.i, 0, s.rnd[0])])
        s.sum, s.cm, s.dg, s.told = (ct << CUT) + len(s.S) * 2 ** (CUT - 1), cm, s.sid, True
        s.keep()
        s.d1 = s.dg = s.first(ct, cm)
        b = res(3, Q, "beta", s.dg) * s.uses("beta")
        s.G, s.b = gmat(H("G", s.d1)), (b[0] * np.eye(3, dtype=object).astype(int) + b[1] * FRAME + b[2] * FRAME.dot(FRAME)) % Q
        s.c = (s.y + s.zeta[0] + turn3(s.b, s.zeta[1]) - s.G.dot(s.ax)) % Q
        return s.opening(0, 2), s.c

    def seal(s, c): return {h: s.tag(h, s.i, h, s.d1, c if s.uses("list under the tag") else 0) for h in s.o}

    @step("rnd", "tags", "cs", "seals")
    def multiply(s, rnd, tags, cs, seals):
        s.turn(2)
        s.need(own_piece=rnd.get(s.i) == s.rnd[0])
        s.total(0, rnd, tags)
        s.lam = s.weight_(s.d1, rnd)
        s.need(tag_on_opening=lambda: all(seals[j] == s.tag(j, j, s.i, s.d1, cs[j] if s.uses("list under the tag") else 0) for j in s.o))
        bad = {j for j in s.o if any(s.chi(j, cs[j]).dot(cs[j] - s.true(j)) % Q)} if s.keeps("claim on the list") else set()
        s.st["marks"] |= bad
        if bad:
            raise Refused("claim on the list")
        s.need(K3=lambda: sum(cen(sum(cs[j] for j in s.o) + s.zeta[0] + turn3(s.b, s.zeta[1]) + s.G.dot(s.sum - s.ct + s.pad), Q) ** 2) <= len(s.o) * B1)
        s.view({**cs, s.i: s.c})
        ow, pm, s.dg0 = pairs(s.ph, s.ph), s.gauss(SPM, len(PRODS) * DEG), s.dg
        X = (products(s.a, s.sum, s.f) - ow + pm + pairs(s.sum, s.sum) * (s.i == s.S[0]) + s.zs(len(PRODS) * DEG, Q, "product", s.dg)) % Q
        s.ps, s.at = slots(X - pm + ow), 3
        s.wait = [(k, {(x, x): 1}) for k in (0, 1) for x in SRC + ["r0"] * (not s.uses("no square of a mask"))] + [(k, f) for k in (0, 1) for f in forms(None, {}).values()]
        return dict(cy=(X << BITS) // Q, t=s.send(s.wait, "first"))

    def slot(s, k, x):
        u, v = (s.at_(k, *y) if isinstance(y, tuple) else s.at_(k, y) for y in x)
        return DEG * PRODS.index((u // DEG, v // DEG)) + u % DEG

    def own(s, k, x): return (s.i == s.S[0]) if x is None else s.sh[s.at_(k, x)] if isinstance(x, str) else s.sh[s.at_(k, *x)] if x[0] == "sp" else s.ps[s.slot(k, x)]
    def send(s, wait, *label): return (O(sum(c * s.own(k, x) for x, c in f.items()) for k, f in wait) + s.zs(len(wait), P, label, s.dg)) % P
    def lanes(s): return 2 + (s.early and s.uses("one more lane"))
    def forms(s, k): return forms(s.sq[k], s.known[k], not s.uses("own mask of a wire"))

    @step("t", "cy")
    def wires(s, t, cy):
        s.turn(3)
        for e, v in cy.items():
            s.ps[DEG * e:DEG * e + DEG] -= slots(Q * O(v))
        n = (len(t) - 4) // 2
        s.sq, s.known = {k: list(t[n * k:n * k + 4]) for k in (0, 1)}, {k: dict(r0=t[2 * n + 2 * k], r1=t[2 * n + 2 * k + 1]) for k in (0, 1)}
        s.need(C7=all(root(v) for k in (0, 1) for v in s.sq[k]))
        s.view(t)
        s.before, s.at = s.dg, 4
        s.wait = [(k, f) for k in (0, 1) for m, f in s.forms(k).items() if m not in s.known[k]]
        s.wait += [(k, {**{(("sp", l, i),) * 2: 1 for i in range(10)}, ("sp", l, 10): -1}) for k in (0, 1) for l in range(3)]
        return s.send(s.wait, "wires")

    def weights(s, k, seed):
        made = [lane(H(seed, k, l), s.forms(k), s.uses("pairs are weighed")) for l in range(s.lanes())]
        if None in made:
            raise Refused("pivot")
        return made

    def differences(s, k): return [(k, mix((1, f), (-1, {("sp", l, i): 1}))) for l, x in enumerate(s.made[k]) for i, f in enumerate(x[2])]

    @step("t")
    def last(s, t):
        s.turn(4)
        for k in (0, 1):
            s.known[k].update(zip(("m1", "m2", "m3", "w"), t[4 * k:4 * k + 4]))
        s.ss = {k: t[8 + 3 * k:11 + 3 * k] for k in (0, 1)}
        s.view(t)
        s.at, s.wait = 5, [(k, s.forms(k)["u"]) for k in (0, 1)]
        if s.early:
            s.made = {k: s.weights(k, s.dg if s.uses("weights after the wires") else s.before) for k in (0, 1)}
            s.wait += [(k, {"mu": 1, "u": s.lam}) for k in (0, 1)] + s.differences(0) + s.differences(1)
        return s.send(s.wait, "last")

    def score(s, k): return (s.leaf[k, "u"] + s.net.theta(s.sid, s.i, k)) % P

    @step("t", "k", "scores")
    def prove(s, t, k, scores):
        s.turn(5)
        if set(scores) != set(s.S):
            raise Refused("fields")
        for e in (0, 1):
            s.known[e]["u"] = t[e]
        s.view(t)
        s.need(own_score=scores[s.i] == s.score(k), window=LOW <= (t[k] + sum(scores.values())) % P < LOW + WIDTH)
        s.k, s.scores, s.link, s.at = k, scores, (s.leaf[k, "mu"] + s.lam * s.leaf[k, "u"]) % P, 6
        s.vw = s.net.views[s.sid, s.i] = H("V1", s.dg if s.uses("digest in the view") else 0, k, scores)
        if s.early:
            n = 10 * s.lanes()
            s.ell, s.df = t[2 + k], t[4 + n * k:4 + n * k + n]
            return s.link, None
        s.made = {k: s.weights(k, H(s.dg, scores))}
        return s.link, s.send(s.differences(k), "df")

    @step("links", "df")
    def answer(s, links, df):
        """The ideal Check on the true slots and one view, and ideal proofs of the T - 1 members before the party. It returns the label. The late form takes one round more for its Check."""
        s.turn(6)
        if set(links) != set(s.S) or len(s.df if s.early else df) != 10 * s.lanes():
            raise Refused("fields")
        k, a = s.k, s.net.slots(s)
        df, ell = (s.df, s.ell) if s.early else (df, sum(links.values()) % P)
        at = lambda f: sum(c * (1 if x is None else a[s.at_(k, x)] if isinstance(x, str) else a[s.at_(k, *x)]) for x, c in f.items()) % P
        ok, fs = all((at(f) - d) % P == 0 for (_, f), d in zip(s.differences(k), df)), s.forms(k)
        eq = True
        for l, (psi, on, _) in enumerate(s.made[k]):
            lf = sum(psi[m] * (s.known[k][m] - at({x: c for x, c in f.items() if not isinstance(x, tuple)})) for m, f in fs.items()) + sum(on[x] * v for x, v in zip(SRC, s.sq[k]))
            eq &= (lf - sum(2 * d * at({("sp", l, i): 1}) + d * d for i, d in enumerate(df[10 * l:10 * l + 10])) - at({("sp", l, 10): 1}) - s.ss[k][l]) % P == 0
        leaf, at_ = s.leaves.get, s.S.index(s.i)
        if not s.corrupt and any(s.net.views.get((s.sid, j)) != s.vw for j in s.o if j not in BAD):
            raise Refused("views")
        s.need(claims_on_forms=ok, lane=eq, claim_on_the_link=(at({"mu": 1, "u": s.lam}) - ell) % P == 0, own_link=links[s.i] == s.link,
               shares_sum_to_the_link=(sum(links.values()) - ell) % P == 0, proofs=all(links[j] == (leaf(j)[k, "mu"] + s.lam * leaf(j)[k, "u"]) % P and s.scores[j] == (leaf(j)[k, "u"] + s.net.theta(s.sid, j, k)) % P for j in [s.S[at_ - e] for e in range(1, T)]))
        return H("label", s.vw, links if s.uses("shares in the label") else 0)


class Run:
    def __init__(r, net, S, until=None, early=True, k=None, parties=None, nonces=None, **hook):
        net.world, net.book, net.views = getattr(net, "world", None) or deal(net), getattr(net, "book", {}), getattr(net, "views", {})
        net.slots, net.theta = lambda p: slots(r.phase(p)), lambda sid, j, k: H("theta", sid, j, k)[0] % 2
        r.net, r.S, r.hook, r.log, r.ok, r.k = net, S, hook, {}, False, k
        r.p = parties or {i: Short(net, i, net.world[0][i], i in BAD) for i in S}
        try:
            r.go(until, early, nonces)
        except StopIteration:
            pass

    def phase(r, p): return cen(p.sum - inner(p.a, r.net.world[1] % Q), Q)

    def all(r, name, msg, until):
        out = r.log[name] = {}
        for i in sorted(r.S, key=lambda i: i in BAD):
            out[i] = getattr(r.p[i], name)(**r.hook.get("to " + name, lambda r, i, m: m)(r, i, msg(i)))
        r.hook.get(name, lambda r, o: None)(r, out)
        if name == until or any(v is None for i, v in out.items() if i not in BAD):
            raise StopIteration
        return out

    def go(r, until, early, nonces):
        A, total = lambda name, msg: r.all(name, msg, until), lambda o: sum(o.values()) % P
        r.nonces = nonces or A("stocked", lambda i: {})
        up = A("upload", lambda i: dict(S=r.S, early=early, nonces=r.nonces))
        t = A("test", lambda i: dict(ct=sum(u["ct"] for u in up.values()), cm={j: up[j]["cm"] for j in r.S}))
        seals = {j: r.p[j].seal(t[j][1]) for j in r.S}
        pf = A("multiply", lambda i: dict(rnd={j: t[j][0][0] for j in r.S}, tags={j: t[j][0][1][i] for j in r.S if j != i}, cs={j: t[j][1] for j in r.S if j != i}, seals={j: seals[j][i] for j in r.S if j != i}))
        cy, lead = cut((sum(x["cy"] for x in pf.values()) * 2 + len(r.S) + 2**BITS) >> BITS + 1), r.p[r.S[0]]
        off = np.concatenate([slots(Q * x) for x in cy])
        r.first = (sum(x["t"] for x in pf.values()) - O(sum(off[lead.slot(k, x)] for x in f if isinstance(x, tuple)) for k, f in lead.wait)) % P
        r.wires = total(A("wires", lambda i: dict(t=r.first, cy={e: x for e, x in enumerate(cy) if r.S[e % len(r.S)] == i})))
        r.last = total(A("last", lambda i: dict(t=r.wires)))
        r.scores = {k: {j: r.p[j].score(k) for j in r.S} for k in (0, 1)}
        r.k = next((k for k in (0, 1) if LOW <= (r.last[k] + sum(r.scores[k].values())) % P < LOW + WIDTH), None) if r.k is None else r.k
        if r.k is None:
            raise StopIteration
        got = A("prove", lambda i: dict(t=r.last, k=r.k, scores=r.scores[r.k]))
        out = A("answer", lambda i: dict(links={j: x[0] for j, x in got.items()}, df=None if early else sum(x[1] for x in got.values()) % P))
        r.ok = len({x for i, x in out.items() if i not in BAD}) == 1

    def bits(r, k):
        a = r.net.slots(r.p[r.S[0]])
        return [int(a[PLACE[k, x]] <= P // 2) for x in SRC]

    def inside(r, k): return LOW <= value(r.bits(k)) + sum(r.net.theta(r.p[r.S[0]].sid, j, k) for j in r.S) < LOW + WIDTH

