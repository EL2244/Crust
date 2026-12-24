"""Three parties for smoothed_inputs_toy.py: the coarse and the fine form, on pair seeds and with own pieces.

Nunatak's adder, its check and its padded links are ideal. Tags on seeds and on eta are keyed hashes, and tags on the low part are linear, with three rows.
"""
from _rounding_world import *


class Prep:
    """The dealt adder. It takes the dealer's sum and piece C from both signers, and gives the top under the masks eta. An honest co-holder fixes its piece."""

    def __init__(a): a.at, a.box = {}, {}
    def enter(a, rid, role, value): a.at.setdefault(rid, {})[role] = value

    def top(a, rid, b, extra):
        x = a.at[rid]
        if len(x) < 3 or (x["E1"] != x["E2"]).any():
            raise Refused("adder")
        return ((x["D"][0] + x["E1"] + extra) % 2**(b + 4) >> b) + x["D"][1]

    def seal(a, key, *body):
        a.box[H(key, body)] = key, body
        return H(key, body)

    def unseal(a, key, name):
        if not isinstance(name, bytes) or a.box.get(name, (0,))[0] != key:
            raise Refused("link")
        return a.box[name][1]


def eta(seed): return draw("eta", seed).integers(0, 16, (6, 256))
def linear(key, x): return (key * ntt(x) % Q).sum(1) % Q      # for each row of the tag and each slot


class Trio(Host):
    def roles(s, d, S, roles, makers): s.need(three_roles=sorted(roles) == [1, 2, 3] and sorted(roles[1:]) == list(S))
    def counts(s, S): return s.j in S or s.keeps("dealer counts")
    def seed(s, b, l, *label): return flow(48, s.key(s.rec(b.kid), b.kid, l), b.rid, label)
    def tagkey(s, b, l, k): r = draw(s.seed(b, l, "tag", k)); return r.integers(0, Q, (3, 6, 256)), r.integers(0, Q, 3), r.integers(0, Q, (3, 256))

    def piece(s, b, r, l, k, C):
        """The point of the circle, or the index, of the piece with l, and its nonce on pair seeds."""
        g, d = draw(s.seed(b, l, "piece", k)), b.d
        if "own" in d["form"]:
            return g.integers(0, 16 * Q if b.fine else 2**(d["b"] + 4), (6, 256)), None
        y = gauss(g, d["sy"], (5, 256))
        W = (image(r["A"], y) + gauss(g, d["sn"], (6, 256))) % Q
        return (16 * W + g.integers(0, 16, (6, 256)) + 8 * G * C) % (16 * Q) if b.fine else index(W, d["b"] + 4, C), y

    @step("kid", "S", "K", "roles", "entries")
    def prepare(s, kid, S, K, roles, entries):
        b, r = s.join(kid, S, K, roles, entries, None, None)
        d, (D, E1, E2) = b.d, roles
        b.fine, own, b.role, n = "fine" in d["form"], "own" in d["form"], getattr(s, "act", None) or ("D", "E1", "E2")[roles.index(s.j)], d["b"] + 4
        b.makers, deals = (D,) + b.S, b.role == "D"      # the dealer is the helper
        b.mate, idx = E1 + E2 - s.j, lambda X: (X << d["b"]) // Q if b.fine else X
        ends = dict(D=(E1, E2), E1=(D, E2), E2=(D, E1))[b.role]
        b.pc = [[s.piece(b, r, l, k, not deals and i == 1) for i, l in enumerate(ends)] for k in range(K)]
        out = dict(rid=b.rid, delta=None)
        if own:
            y = gauss(s.net.rng, d["sy"], (K, 5, 256))
            b.W = (image(r["A"], y) + gauss(s.net.rng, d["sn"], (K, 6, 256))) % Q
            out["delta"] = [s.hand(b, r, k, y[k]) for k in range(K)] if deals else None
        if own and b.fine:      # terms under pads that sum to zero over the three
            pads = sum((1 if s.j < l else -1) * draw(s.seed(b, l, "term")).integers(0, Q, (K, 6, 256)) for l in ends)
            less = np.array([p[0][0] // 16 + p[1][0] // 16 if deals else p[1][0] // 16 * (s.j == E1) for p in b.pc])
            out["term"] = (b.W + pads - less) % Q >> 13
        elif own and not deals:
            mine = (index(b.W, n, s.j == 1) - np.array([p[0][0] for p in b.pc])) % 2**n
            b.mine, out["term"] = mine, s.net.prep.seal(s.seed(b, b.mate, "index"), s.j, mine) if s.uses("pad on indices") else mine
        if not deals:
            b.token = {k: Box(y=y[k] if own else b.pc[k][0][1] + b.pc[k][1][1], yB=None if own else b.pc[k][0][1]) for k in range(K)}
            return out
        a = np.array([idx(p[0][0]) + idx(p[1][0]) for p in b.pc]) + (index(b.W, n, s.j == 1) if own and not b.fine else 0)
        s.net.prep.enter(b.rid, "D", (a, np.array([eta(s.seed(b, E1, "eta", k)) + eta(s.seed(b, E2, "eta", k)) for k in range(K)])))
        for i, (to, other) in enumerate((ends, ends[::-1])):
            tags = [flow(32, s.seed(b, other, "eta tag", k), s.body(b, s.seed(b, to, "eta", k))) for k in range(K)]
            for k in range(K if b.fine else 0):
                key, mask, masks = s.tagkey(b, other, k)
                tags[k] = tags[k], (linear(key, b.pc[k][i][0] % Q).sum(1) + mask) % Q, (linear(key, r["pieces"][to][1]) + masks) % Q
            out[to] = s.net.prep.seal(s.seed(b, to, "deal"), tags)
        return out

    def body(s, b, seed): return eta(seed) if b.fine else seed

    @step("rid", "dealt", "terms")
    def deliver(s, rid, dealt, terms):
        b = s.batch[rid]
        d, n = b.d, b.d["b"] + 4
        s.need(one_delivery=not hasattr(b, "C"))
        b.tags = s.net.prep.unseal(s.seed(b, b.roles[0], "deal"), dealt)[0]
        C = np.array([p[1][0] for p in b.pc])
        if "own" in d["form"] and b.fine:
            C = (C + 16 * sum((x << 13) + 4096 for x in terms.values()) + 8 * G) % (16 * Q)
        elif "own" in d["form"]:
            C = b.mine + (s.net.prep.unseal(s.seed(b, b.mate, "index"), terms[b.mate])[1] if s.uses("pad on indices") else terms[b.mate])
        b.C = C
        s.net.prep.enter(rid, b.role, (C << d["b"]) // Q if b.fine else C)
        return True

    @step("rid")
    def close(s, rid):
        b = s.batch[rid]
        b.hat, b.passed, b.said = s.net.prep.top(rid, b.d["b"], 1 if b.fine else 2**(b.d["b"] - 1)), True, {}
        return True

    def mac(s, b, k, Mp, n, body):
        return flow(32, s.seed(b, b.mate, "mac"), k, Mp if s.uses("message in MAC") else 0, n, 2 - n % 2, body if s.uses("body in MAC") else 0, b.said.get(k, []) if s.uses("history in MAC") else 0)

    def say(s, b, k, n, **body):
        mac = s.mac(b, k, b.bound[k], n, body)
        b.said.setdefault(k, []).append(body)
        return dict(body=body, mac=mac)

    def hear(s, b, k, Mp, n, body, mac):
        s.need(role=b.role == ("E1", "E2")[n % 2])
        s.ends(b, MAC=mac == s.mac(b, k, Mp, n, body))
        b.said.setdefault(k, []).append(body)

    def top(s, b, r, k, body, Mp):
        s.ends(b, eta_tag=body["tag"] == flow(32, s.seed(b, b.roles[0], "eta tag", k), body["eta"]))
        t = b.token[k]
        t.w1 = (b.hat[k] - eta(s.seed(b, b.roles[0], "eta", k)) - (body["eta"] if b.fine else eta(body["eta"]))) % 16
        t.ct, t.c = ball(mu_of(r, Mp), t.w1)
        s.did.append(Box(rid=b.rid, k=k, w1=t.w1, c=t.c, step="top"))
        return t, dict(eta=s.body(b, s.seed(b, b.roles[0], "eta", k)), tag=b.tags[k][0] if b.fine else b.tags[k])

    def low(s, b, r, k, i):
        """The low part of the piece with the dealer (0) or of piece C (1)."""
        return ((b.pc[k][0][0] if i == 0 else b.C[k]) - 16 * intt(ntt(b.token[k].c) * ntt(r["pieces"][(b.roles[0], b.mate)[i]][1]) % Q)) % Q

    def shown(s, b, r, k): return dict(psi=s.low(b, r, k, 0), tau=(b.tags[k][1] - 16 * (ntt(b.token[k].c) * b.tags[k][2] % Q).sum(1)) % Q)

    def passes(s, b, r, k, body):
        key, mask, masks = s.tagkey(b, b.roles[0], k)
        s.ends(b, low_tag_of_three=((linear(key, body["psi"]).sum(1) + mask - 16 * (ntt(b.token[k].c) * masks % Q).sum(1)) % Q == body["tau"]).all())
        psi, edge = (body["psi"] + s.low(b, r, k, 0) + s.low(b, r, k, 1)) % Q, -(-Q >> b.d["b"]) + 16 * MARGIN
        return psi.min() >= edge and psi.max() < Q - edge

    def mine(s, b, r, k, second):
        """The part of z of a signer, modulo the prime. It erases the token."""
        t = b.token.pop(k) if s.keeps("erase") else b.token[k]
        y = (t.yB if second else t.y) if t.yB is not None else t.y + pad("hand", s.key(r, b.kid, b.roles[0]), b.rid, k, b.roles[0], s.j)
        return (y + turn(t.c, r["pieces"][b.roles[0]][0] + (0 if second else r["pieces"][b.mate][0]), PR)) % PR

    @step("rid", "k", "Mp")
    def one(s, rid, k, Mp):
        b, r = s.held(rid, k)
        s.need(role=b.role == "E1")
        s.bind(b, k, Mp)
        return s.say(b, k, 1, eta=s.body(b, s.seed(b, b.roles[0], "eta", k)), tag=b.tags[k][0] if b.fine else b.tags[k])

    @step("rid", "k", "Mp", "body", "mac")
    def two(s, rid, k, Mp, body, mac):
        b, r = s.held(rid, k)
        s.bind(b, k, Mp)
        s.hear(b, k, Mp, 1, body, mac)
        t, out = s.top(b, r, k, body, Mp)
        if b.fine:
            return s.say(b, k, 2, **out, bits=s.low(b, r, k, 0) >> 7)
        if b.d["form"] == "own":
            return s.say(b, k, 2, **out) | dict(z=s.respond(b, r, k, Mp, t.ct, t.c, b.S))
        return s.say(b, k, 2, **out, z=s.mine(b, r, k, True))

    @step("rid", "k", "body", "mac", "Mp?")
    def three(s, rid, k, body, mac, Mp=None):
        b, r = s.held(rid, k)
        s.hear(b, k, b.bound[k], 2, body, mac)
        Mp = b.bound[k] if s.uses("bound message") or Mp is None else Mp
        t, _ = s.top(b, r, k, body, Mp)
        if b.fine:
            return s.say(b, k, 3, **s.shown(b, r, k))
        return dict(z=s.respond(b, r, k, Mp, t.ct, t.c, b.S) if b.d["form"] == "own" else (s.mine(b, r, k, False) + body["z"]) % PR, w1=t.w1)

    @step("rid", "k", "body", "mac")
    def four(s, rid, k, body, mac):
        b, r = s.held(rid, k)
        s.hear(b, k, b.bound[k], 3, body, mac)
        if not s.passes(b, r, k, body) and s.keeps("own window"):
            return b.token.pop(k) and "closed"
        out, z = s.shown(b, r, k), s.mine(b, r, k, True)
        return s.say(b, k, 4, **out, z=s.net.prep.seal(s.seed(b, b.mate, "z", k), z) if s.uses("pad on z") else z)

    @step("rid", "k", "body", "mac")
    def five(s, rid, k, body, mac):
        b, r = s.held(rid, k)
        s.hear(b, k, b.bound[k], 4, body, mac)
        if not s.passes(b, r, k, body) and s.keeps("own window"):
            return b.token.pop(k) and "closed"
        z, w1 = s.net.prep.unseal(s.seed(b, b.mate, "z", k), body["z"])[0] if s.uses("pad on z") else body["z"], b.token[k].w1
        return dict(z=(s.mine(b, r, k, False) + z) % PR, w1=w1)


class Three(World):
    kind = Trio

    def __init__(w, net, form_, C, **more):
        net.prep = Prep()
        super().__init__(net, describe(3, 2, 1, form_, **more), C)

    def deal(w, seeds):
        deals, key = deal(w.net, w.d)
        rng, two = w.net.rng, list(combinations((1, 2, 3), 2))
        if w.d["form"] == "pairs":
            pc = {x: (gauss(rng, 64, (5, 256)), gauss(rng, 20, (6, 256))) for x in two}
            key.s1, key.s2 = (sum(v[i] for v in pc.values()) for i in (0, 1))
        else:
            key.s2 = rng.integers(-4, 5, (6, 256)) if "fine" in w.d["form"] else key.s2
            pc = {x: (rng.integers(0, PR, (5, 256)), rng.integers(0, Q, (6, 256))) for x in two[1:]}
            pc[two[0]] = ((key.s1 - sum(v[0] for v in pc.values())) % PR, (key.s2 - sum(v[1] for v in pc.values())) % Q)
        key.t = (image(M.expand_a(key.rho), key.s1) + key.s2) % Q
        for j, m in deals.items():
            m["t"], m["keys"]["pieces"] = key.t, {sum(x) - j: v for x, v in pc.items() if j in x}
        return send(w.net, deals), key

    def request(w, roles, K=1, count=None, S=None):
        S = S or tuple(sorted(roles[1:]))
        return super().request(S, K, count=count) | dict(roles=tuple(roles))

    def roles(w, S, makers=None): return {}

    def batch(w, req):
        got = {j: p.prepare(**req) for j, p in w.p.items()}
        if None in got.values():
            return None
        (D, E1, E2), rid = req["roles"], got[1]["rid"]
        terms = {j: g["term"] for j, g in got.items() if "term" in g}
        ok = all([w.p[j].deliver(rid=rid, dealt=got[D].get(j), terms=terms) for j in (E1, E2)]) and all([w.p[j].close(rid=rid) for j in (E1, E2)])
        return Box(rid=rid, roles=req["roles"], S=req["S"], got=got, terms=terms) if ok else None

    def run(w, a, k, M1, M2=None, lie=lambda n, m: m, **late):
        """The steps after the message. lie may change each message. Gives z, or None."""
        (D, E1, E2), a.sent = a.roles, {}
        m = dict(Mp=M1)
        for n, name in enumerate(("one", "two", "three", "four", "five")[:5 if "fine" in w.d["form"] else 3], 1):
            out = getattr(w.p[(E2, E1)[n % 2]], name)(rid=a.rid, k=k, **m, **(late if n == 3 else {}))
            if not isinstance(out, dict):
                return None
            a.sent[n] = out = lie(n, out)
            m = {x: out[x] for x in ("body", "mac") if x in out} | (dict(Mp=M2 or M1) if n == 1 else {})
        a.w1, parts = out["w1"] if "w1" in out else w.p[E1].did[-1].w1, [x["z"] for x in a.sent.values() if "z" in x]
        return centre(sum(parts) + (a.got[D]["delta"][k] if a.got[D]["delta"] else 0), PR)

    def sign(w, roles, msg):
        while (a := w.batch(w.request(roles, 2))):
            if any(w.valid(w.run(a, k, w.agree(msg)), getattr(a, "w1", None), msg) for k in range(2)):
                return True

    def remac(w, a, j, k, n, Mp, **change):
        """A corrupt signer changes its message and forms the MAC again."""
        def lie(at, m):
            if at != n:
                return m
            p = w.p[j]
            b = p.batch[a.rid]
            b.said[k].pop()
            return m | p.say(b, k, n, **m["body"] | {x: f(m["body"]) for x, f in change.items()})
        return lie


def crossed(net):
    """The dealer cheats. One signer approves a and the other b, and the dealer swaps the challenge in z of piece B."""
    w = Three(net, "pairs", (1,), L=9)
    for k in range(4):
        a = w.batch(w.request((1, 2, 3)))
        z = w.run(a, 0, w.agree(b"a", [2]), w.agree(b"b", [3]))
        if z is not None and w.valid(z + times(w.p[2].did[-1].c - w.p[3].did[-1].c, w.p[1].rec(w.kid)["pieces"][3][0]), a.w1, b"a"):
            return True


def replay(net, how):
    """One nonce from pair seeds meets two challenges: by a recorded request after a restore, or by a second step 2."""
    w = Three(net, "pairs", (1,) if how == "nonce" else (2,))
    back, req, z = {j: p.disk.at for j, p in w.p.items()}, w.request((1, 2, 3)), []
    a = w.batch(req)
    for m in (b"a", b"b"):
        x = a and w.run(a, 0, w.agree(m))
        if x is None:
            return False
        z.append((x, w.p[3].did[-1].c))
        if how == "nonce":
            w.restart(w.all, back)
            a = w.batch(req)
    return w.divides(z[0][0] - z[1][0], z[0][1] - z[1][1], w.key.s1)


def masks(net, who):
    """A corrupt signer shows a false eta. The second signer picks among 600 seeds after w1 shows."""
    w = Three(net, "pairs", (who,))
    a, Mp = w.batch(w.request((1, 2, 3), 2)), w.agree(b"m")
    for k in range(2):
        p = w.p[who]
        best = lambda m: max((flow(48, k, i) for i in range(600)), key=lambda x: power(ball(mu_of(w.rec, Mp), (p.did[-1].w1 + eta(m["eta"]) - eta(x)) % 16)[1]))
        z = w.run(a, k, Mp, lie=w.remac(a, who, k, who - 1, Mp, eta=best if who == 3 else lambda m: bytes(48)))
        if who == 2:
            return bool(w.did("top")) and 2 in a.sent
        if z is None or power(w.p[2].did[-1].c) < 245:
            return False
    return True


def relayed(net):
    """A corrupt dealer puts another seed of eta into the second message, under the tag key that it holds. True if the first signer answers on a false w1."""
    w = Three(net, "pairs", (1,))
    a, x = w.batch(w.request((1, 2, 3))), net.rng.bytes(48)
    tag = flow(32, w.p[1].seed(w.p[1].batch[a.rid], 2, "eta tag", 0), x)
    z = w.run(a, 0, w.agree(b"m"), lie=lambda n, m: m | dict(body=m["body"] | dict(eta=x, tag=tag)) if n == 2 else m)
    return z is not None and (w.p[2].did[-1].w1 != w.p[3].did[-1].w1).any()


def last(net):
    """The last step takes another message, beside a corrupt second signer."""
    w = Three(net, "pairs", (3,), L=9)
    for k in range(4):
        a, evil = w.batch(w.request((1, 2, 3))), form(b"", b"evil")
        b, s1 = lambda: w.p[3].batch[a.rid], w.p[3].rec(w.kid)["pieces"][1][0]
        fix = lambda m: (m["z"] + times(ball(mu_of(w.rec, evil), w.p[3].did[-1].w1)[1] - w.p[3].did[-1].c, s1)) % PR
        if w.valid(w.run(a, 0, w.agree(b"fine"), lie=w.remac(a, 3, 0, 2, None, z=fix), Mp=evil), getattr(a, "w1", None), b"evil"):
            return True


def reads(net, how):
    """A corrupt dealer reads the indices of both signers, or the piece of the second signer."""
    w = Three(net, "own" if how == "index" else "own fine", (1,), L=40)
    while (a := w.batch(w.request((1, 2, 3), 2))):
        D = w.p[1].batch[a.rid]
        for k in range(2):
            y = w.p[3].batch[a.rid].token[k].y
            if not w.opens(w.run(a, k, w.agree(b"m"))):
                continue
            if how == "index":
                return all(isinstance(a.terms[j], np.ndarray) and ((a.terms[j][k] + D.pc[k][j - 2][0] - index(w.p[j].batch[a.rid].W[k], 11, False)) % 2**11 == 0).all() for j in (2, 3))
            z, r = a.sent[4]["body"]["z"], w.p[1].rec(w.kid)
            return isinstance(z, np.ndarray) and (centre(z - pad("hand", w.p[1].key(r, w.kid, 3), a.rid, k, 1, 3) - turn(w.p[3].did[-1].c, r["pieces"][3][0], PR), PR) == y).all()


def outside(net, how):
    """The fine form on pair seeds. An honest signer releases although the true low part lies outside the window."""
    C = dict(first=2, second=3, dealer=1, own1=3, own2=2)[how]
    w = Three(net, "pairs fine", (C,), L=40)
    edge = 128 + 16 * MARGIN
    for n in range(6):
        a = w.batch(w.request((1, 2, 3), 2))
        for k in range(2):
            Mp, p = w.agree(b"%d %d" % (n, k)), w.p[C]
            true = lambda: sum(w.p[j].low(w.p[j].batch[a.rid], w.p[j].rec(w.kid), k, i) for j, i in ((2, 0), (2, 1), (3, 0))) % Q
            see = {}

            def lie(at, m):
                if at == 3:
                    see["psi"] = true()
                if how in ("first", "second") and at == (3 if C == 2 else 4):      # the first signer has the top bits of the part that it lacks, and the second has all of it
                    b, other = p.batch[a.rid], a.sent[2]["body"]["bits"] << 7 if C == 2 else a.sent[3]["body"]["psi"]
                    near = (other + p.low(b, p.rec(w.kid), k, 0) + p.low(b, p.rec(w.kid), k, 1)) % Q
                    return w.remac(a, C, k, at, Mp, psi=lambda x: (x["psi"] + np.clip(near, edge, Q - edge - 129) - near) % Q)(at, m)
                if how == "dealer" and at in (3, 4):      # the dealer shifts both low parts, under tag keys that it holds
                    key = p.tagkey(p.batch[a.rid], 6 - at, k)[0]
                    return m | dict(body=m["body"] | dict(psi=(m["body"]["psi"] + 6000) % Q, tau=(m["body"]["tau"] + linear(key, np.full((6, 256), 6000)).sum(1)) % Q))
                return m
            z = w.run(a, k, Mp, lie=lie)
            if (4 if C == 2 else 5) in a.sent and (see["psi"].min() < edge or see["psi"].max() >= Q - edge):
                return True


def redeliver(net):
    """Own pieces, the fine form. Other terms are delivered after the close. True if a signer releases although the true low part lies outside the window."""
    w, edge = Three(net, "own fine", (), L=60), 128 + 16 * MARGIN
    for n in range(12):
        a = w.batch(w.request((1, 2, 3), 2))
        C = w.p[2].batch[a.rid].C.copy()
        if None in [w.p[j].deliver(rid=a.rid, dealt=a.got[1][j], terms={i: (x + (i == 1)) % 1024 for i, x in a.terms.items()}) for j in (2, 3)]:
            return False
        for k in range(2):
            if w.opens(w.run(a, k, w.agree(b"%d %d" % (n, k)))):
                psi = (a.sent[3]["body"]["psi"] + a.sent[4]["body"]["psi"] + C[k] - 16 * intt(ntt(w.p[2].did[-1].c) * ntt(w.p[2].rec(w.kid)["pieces"][3][1]) % Q)) % Q
                if psi.min() < edge or psi.max() >= Q - edge:
                    return True


def turns(net):
    """The cheater signs with each honest party in turn, and the other one deals. True if more than L sums open."""
    w, shown = Three(net, "pairs", (3,)), 0
    for roles in ((1, 2, 3), (2, 1, 3)):
        req = w.request(roles, 4)
        req["entries"] |= {j: (req["entries"][j][0], 0) for j in (3, roles[0])}
        a = w.batch(req)
        shown += sum(w.opens(w.run(a, k, w.agree(b"%d" % k))) for k in range(4)) if a else 0
    return shown > 4


def cast(net):
    """Own pieces. The cheater is dealer and first signer at once, and the third party takes no step. True if a sum opens on one honest piece."""
    w = Three(net, "own", (1,))
    req, D = w.request((1, 1, 3), S=(1, 3)), Trio(net, 1, w.p[1].disk, True)
    w.p[1].act = "E1"
    got = {0: D.prepare(**req), 1: w.p[1].prepare(**req), 3: w.p[3].prepare(**req)}
    if got[3] is None:
        return False
    rid, terms = got[0]["rid"], {j: got[j]["term"] for j in (1, 3)}
    [w.p[j].deliver(rid=rid, dealt=got[0][j], terms=terms) for j in (1, 3)], [w.p[j].close(rid=rid) for j in (1, 3)]
    return w.opens(w.run(Box(rid=rid, roles=(1, 1, 3), got={1: dict(delta=None)}), 0, w.agree(b"m")))


def swapped(net):
    """The signers take each other's steps, beside a corrupt dealer. True if a signature on a message of one approval results."""
    w = Three(net, "pairs", (1,), L=9)
    for k in range(4):
        a = w.batch(w.request((1, 2, 3)))
        a.roles = (1, 3, 2)
        z = w.run(a, 0, w.agree(b"a", [3]), w.agree(b"b", [2]))
        if any(w.valid(z, getattr(a, "w1", None), m) for m in (b"a", b"b")):
            return True


def three():
    P_ = lambda f, *a: [lambda net: f(net, *a)]
    table = (("message in MAC", "three parties, the message in the MAC: a forgery", P_(crossed)), ("nonce", "the own nonce, on pair seeds: the key shows", P_(replay, "nonce")),
             ("unbound, erase", "a token binds once and is erased, on pair seeds: the same", P_(replay, "twice")), ("eta tag", "the tag on the second seed: the challenge is picked", P_(masks, 3)),
             ("eta tag", "the tag on the first seed: a false w1 is answered", P_(masks, 2)), ("body in MAC", "the body in the MAC: the same, by the dealer", P_(relayed)), ("bound message", "M' from the token at the last step: a forgery", P_(last)),
             ("dealer counts", "the dealer counts: the count passes L", P_(turns)), ("pad on indices", "the pad on the indices: the dealer reads them", P_(reads, "index")),
             ("pad on z", "the pad on the response: the dealer reads a piece", P_(reads, "z")), ("low tag of three", "the tags on low parts: a refused attempt is released", P_(outside, "first") + P_(outside, "second")),
             ("body in MAC, history in MAC", "the body and the history in the MAC: the same, by the dealer", P_(outside, "dealer")), ("one delivery", "terms are taken once: the same", P_(redeliver)),
             ("own window", "each signer tests the window: the same", P_(outside, "own1") + P_(outside, "own2")),
             ("MAC", "the MAC: a forgery", P_(crossed)), ("three roles", "three distinct roles: a sum opens on one honest piece where the row counts two", P_(cast)))
    return table, (("role", "the steps of a role among three", P_(swapped)), ("history in MAC", "the history in the MAC alone", P_(outside, "dealer") + P_(relayed)))
