"""Signing for pingo_variants_inputs.py: five signers, three active in each block, with link keys and with a mask for each attempt.

The steps are those of the full form, with veils and the echo but with no radii, and periods of links have no number. The key is dealt. Nonces, veils, cells, masks, locks and responses have full size, and there is no rejection, window or steering.
The engine has two products and an ideal check. A direction has eight entries, a score is its inner product with signs of the challenge, and the relation is ideal.
"""
from _pingo_variants import *

P, S, K, WIDE = 2 ** 61 - 1, (1, 2, 3, 4, 5), 2, np.repeat([60000, 4000], [5, 6])[:, None]
SETS = list(combinations(S, F))
num = lambda *a, size=16: int.from_bytes(h(*a, size=size), "little")
side = lambda i, j: 1 if j > i else -1
active = lambda b: tuple(S[(b + t) % 5] for t in range(3))
vector = lambda rows, *a: rng(*a).integers(0, Q, (rows, 256))
signs = lambda c: [1 - 2 * (x & 1) for x in h("signs", c, size=8)]


def weight(xs, x, at):
    out = 1
    for y in xs:
        out = out if y == x else out * (at - y) * pow(x - y, -1, P) % P
    return out


def coins(net, own, draw, j, i, ek):
    net.met.update(("coins number", "coins key"))
    return h("link coins", own, draw, j, i if "coins number" not in net.drop else 0, ek if "coins key" not in net.drop else 0, size=32)


def mac(net, pair, j, i, ct):
    net.met.update(("mac ends", "mac covers"))
    return h("link mac", pair, (j, i) if "mac ends" not in net.drop else 0, ct if "mac covers" not in net.drop else 0, size=32)


def link(net, pair, i, j, out, got):
    """The key of the pair at i. out and got are a ciphertext with its secret, to j and from j."""
    keep = lambda rule, x: net.met.add(rule) or (x if rule not in net.drop else 0)
    up, down = (out, got) if i < j else (got, out)
    return h("link", up[1], keep("both secrets", down[1]), keep("pair key in link", pair), keep("numbers in link", sorted((i, j))), keep("ciphertexts in link", (up[0], down[0])), size=32)


def content(tr, b, mu, cms, padded): return h("content", tr, b, mu, cms, h("sum", padded))
def cover(ct, j, i, g): return h("cover", ct, j, i, g, size=48)
def seal(ct, k, i, passes): return h("seal", ct, k, i, passes, size=32 + 128 + 64 * K + 16)
def pad(pid, b, i, tr, sd): return h("commit", pid, b, i, tr, sd), rng("pad", pid, b, i, tr, sd).integers(0, 1024, (K, 6, 256))
def entries(proof): return [int.from_bytes(proof[32 + 16 * t:48 + 16 * t], "little", signed=True) for t in range(8)]


def picks(pid, b, tr, mu, padded, sds):
    cells = (padded - sum(pad(pid, b, i, tr, sd)[1] for i, sd in sds.items())) % 1024
    return [(w1, *ml.challenge(mu, w1)) for w1 in ml.high((8184 * cells + 4092 * 3) % Q)]


class Group:
    def __init__(g, net, use, corrupt=()):
        r, g.net, g.use = net.rng, net, use
        rho, piece, sets, pairs = r.bytes(32), {U: r.integers(-4, 5, (11, 256)) for U in SETS}, {U: r.bytes(32) for U in SETS}, {p: r.bytes(32) for p in combinations(S, 2)}
        g.A, kem = ml.expand_a(rho), {i: net.pair("kem") for i in S}
        g.t1 = ml.power2round(image(g.A, sum(piece.values())))[0]
        g.pk, g.eks, net.sets, net.good = rho + ml.pack(g.t1, 10), {i: x[1] for i, x in kem.items()}, sets, set(S) - set(corrupt)
        g.host = {i: Host(net, i, dict(use=use, pk=g.pk, own=r.bytes(32), dk=kem[i][0], eks=g.eks, pair={sum(p) - i: x for p, x in pairs.items() if i in p},
                                       sets={U: x for U, x in sets.items() if i not in U}, piece={U: x[:5] for U, x in piece.items() if i not in U}), i in corrupt) for i in S}

    def close(g, i):
        """The timer of party i ends its period."""
        for p in g.host[i].live:
            p.close()


def truth(net, label, *name): return [sum(num(label, x, U, name, t) for U, x in net.sets.items()) % P for t in range(name[-1])]


class Signer(Process):
    others = property(lambda s: [j for j in S if j != s.name])
    store = property(lambda s: s.host.store)

    # Links.
    @step("eks?")
    def offer(s, eks=None):
        m, n, i = s.mem, s.net, s.name
        s.must("sent" not in m)
        eks, draw = s.store["eks"] if s.forms("keys listed") or eks is None else eks, s.host.draw(32)
        cs = {j: coins(n, s.store["own"], draw, i, j, eks[j]) for j in s.others}
        made = {j: n.encaps(eks[j], c) for j, c in cs.items()}
        m.update(sent={j: x[0] for j, x in made.items()}, wait={j: x[1] for j, x in made.items()}, got={}, links={})
        s.forms("erase draw") or m.update(draw=draw)
        s.forms("erase link coins") or m.update(coins=cs)
        return {j: (ct, mac(n, s.store["pair"][j], i, j, ct)) for j, ct in m["sent"].items()}

    @step("j", "ct", "tag")
    def take(s, j, ct, tag):
        m, n, i = s.mem, s.net, s.name
        s.must("sent" in m, j in s.others, len(ct) == 32)
        s.need(none_after="string" not in m, one_each=j not in m["got"], mac=tag == mac(n, s.store["pair"][j], j, i, ct))
        if s.forms("keys kept") and "string" in m:      # the pool keeps the keys of step 1
            return True
        mine = m.get("wait", {}).get(j) or m.get("kept", {}).get(j)
        s.must(mine)      # a link needs the own secret
        m["got"][j] = ct
        m["links"][j] = link(n, s.store["pair"][j], i, j, (m["sent"][j], mine), (ct, n.decaps(s.store["dk"], ct)))
        s.forms("erase at link") or m.setdefault("kept", {}).update({j: mine})      # until the end of the period
        s.forms("erase link secrets") or m.setdefault("left", {}).update({j: mine})      # also past it
        m["wait"].pop(j, None)
        return True

    def close(s):
        m = s.mem
        if "string" in m:
            s.mem = {} if s.forms("pools end") else m
            return
        m.pop("kept", None)
        s.forms("erase keys") and m.pop("links", None)
        s.forms("erase waiting") and m.pop("wait", None)
        if s.forms("period ends all"):
            m.pop("sent", None), m.pop("got", None)

    def fork(s):
        assert "string" not in s.mem
        return Signer(s.host, copy.deepcopy(s.mem))

    def key(s, j, rule):
        """The link key toward j. A key that is not held refuses the step. With this refusal dropped an erased key reads as zeros, and the pair key stands for one that was never made."""
        if "links" not in s.mem["use"] or not s.forms(rule):
            return s.store["pair"][j]
        if not s.forms("keys kept"):      # the pool reads the newest links of its host
            for p in reversed(s.host.live):
                if "string" not in p.mem and "sent" in p.mem and j in p.mem.get("links", {}):
                    return p.mem["links"][j]
        s.need(key_held=j in s.mem.get("links", {}))
        if j in s.mem.get("links", {}):
            return s.mem["links"][j]
        return bytes(32) if j in s.mem.get("got", ()) else s.store["pair"][j]

    def tag(s, label, a, b, *x): return h(label, s.key(a + b - s.name, "link " + label), x, a, b, size=32)
    def toward(s, label, *x): return [s.tag(label, j, s.name, *x) for j in s.others]
    def point(s, label, *name, without=0): return [sum(weight((0, *U), 0, s.name) * num(label, x, U, name, t) for U, x in s.store["sets"].items() if without not in U) % P for t in range(name[-1])]
    def zero(s, rule, t, *name): return sum(side(s.name, j) * num("pad", s.key(j, rule), name, t) for j in s.others)
    def approve(s, msg): s.mem.setdefault("yes", set()).add(msg)

    # The pool.
    @step("B", "use?")
    def one(s, B, use=None):
        m, told = s.mem, s.store["use"] if use is None else use
        s.turn(None, "list")
        pick = lambda word, rule: word in (s.store["use"] if s.forms(rule) else told)
        m["use"], m["B"] = [w for w, r in (("links", "variant links"), ("masks", "form mask")) if pick(w, r)], B
        L = None
        if "links" in m["use"]:
            s.must("sent" in m)
            s.need(both_held=sorted(m["got"]) == sorted(m.get("links", ())) == s.others)
            L = (m["sent"], m["got"]) if s.forms("list in string") else None
        m["string"] = s.holds(h("fresh", s.store["own"], s.name, s.host.draw(64), L, size=32))
        return s.done(m["string"])

    @step("strings")
    def listed(s, strings):
        m = s.mem
        s.turn("list", "second")
        s.must(len(strings) == 5, strings[s.name - 1] == m["string"])
        m["pid"] = h("pool", s.store["pk"], m["B"], strings)
        s.corrupt or s.net.names.update({m["pid"]: [(j, x) for j, x in zip(S, strings) if j in s.net.good]})
        u, v, r = (s.point(x, m["pid"], K * m["B"]) for x in "uvr")
        return s.done([(weight(S, s.name, 0) * (a * b + c) + s.zero("link engine", t, m["pid"])) % P for t, (a, b, c) in enumerate(zip(u, v, r))])

    @step("z")
    def second(s, z):
        m = s.mem
        s.turn("second", "roots")
        s.must(len(z) == K * m["B"], all(0 <= x < P for x in z))
        e, r, w = (s.point(x, m["pid"], K * m["B"]) for x in "Erw")
        m["z"] = z
        return s.done([(weight(S, s.name, 0) * (a * (x - b) + c) + s.zero("link engine", t, m["pid"], z)) % P for t, (a, x, b, c) in enumerate(zip(e, z, r, w))])

    def early(s, b, k): return [sum(num("early", x, U, s.mem["pid"], b, k, s.name, t, size=8) for U, x in s.store["sets"].items()) for t in range(8)]

    def third(s):
        m, i = s.mem, s.name
        m["a"], m["leaf"] = {}, {}
        for b, k in ((b, k) for b in range(m["B"]) if i in active(b) for k in range(K)):
            g = rng("draw", s.store["own"], m["pid"], b, i, 4, k)
            m["a"][b, k] = a = g.integers(-512, 512, 8).tolist()
            own = "masks" in m["use"] and s.forms("k in early")
            m["leaf"][b, k] = g.bytes(32) + b"".join((x + y).to_bytes(16, "little", signed=True) for x, y in zip(a, s.early(b, k if own else None)))
            s.net.truth["a", m["pid"], b, k, i] = a
        m["tree"] = {b: [h("leaf", m["pid"], b, k, i, m["leaf"][b, k]) for k in range(K)] for b in range(m["B"]) if i in active(b)}
        m["sent roots"] = {b: h("root", x) for b, x in m["tree"].items()}
        return m["sent roots"]

    @step("z")
    def roots(s, z):
        m, n = s.mem, s.net
        s.turn("roots", "toss")
        u, v, r, e, w = (truth(n, x, m["pid"], K * m["B"]) for x in "uvrEw")      # the ideal check
        s.must(m["z"] == [(a * b + c) % P for a, b, c in zip(u, v, r)], z == [(d * a * b + c) % P for d, a, b, c in zip(e, u, v, w)])
        m["dig"] = h("dig", m["pid"], m["z"], z)
        return s.done(s.third())

    @step("roots")
    def toss(s, roots):
        m = s.mem
        s.turn("toss", "echo")
        s.must(tuple(roots) == S, roots[s.name] == m["sent roots"])
        m["roots"], m["lst"] = roots, h("list", m["pid"], roots)
        return s.done(s.point("toss", m["lst"], 1)[0])

    @step("points")
    def echo(s, points):
        """The polynomial travels as its values at 1, 2 and 3."""
        m = s.mem
        s.turn("echo", "ready")
        s.must(len(points) == 3, sum(weight((1, 2, 3), x, s.name) * y for x, y in zip((1, 2, 3), points)) % P == s.point("toss", m["lst"], 1)[0])
        m["tr"] = h("turn", m["lst"], m["dig"], points)
        return s.done({j: s.tag("echo", s.name, j, m["tr"]) for j in s.others})

    @step("tags")
    def ready(s, tags):
        s.turn("ready", "blocks")
        s.must(tags == xors(s.toward("echo", s.mem["tr"])))
        s.mem["blk"] = {b: {} for b in range(s.mem["B"])}
        return s.done(True)

    def jump(s, **public):
        """For the adversary: a ready pool from public values and a store."""
        assert s.corrupt
        s.mem.update(public, at="blocks", blk={b: {} for b in range(public["B"])})
        s.third()
        return s

    # Blocks.
    def block(s, b, now, then):
        s.must(s.mem.get("at") == "blocks", b in s.mem.get("blk", ()))
        s.turn(now, then, ("at", b))
        return s.mem, s.mem["blk"][b], s.name in active(b)

    @step("b")
    def commit(s, b):
        m, x, on = s.block(b, None, "committed")
        s.must(on)
        g = rng("draw", s.store["own"], m["pid"], b, s.name, 5, m["tr"], s.host.draw(32))
        x["y"], x["sd"] = np.rint(g.standard_normal((K, 11, 256)) * WIDE).astype(np.int64), g.bytes(48)
        A, x["cm"] = ml.expand_a(s.store["pk"][:32]), pad(m["pid"], b, s.name, m["tr"], x["sd"])[0]
        w = [image(A, x["y"][k]) + sum(side(s.name, j) * vector(6, "veil", s.key(j, "link veil"), m["pid"], b, k) for j in active(b) if j != s.name) for k in range(K)]
        s.net.truth["w", m["pid"], b, s.name] = [image(A, y) for y in x["y"]]
        return s.done((x["cm"], (np.array(w) % Q // 8184 + pad(m["pid"], b, s.name, m["tr"], x["sd"])[1]) % 1024))

    @step("b", "msg", "cms", "padded")
    def reveal(s, b, msg, cms, padded):
        s.must(msg in s.mem.get("yes", ()))
        m, x, on = s.block(b, "committed" if s.name in active(b) else None, "bound")
        s.must(tuple(cms) == active(b), not on or cms[s.name] == x["cm"], padded.shape == (K, 6, 256), padded.min() >= 0, padded.max() < 1024)
        x.update(mu=ml.message_hash(s.store["pk"], msg), cms=cms, padded=padded)
        x["ct"] = ct = content(m["tr"], b, x["mu"], cms, padded)
        gates = {i: s.tag("gate", s.name, i, ct) for i in active(b) if i != s.name}
        return s.done((xors([x["sd"]] + [cover(ct, j, s.name, g) for j, g in zip(s.others, s.toward("gate", ct))]) if on else None, gates))

    @step("b", "sds", "gates")
    def score(s, b, sds, gates):
        m, x, on = s.block(b, "bound", "scored")
        s.must(on)
        s.need(test_at_score=gates == xors(s.toward("gate", x["ct"])))
        s.must(tuple(sds) == active(b), *(pad(m["pid"], b, i, m["tr"], sd)[0] == x["cms"][i] for i, sd in sds.items()))
        x["pick"] = picks(m["pid"], b, m["tr"], x["mu"], x["padded"], sds)
        x["n"] = [sum(u * v for u, v in zip(m["a"][b, k], signs((m["tr"], x["pick"][k][1])))) for k in range(K)]
        s.net.truth["n", x["ct"], s.name] = x["n"]
        x["o"] = [(v - sum(num("bit", y, U, m["pid"], b, k, s.name) for U, y in s.store["sets"].items())) % 2 ** 13 for k, v in enumerate(x["n"])]
        return s.done(x["o"])

    @step("b", "k", "scores?", "plain?")
    def prove(s, b, k, scores=None, plain=None):
        on = s.name in active(b)
        bare = "masks" in s.mem.get("use", ()) if s.forms("form mask") or plain is None else plain
        m, x, _ = s.block(b, "scored" if on else "bound", "proved")
        s.must(on or not bare)
        s.must(k in range(K), not on or scores and tuple(scores) == active(b) and scores[s.name] == x["o"][k])
        x["k"], passes = k, None if bare else {i: s.tag("pass", s.name, i, x["ct"], k) for i in active(b) if i != s.name}
        if not on:
            return s.done((None, passes))
        late = sum(num("late", y, U, x["ct"], k, s.name, size=8) for U, y in s.store["sets"].items())
        x["proof"] = m["leaf"][b, k] + b"".join(m["tree"][b]) + (x["n"][k] + late).to_bytes(16, "little", signed=True)
        s.net.proved.add((x["ct"], k, s.name, x["pick"][k][1], x["o"][k], x["proof"]))
        return s.done((x["proof"] if bare else xor(x["proof"], seal(x["ct"], k, s.name, s.toward("pass", x["ct"], k))), passes))

    @step("b", "k", "pick", "scores", "proofs")
    def answer(s, b, k, pick, scores, proofs):
        on, i = s.name in active(b), s.name
        lone = not on and s.mem.get(("at", b)) == "bound" and ("masks" in s.mem["use"] or not s.forms("form mask"))
        m, x, _ = s.block(b, "bound" if lone else "proved", "bound" if lone and not s.keeps("idle once") else "spent" if s.forms("answer uses up") else None)
        s.must(k in range(K), lone or k == x["k"], tuple(proofs) == tuple(scores) == active(b), all(len(p) == len(seal(0, 0, 0, 0)) for p in proofs.values()))
        s.must(not on or (pick, scores[i], proofs[i]) == (x["pick"][k][1], x["o"][k], x["proof"]))
        for j, p in proofs.items():
            leaves = [p[160 + 64 * t:224 + 64 * t] for t in range(K)]
            s.must(leaves[k] == h("leaf", m["pid"], b, k, j, p[:160]), h("root", leaves) == m["roots"][j][b])
        vw = h("view", x["ct"], k, pick, scores, proofs)
        gap = 0 if all((x["ct"], k, j, pick, scores[j], p) in s.net.proved for j, p in proofs.items()) else 1 + num("gap", vw) % (P - 1)      # the ideal check
        field = {l: (weight(S, i, 0) * (s.point("key", vw, l, 1, without=l)[0] + s.point("blind", vw, l, 1)[0] * gap) + s.zero("link pad", l, vw)) % P for l in active(b)}
        if not on:
            return s.done((field, None))
        share = sum(v * pow(len(set(active(b)) - set(U)), -1, Q) % Q for U, v in s.store["piece"].items()) % Q
        xi = sum(num("key", y, U, (vw, i, 1), 0) for U, y in s.store["sets"].items()) % P
        masks = sum(side(i, j) * vector(5, "mask", s.key(j, "link mask"), vw) for j in active(b) if j != i)
        z = s.net.truth["z", vw, i] = (x["y"][k][:5] + ml.mul(x["pick"][k][2], share)) % Q
        return s.done((field, (z + masks + vector(5, "lock", vw, i, xi)) % Q))


class Lead:
    """The coordinator of one pool. It reads messages only, and raises Stop when a signer refuses."""

    def __init__(c, g, p, B=1, ask=None):
        c.g, c.p, c.B, c.ask = g, dict(p), B, ask
        c.use = [w for w, r in (("links", "variant links"), ("masks", "form mask")) if w in (ask if ask is not None and r in g.net.drop else g.use)]

    def on(c, p):
        d = copy.copy(c)
        d.p = dict(p)
        return d

    def each(c, f, who=S, **msg): return sure({i: getattr(c.p[i], f)(**msg) for i in who})
    def add(c, got): return [sum(x) % P for x in zip(*got.values())]
    def name(c, who=S): return c.each("one", who, B=c.B, **({} if c.ask is None else dict(use=c.ask)))

    def engine(c, strings):
        c.strings, c.pid = strings, h("pool", c.g.pk, c.B, strings)
        c.z = c.add(c.each("listed", strings=strings))
        return c

    def rooted(c):
        c.z2 = c.add(c.each("second", z=c.z))
        c.roots = c.each("roots", z=c.z2)
        return c

    def tossed(c):
        got = c.each("toss", roots=c.roots)
        points = [got[i] for i in (1, 2, 3)]
        c.tr, tags = h("turn", h("list", c.pid, c.roots), h("dig", c.pid, c.z, c.z2), points), c.each("echo", points=points)
        sure({i: c.p[i].ready(tags=xors([tags[j][i] for j in S if j != i])) for i in S})
        return c

    def pool(c): return c.engine(list(c.name().values())).rooted().tossed()
    def public(c): return dict(pid=c.pid, tr=c.tr, B=c.B, roots=c.roots, use=c.use)

    def commit(c, b):
        got = c.sent = c.each("commit", active(b), b=b)
        return {i: x[0] for i, x in got.items()}, sum(x[1] for x in got.values()) % 1024

    def scored(c, b, msg, cms, padded, shown=None, who=S):
        """Reveal and Score. shown holds values sd that another content has opened. A signer outside who is not asked, and its gates are guesses."""
        mu, got = ml.message_hash(c.g.pk, msg), c.each("reveal", who, b=b, msg=msg, cms=cms, padded=padded)
        ct = content(c.tr, b, mu, cms, padded)
        gates = {i: {j: got[j][1][i] if j in got else bytes(32) for j in S if j != i} for i in active(b)}
        sds = shown or {i: xors([got[i][0]] + [cover(ct, j, i, x) for j, x in gates[i].items()]) for i in active(b)}
        o = sure({i: c.p[i].score(b=b, sds=sds, gates=xors(gates[i].values())) for i in active(b) if i in who})
        return dict(b=b, ct=ct, sds=sds, o=o, pick=picks(c.pid, b, c.tr, mu, padded, sds))

    def proved(c, r, k, who=S, **more):
        b, scores = r["b"], {i: x[k] for i, x in r["o"].items()}
        bare = more.get("plain") if "form mask" in c.g.net.drop and "plain" in more else "masks" in c.use
        got = sure({i: c.p[i].prove(b=b, k=k, **more, **(dict(scores=scores) if i in active(b) else {})) for i in who if i in active(b) or not bare})
        return got, scores, bare

    def unseal(c, r, k, got, bare): return {i: got[i][0] if bare else xor(got[i][0], seal(r["ct"], k, i, [got[j][1][i] if j in got else bytes(32) for j in S if j != i])) for i in active(r["b"]) if i in got}

    def release(c, r, k=0):
        got, scores, bare = c.proved(r, k)
        proofs, pick = c.unseal(r, k, got, bare), r["pick"][k]
        msg = dict(b=r["b"], k=k, pick=pick[1], scores=scores, proofs=proofs)
        return pick, c.unlock(r, c.each("answer", **msg), **msg)

    def unlock(c, r, got, b, k, pick, scores, proofs):
        c.vw = vw = h("view", r["ct"], k, pick, scores, proofs)
        c.single = {i: got[i][1] - vector(5, "lock", vw, i, sum(x[0][i] for x in got.values()) % P) for i in active(b)}
        return ml.centre(sum(c.single.values()))
