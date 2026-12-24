"""Leaders for seed_engine_inputs.py (rows B26 to B31 of proofs/seed-engine.md): twelve places, the six claims, three kinds of tie, tags and a reused nonce, on the engine with no ideal part.

One vector of twelve values is the key. It stands for s1 where the nonce opens and for s2 where the low part opens, and the challenge is a number. After the message only these two openings run, with their marks and pads."""
from _seed_inputs_world import *

n, b1, b2, y0 = 12, 19, 15, 2 * G + 1 - G1
A = values(P, n * n, None, "matrix").reshape(n, n)
back = lambda k: lambda lam: np.array([k * times(A.T, x) % Q for x in lam])
maj = lambda x, y, z: ([(x ^ z, y ^ z)], z)
CLAIMS = ("d1 of a nonce", "d2 of a nonce", "d1 of an attempt", "the carry", "d2 of an attempt", "d3 of an attempt")


def arcs(u, F_, lie, kind):
    """The bits a_1, a_2, a_3 and the carry that meet all claims but the one named lie."""
    e, m = bits(F_, 23), lambda x, y, z: (x ^ z) & (y ^ z) ^ z
    off = lambda name: np.uint8(lie == name)
    d1 = m(u[0], e[0], e[10]) ^ e[0] ^ off("d1 of " + kind)
    a1 = d1 ^ u[1] ^ e[1] ^ e[11]
    sg = m(a1, e[1], 1 ^ u[1]) ^ off("the carry") * (kind == "an attempt")
    d2 = 1 ^ d1 & (1 ^ u[0]) ^ sg ^ (1 ^ e[11]) & (a1 ^ e[1] ^ 1 ^ u[1]) ^ off("d2 of " + kind)
    a2 = d2 ^ u[2] ^ e[2] ^ e[12]
    if kind == "a nonce":
        return np.concatenate([a1, a2])
    d3 = 1 ^ d2 & sg ^ m(a2, e[2], 1 ^ u[2]) ^ (1 ^ e[12]) & (a2 ^ e[2] ^ 1 ^ u[2]) ^ off("d3 of " + kind)
    return np.concatenate([a1, a2, d3 ^ u[3] ^ e[3] ^ e[13], sg])


def claims(s, name, u, e, a, kind):
    """The claims of section A1 of proofs/nunatak-wider.md on leaders. Gives the bits of the arc."""
    a0, d = u[0] ^ e[0] ^ e[10], [None] + [a[k - 1] ^ u[k] ^ e[k] ^ e[10 + k] for k in range(1, len(u))]
    carry, second = maj(a[0], e[1], 1 ^ u[1]), [(d[1], 1 ^ u[0]), (1 ^ e[11], a[0] ^ e[1] ^ 1 ^ u[1])]
    s.claim("B29 d1 of " + kind, (name, 1), maj(u[0], e[0], e[10])[0], d[1] ^ e[10] ^ e[0])
    if kind == "a nonce":
        s.claim("B29 d2 of a nonce", (name, 2), second + carry[0], d[2] ^ 1 ^ carry[1])
        return [a0, a[0], a[1]]
    s.claim("B29 the carry", (name, 0), carry[0], carry[1] ^ a[3])
    s.claim("B29 d2 of an attempt", (name, 2), second, d[2] ^ 1 ^ a[3])
    top_ = maj(a[1], e[2], 1 ^ u[2])
    s.claim("B29 d3 of an attempt", (name, 3), [(d[2], a[3]), (1 ^ e[12], a[1] ^ e[2] ^ 1 ^ u[2])] + top_[0], d[3] ^ 1 ^ top_[1])
    return [a0, a[0], a[1], a[2]]


def narrow_input(s, name, p, value, has):
    """An input of residues whose mask lies on a family of sets."""
    box, label = Box(), (s.r + 1, name)
    mu, mask = s.draw(P, "mask", label, n, p, has=has), s.know(P, "mask", label, n, p, has=has)
    s.place("input", P, name, n, (p,), lambda: (value() - mask) % Q, lambda e: setattr(box, "v", (mu + e) % Q), pad=False)
    return box


def lead(body, key):
    S, V, K_ = body["S"], body["leaders"], body["K"]

    def prog(s):
        new, U0 = not s.req["carried"], tuple(sorted(V))
        old, mine, lie = None if new else s.mem[s.req["carried"][0]], s.j not in V, s.do("arc", None)
        s.start_link(U0)
        group = lambda i: V[:i] if s.on("B27 groups that hold all sets") else V[:i] + V[i + 1:]
        own, xi, u, F_, al, att = {}, {}, {}, {}, {}, []
        for i, p in enumerate(V):
            if new:
                own[i], xi[i], u[i] = s.know(P, "src", "xi", n, p, has=group(i)), s.draw(P, "src", "xi", n, p, has=group(i)), known(s, ("u", i), p, [1, 2, 4], n)
                F_[i] = s.number(("F", i), p, n, lambda i=i: larger(s.do("F", own[i])))
                al[i] = s.input(B, ("alpha", i), p, 2 * n, lambda mask, i=i: arcs(u[i].x.reshape(3, n), larger(s.do("F", own[i])), lie, "a nonce"))
                s.tied("B28 the tie on xi", ("tie", i), xi[i], [(F_[i], lambda lam: lam)])
            else:
                own[i], xi[i], u[i] = old["own"][i], old["xi"][i], Box(**vars(old["u"][i]) | dict(p=p))
                if s.j == p and own[i] is None:
                    raise Stop("held")
        for k in range(K_):
            t = Box(up={}, m={}, mp={}, xp={}, Fp={}, ap={}, val={})
            for i, p in enumerate(V):
                t.up[i], hi, hp = known(s, ("u'", k, i), p, [1, 2, 4, 8], n), known(s, ("mk", k, i), p, MASK[4:], n), known(s, ("mk'", k, i), p, MASK[4:], n)
                enter = lambda c, k=k, p=p: np.minimum(s.entry[p][k, c], 7) + 8 * (s.entry[p][k, c] == 8)
                t.m[i], t.mp[i] = (s.number(("m", k, i), p, n, lambda f=enter: f(0), MASK[:4]), hi), (s.number(("m'", k, i), p, n, lambda f=enter: f(1), MASK[:4]), hp)
                if s.j == p:
                    true = 2 * times(A, own[i] - num_of(u[i].x, [1, 2, 4])) - 16 * times(A, s.entry[p][k, 0] + num_of(hi.x, MASK[4:])) + 16 * (s.entry[p][k, 1] + num_of(hp.x, MASK[4:])) + num_of(t.up[i].x, [1, 2, 4, 8])
                    t.val[i] = s.do("xi'", true % Q)
                t.xp[i] = narrow_input(s, ("xi'", k, i), p, lambda t=t, i=i: t.val[i], () if s.on("B27 the mask of xi' over all sets") else V[:i])
                t.Fp[i] = s.number(("F'", k, i), p, n, lambda t=t, i=i: larger(s.do("F'", t.val[i])))
                t.ap[i] = s.input(B, ("alpha'", k, i), p, 4 * n, lambda mask, t=t, i=i: arcs(t.up[i].x.reshape(4, n), larger(s.do("F'", t.val[i])), lie, "an attempt"))
            att.append(t)
        if new:
            x0, u0 = (s.piece(U0, P, "src", "xi", n), word(s.piece(U0, B, "src", "u0", 3 * n).reshape(3, n))) if mine else (None, None)
            zero = list(s.of_set(B, U0, lambda: bits((((u0 - x0) % 8) << b1) + (larger(x0) >> 23 - b1), b1 + 3).ravel(), (b1 + 3) * n).reshape(b1 + 3, n))
            p0 = (s.of_set(P, U0, lambda: x0, n), s.of_set(P, U0, lambda: u0, n))
        else:
            (x0, u0), p0 = old["zero"], old["p0"]
            if mine and x0 is None:
                raise Stop("held")
        yield
        words = [cols(F_[i])[23 - b1:] + claims(s, ("a", i), u[i].v.reshape(3, n), cols(F_[i]), al[i].v.reshape(2, n), "a nonce") for i in F_]
        for k, t in enumerate(att):
            t.words = [cols(t.Fp[i])[23 - b2:] + claims(s, ("a'", k, i), t.up[i].v.reshape(4, n), cols(t.Fp[i]), t.ap[i].v.reshape(4, n), "an attempt") for i in t.Fp]
            for i in t.Fp:
                s.tied("B28 the tie on xi'", ("tie'", k, i), t.xp[i].v, [(t.Fp[i], lambda lam: lam)])
                s.tied("B28 the tie on the formula", ("form", k, i), (t.xp[i].v - 2 * times(A, xi[i])) % Q,
                       [(u[i], back(-2)), (t.m[i][0], back(-16)), (t.m[i][1], back(-16)), (t.mp[i][0], lambda l: 16 * l), (t.mp[i][1], lambda l: 16 * l), (t.up[i], lambda l: l)])

        def attempt(k, t, g):
            if mine:
                rid = s.rid if new or s.on("B27 new masks for summand 0") else old["rid"]
                piece = lambda x, m: values(B, m * n, None, s.keys.seeds[s.j][U0], U0, "src", rid, (x, k))
                m0, m0p, u0p = num_of(piece("m0", 6), MASK), num_of(piece("m0'", 6), MASK), word(piece("u0'", 4).reshape(4, n))
                z = (2 * times(A, x0 - u0) - 16 * times(A, 2 * G * g + y0 + m0) + 16 * (m0p + G2) + u0p) % Q
            zp = list(s.of_set(B, U0, lambda: bits((((u0p - z) % 16) << b2) + (larger(z) >> 23 - b2), b2 + 4).ravel(), (b2 + 4) * n).reshape(b2 + 4, n))
            t.w = np.array((yield from adder(s, ("add'", k), t.words + [zp], b2 + 4))[b2:])
            t.x = (sum(t.xp[i].v for i in t.xp) + s.of_set(P, U0, lambda: z, n)) % Q
            t.zero = (s.of_set(P, U0, lambda: u0p, n), s.of_set(P, U0, lambda: m0, n), s.of_set(P, U0, lambda: m0p, n))

        def main():
            if new:
                line = yield from adder(s, "add", words + [zero], b1 + 3)
                dig = [s.show("open", B, ("g", i), n, lambda x=x: x, s.f + 1, row=([], x) if s.on("B30 the rows of g") else None) for i, x in enumerate(line[b1:])]
                yield
                g = word([x.e for x in dig])
            else:
                g = np.array(body["g"])      # the holder has tested this copy
            yield from par(*[attempt(k, t, g) for k, t in enumerate(att)])
            return g
        g = (yield from par(main(), s.link()))[0]
        tot, tag = (sum(xi.values()) + p0[0]) % Q, {}

        def ride():
            for v in S:
                kap, Kv = s.draw(K, "src", ("kappa", v), 1, v), s.draw(F, "src", ("K", v), 2, v)
                tag[v] = Box(kap=kap, K=Kv, sigma=s.show("loose", F, ("sigma", v), 2, lambda Kv=Kv: F.mul(Kv, slots(key)), 2 * s.f + 1, to=v),
                             top=[s.show("loose", K, ("top", k, v), 1, lambda kap=kap, t=t: K.dot(kap, pack(t.w.ravel())), 2 * s.f + 1, to=v) for k, t in enumerate(att)])
        s.riders[s.r + 1] = ride
        return dict(g=g, xi=tot, u=u, u0=p0[1], att=att, tag=tag, carry=[dict(rid=s.rid, V=V, g=g, own=own, xi=xi, u=u, zero=(x0, u0), p0=p0)] * new)
    return prog


class Leader(Rounder):
    def entry(s, kid, p, q): return s.net.rng.integers(0, 9, (q["body"]["K"], 2, n))

    def roles(s, kid, p, q):
        b = q["body"]
        s.base(len(set(b["leaders"])) == len(b["leaders"]) == p["f"] and set(b["leaders"]) <= set(q["prep"]) and len(set(b["S"])) == len(b["S"]) == p["T"] and set(b["S"]) <= set(q["prep"] + q["outs"]) and len(q["carried"]) < 2, "roles")
        s.test("B31 one attempt for a nonce", b["K"] == 1)
        for c in q["carried"]:
            it = s.items[c]
            s.base(s.j not in b["S"] or s.j in it.S and not it.spent, "free at a signer")
            s.test("B31 the same S", it.S == b["S"])
            s.test("B31 the same leaders", it.wire["V"] == b["leaders"])
            s.test("B31 the same g", tuple(it.wire["g"]) == b["g"])
        s.held = {c: (s.items[c], s.batches.get(c[0])) for c in q["carried"]}

    def program(s, kid, p, e):
        for c, (it, first) in s.held.items():      # a join changes no mark
            s.items[c] = it
            s.batches.update({c[0]: first} if first else {})
        return lead(e.body, s.store["key"][kid].s2[:n])

    def failed(s, b):
        for c in b.q["carried"]:
            s.items.pop(c, None)

    def passed(s, b, out):
        b.nonce = (b.q["carried"] + ((out.digest, 0),))[0]
        return super().passed(b, out)

    @step("g", "k", "msg")
    def open_(s, g, k, msg):
        """Steps 1 and 3 in one: it marks the nonce and opens it."""
        s.base(g in s.batches and (s.batches[g].kid, msg) in s.ok, "approval")
        b, a, e, l, at = s.turn(g, k, 0)
        s.base(b.nonce in s.items and not s.items[b.nonce].spent, "spent")
        s.items[b.nonce].spent, d = True, name_of(g, k, msg)
        return (weight(2, 0, e.j, e.body["S"]) * ((b.out.xi + 8 * challenge_of(d) * s.store["key"][b.kid].s2[:n]) % Q) + l.pads(P, n, Q, e.body["S"], "psi", d)) % Q


    @step("g", "k", "msg")
    def low_(s, g, k, msg):
        """Steps 1 and 2 in one: the nonce stays free."""
        s.base(g in s.batches and (s.batches[g].kid, msg) in s.ok, "approval")
        b, a, e, l, at = s.turn(g, k, 0)
        s.base(b.nonce in s.items and not s.items[b.nonce].spent, "spent")
        d = name_of(g, k, msg)
        return (weight(2, 0, e.j, e.body["S"]) * ((b.out.att[k].x - 16 * challenge_of(d) * s.store["key"][b.kid].s2[:n]) % Q) + l.pads(P, n, Q, e.body["S"], "low", d)) % Q


class Group(World):
    kind = Leader

    def __init__(w, net, C=(4, 5), N=5, f=2, **more): super().__init__(net, profile(N, f, "lead", n, T=f + 1, **more), C)

    def first(w, S, V, K_=1, **more):
        got = w.batch(dict(K=K_, S=S, leaders=V), **more)
        w.name, w.g = (got[w.good[0]], 0), w.passed(got) and w.p[w.good[0]].cur.out.g
        return got

    def again(w, S, V, g=None, **more): return w.batch(dict(K=1, S=S, leaders=V, g=tuple(w.g if g is None else g)), carried=(w.name,), **more)

    def opens(w, g, S, k, msg):
        w.agree(S, msg)
        m = [w.p[j].open_(g=g, k=k, msg=msg) for j in S]
        return None if any(x is None for x in m) else (sum(m) % Q, challenge_of(name_of(g, k, msg)))

    def judge(w, k=0):
        """Lifts outside the range of Lemma A1 on leaders, and places where x is not the formula on the true nonce."""
        f, nb = w.pr["f"], lambda get, ws: num_of(w.true(B, get), ws)
        u = sum(nb(lambda o: o.u[i].v, [1, 2, 4]) for i in range(f)) + w.true(P, lambda o: o.u0)
        up = sum(nb(lambda o: o.att[k].up[i].v, [1, 2, 4, 8]) for i in range(f)) + w.true(P, lambda o: o.att[k].zero[0])
        m, mp = (sum(nb(lambda o: get(o)[i][0].v, MASK[:4]) + nb(lambda o: get(o)[i][1].v, MASK[4:]) for i in range(f)) + w.true(P, lambda o: o.att[k].zero[z]) for get, z in ((lambda o: o.att[k].m, 1), (lambda o: o.att[k].mp, 2)))
        xi, x, top_ = w.true(P, lambda o: o.xi), w.true(P, lambda o: o.att[k].x), word(w.true(B, lambda o: o.att[k].w.ravel()).reshape(4, n))
        y = ((xi - u) * pow(8, -1, Q) - 2 * G * w.g - y0 - m) % Q
        off = lambda res, dither, arc, mod, b: (lambda t: int(((t < -f) | (t >= Q + f * -(-Q >> b) - 1)).sum()))((res + Q * ((dither - res) % mod) - Q * arc + Q) % (mod * Q) - Q)
        return off(xi, u, w.g, 8, b1) + off(x, up, top_, 16, b2), int((x != (16 * (times(A, y) + mp + G2) + up) % Q).sum())

    def tags(w, S):
        one = lambda v, o: (w.true(K, lambda x: x.tag[v].top[0].mu) ^ o.tag[v].top[0].e == K.dot(w.true(K, lambda x: x.tag[v].kap), pack(w.true(B, lambda x: x.att[0].w.ravel())))).all() and \
            ((w.true(F, lambda x: x.tag[v].sigma.mu) + o.tag[v].sigma.e) % Q == F.mul(w.true(F, lambda x: x.tag[v].K), slots(w.s2[:n] % Q))).all()
        return all(one(v, w.p[v].cur.out) for v in S)

    def is_key(w, x): return bool((x % Q == w.s2[:n] % Q).all())
    def from_two(w, a, z): return bool(a and z and a[1] != z[1] and w.is_key((a[0] - z[0]) * pow(8 * (a[1] - z[1]), -1, Q)))

    def pieces(w, ring_, use, name, sets):
        """What the cheaters read from their own seeds. A piece that they lack counts as zero."""
        return sum(next((w.e(c).piece(V, ring_, use, name, n) for c in w.C if c not in V), 0) for V in sets) % Q


def whole(N, f, M, C, S, V, **more):
    def run_(net):
        w = Group(net, C, N, f, **more)
        at = dict(prep=w.all[:M], outs=w.all[M:])
        ok = w.passed(w.first(S, V, **at)) and w.judge() == (0, 0) and w.tags(S)
        got = w.again(S, V, **at)
        ok = ok and w.passed(got) and w.judge() == (0, 0) and w.tags(S)
        psi, c = w.opens(got[S[0]], S, 0, b"m")
        return ok and (psi == (w.true(P, lambda o: o.xi) + 8 * c * w.s2[:n]) % Q).all() and w.opens(w.name[0], S, 0, b"n") is None and not w.passed(w.again(S, V, **at))
    return run_


def lies(cheat, part, move=None):
    def play(net):
        w = Group(net)
        w.p[5].cheat.update(cheat)
        return w.passed(w.first((1, 2, 3), (1, 5), move=move)) and w.judge()[part] > 0
    return play


def flip_g(stage, sent, reply):
    for e in reply.values():
        if isinstance(e, dict) and ("g", 1) in e:
            e["g", 1] ^= 1


def groups(net):
    w = Group(net)
    psi, c = w.opens(w.first((1, 4, 5), (1, 2))[1], (1, 4, 5), 0, b"m")
    every = w.e(4).keys.sets
    return any(w.is_key((psi - w.pieces(P, "src", "xi", sets)) * pow(8 * c, -1, Q)) for sets in (every, [V for V in every if set(V) & {1, 2}]))


def narrow(net):
    w = Group(net)
    w.first((1, 2, 3), (1, 2))
    every = [V for V in w.e(4).keys.sets if 2 not in V]
    return any(((w.seen[1][1][4]["xi'", 0, 1] + w.pieces(P, "mask", (1, ("xi'", 0, 1)), sets)) % Q == w.p[2].cur.out.att[0].val[1]).all() for sets in (every, [V for V in every if 1 in V]))


def other_set(net):
    w = Group(net)
    w.first((1, 2, 4), (1, 5))
    a = w.again((1, 4, 5), (1, 5))
    z = w.passed(a) and w.again((2, 4, 5), (1, 5))
    return z and w.passed(z) and w.from_two(w.opens(a[1], (1, 4, 5), 0, b"m"), w.opens(z[2], (2, 4, 5), 0, b"n"))


def old_masks(net):
    """Both leaders cheat, and two attempts on one nonce open their low parts."""
    w, S, V, seen = Group(net), (1, 2, 3), (4, 5), []
    for t in range(2):
        g, msg = (w.again if t else w.first)(S, V)[1], b"m%d" % t
        w.agree(S, msg)
        seen.append(((sum(w.p[j].low_(g=g, k=0, msg=msg) for j in S) - sum(w.p[c].cur.out.att[0].val[i] for i, c in enumerate(V))) % Q, challenge_of(name_of(g, 0, msg))))
    (a, c), (z, d) = seen
    return c != d and w.is_key((a - z) * pow(16 * (d - c), -1, Q))


def other_g(net):
    w = Group(net)
    w.first((1, 2, 3), (1, 5))
    return w.passed(w.again((1, 2, 3), (1, 5), (w.g + 1) % 8)) and w.judge()[1] > 0


def other_leaders(old, new):
    def play(net):
        w = Group(net)
        w.first((1, 4, 5), old)
        a, z = (w.p[c].items[w.name].wire for c in w.C)
        for x, y in ((a, z), (z, a)):      # the cheaters pool what they know
            x["own"] = {i: y["own"][i] if v is None else v for i, v in x["own"].items()}
            x["u"] = {i: Box(**vars(v) | dict(x=y["u"][i].x if v.x is None else v.x)) for i, v in x["u"].items()}
            x["zero"] = y["zero"] if x["zero"][0] is None else x["zero"]
        return w.passed(w.again((1, 4, 5), new)) and w.judge() != (0, 0)
    return play


def twice(net):
    w = Group(net)
    got = w.first((1, 4, 5), (1, 5), 2)
    return w.passed(got) and w.from_two(w.opens(got[1], (1, 4, 5), 0, b"m"), w.opens(got[1], (1, 4, 5), 1, b"n"))


half = lambda x: (x + Q // 2) % Q
honest = [whole(3, 1, 3, (), (1, 2), (3,)), whole(5, 2, 5, (4, 5), (1, 2, 4), (5, 2)), whole(6, 2, 5, (), (1, 2, 6), (4, 3)), whole(4, 1, 4, (), (2, 3), (1,), fold=False)]
table = [("B27 groups that hold all sets", "B27, groups that leave sets out: the key, from one opening", [groups]),
         ("B27 the mask of xi' over all sets", "B27, the mask of xi' on a group: the entered value of an honest leader shows", [narrow]),
         ("B27 new masks for summand 0", "B27, old masks for summand 0: the key, from two attempts on one nonce", [old_masks]),
         ("B28 the tie on xi", "B28, the tie on xi: false lifts pass", [lies({"F": half}, 0)]),
         ("B28 the tie on xi'", "B28, the tie on xi': false lifts pass", [lies({"F'": half}, 0)]),
         ("B28 the tie on the formula", "B28, the tie on the formula: a false x passes", [lies({"xi'": lambda v: (v + 16 * 4096) % Q}, 1)])]
table += [("B29 " + x, "B29, the claim on %s: false lifts pass" % x, [lies({"arc": lambda _, x=x: x}, 0)]) for x in CLAIMS]
table += [("B30 the rows of g", "B30, the rows of g: false lifts pass", [lies({}, 0, flip_g)]),
          ("B31 the same S", "B31, the same S: the key, from two openings", [other_set]),
          ("B31 the same g", "B31, the same g: a false x passes", [other_g])]
idle = [("B31 the same leaders", "B31, the same leaders", [other_leaders((4, 1), (5, 1)), other_leaders((4, 5), (5, 4)), other_leaders((4, 5), (4, 1))]),
        ("B31 one attempt for a nonce", "B31, one attempt for a nonce", [twice])]
