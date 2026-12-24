"""One dealer, for leaders_inputs_toy.py. The dealer has the number 0. Digits, adder and proofs are ideal, and each nonce is new."""
from _leaders_drive import *


class Member(Preparer):
    off = 0

    def expand(s, seed): return s.net.ev(s.net.draw(H(seed), (s.net.z.k, s.net.z.n), 16, "eta"))
    def flow(s, r, l, shape, *a, mod=Q): return s.net.draw(r["pair"][l], shape, mod, r["one"], a)
    def all(s, r, shape, *a): return sum(s.flow(r, l, shape, *a) for l in dict.fromkeys(r["S"])) % Q
    def group(s, r, shape, *a, mod=Q): return s.net.draw(r["gk"], shape, mod, r["ours"], a)
    def pairs(s, r, shape, *a): return sum((1 if r["j"] < l else -1) * s.flow(r, l, shape, "pad", r["dg"], *a) for l in r["S"] if l != r["j"]) % Q if s.net_keeps("pair pads") else 0
    def hide(s, r, shape, l, *a): return s.group(r, shape, "pad", r["dg"], l, *a) if s.net_keeps("group pads on tags" if a[0] == "tag" else "group pads") else 0

    def send(s, r, what, x, hide=True):
        r["sent"].append((what, x))
        return (x + s.pairs(r, x.shape, what) + (s.hide(r, x.shape, r["j"], what) if hide else 0)) % Q

    def got(s, r, what, y, hide=True):
        y = s.net.ev((y - sum(s.hide(r, y.shape, l, what) for l in dict.fromkeys(r["S"]) if hide)) % Q)
        r["took"].append((what, y))
        return y

    def apply(s, r, xs): return np.array([sum(int((s.net.ev(s.group(r, x.shape, "map", w)) * s.net.ev(x) % Q).sum()) for w, x in xs) % Q])

    def applied(s, r, xs):
        n = s.net
        if n.sym and r["gk"] in n.close():
            return np.array([sum((n.ev(s.group(r, x.shape, "map", w)) * x % Q).sum() for w, x in xs) % Q], object)
        return n.named(s.apply(r, xs), H("map", r["gk"]), r["j"], r["dg"], [w for w, _ in xs])

    def seal(s, r):
        out, r["sent"], r["at"] = (s.applied(r, r["sent"]) + s.pairs(r, 1, "tag") + s.hide(r, 1, r["j"], "tag")) % Q, [], r["dg"]
        return out

    def sealed(s, r, y):
        pads = sum(s.hide(dict(r, dg=r["at"]), 1, l, "tag") for l in dict.fromkeys(r["S"]))
        s.need(group_tag=lambda: (s.net.ev(y - pads) == s.net.ev(s.apply(r, r["took"]))).all())
        r["dg"], r["took"] = H(r["dg"], r["took"]), []

    @step("salts", "S", "kid")
    def open(s, salts, S, kid):
        key = s.disk["keys"].get(kid) or s.mem["word"]
        j = [l for l in key["list"] if key["list"][l] == s.id][0]
        s.base(set(S) <= set(key["list"]) - {0} and (kid or S == tuple(key["list"])[1:]))
        s.need(dealer_S=rising(S) and len(S) >= key["T"])
        s.spend(salts, j, kid)
        name = H(key["list"], key["T"], kid, S, salts)
        s.mem["ready"] = {}
        r = s.mem["run"] = dict(name=name, att=0, one=name, ours=name, j=j, S=S, key=key, list={}, keys={}, dg=name, stage=0, sent=[], took=[], peers=[l for l in set(S) if l != j],
                                pair=key.get("pair") or {l: s.net.pairkey(name, s.id, i) for l, i in key["list"].items() if l != j})
        if j == S[0]:
            r["gk"] = s.fresh()
            return {l: s.pad(r, l, j, l, 0, (), r["gk"]) for l in r["peers"]}
        return {}

    @step()
    def more(s):
        """The next attempt of the batch has its own places in all streams."""
        r = s.mem["run"]
        name = H(r["name"], r["att"] + 1)
        s.mem["run"] = dict(r, att=r["att"] + 1, one=name, ours=name, sent=[], took=[])
        return ()

    def said(s, r, i, j): return s.net.F(r["pair"][i + j - r["j"]], "echo", r["name"], i, j, r["gk"])

    @step("part")
    def grouped(s, part):
        r = s.mem["run"]
        r["gk"] = r.get("gk") or s.pad(r, r["S"][0], r["S"][0], r["j"], 0, (), part)
        s.net.runs.setdefault(("gk", r["name"]), r["gk"])
        return {l: s.said(r, r["j"], l) for l in r["peers"]}

    def wrap(s, r, l, body, digests):
        """A message from the dealer, under a pad and a MAC."""
        body = {a: (x + s.flow(r, l, x.shape, "cover", a)) % Q for a, x in body.items()}
        return dict(body=body, digests=digests, mac=s.net.F(r["pair"][l], "dealt", r["name"], {a: s.net.ev(x) for a, x in body.items()}, digests))

    def digest(s, r, l, body): return s.net.F(r["pair"][l], "digest", r["name"], {a: s.net.ev(x) for a, x in body.items()})

    @step()
    def deal(s):
        r, n, z = s.mem["run"], s.net, s.net.z
        S, both, own, lie = list(dict.fromkeys(r["S"])), (z.l + z.k, z.n), s.fresh(), s.lie or (lambda body, digests: None)
        poly = lambda x, *a: (lambda j: (x + sum(n.draw(own, x.shape, Q, a, i) * pow(j, i, Q) % Q for i in range(1, r["key"]["T"]))) % Q)
        key = lambda v: n.draw(r["pair"][v], (z.n, n.m), Q, "K")
        tag = lambda v, x, *a: n.product(key(v), x, [r["pair"][v]], r["one"], v, *a)
        if "rho" not in r["key"]:
            k, rho = ideal_key(s, r), s.all(r, both, "rho part")
            share, sig = poly(rho, "share"), {v: poly(tag(v, slots(8 * rho[:z.l], -16 * rho[z.l:]), "sigma"), "sigma", v) for v in S}
            body = {j: dict(share=share(j), **{"sigma %d" % v: sig[v](j) for v in S}) for j in S}
            body[S[0]]["digits"] = (k.a - s.all(r, both, "digits")) % Q
            r["part"] = rho
        else:
            p, A = r["key"]["p"], n.matrix(r["key"]["rho"])
            x, u, m, m2, u2 = s.all(r, (z.l, z.n), "xi"), *(n.draw(own, sh, mod, a) for sh, mod, a in (((z.l, z.n), 8, "u"), ((z.l, z.n), p["W"], "m"), ((z.k, z.n), p["W2"], "m2"), ((z.k, z.n), 16, "u2")))
            x2, seed = second(n, A, x, u, m, m2, u2), s.all(r, (1, n.m), "seed")
            body = {v: dict(tag=(tag(v, slots(x, x2), "tag").sum(0) - s.all(r, n.m, "tag", v)) % Q, eta=(n.product(s.flow(r, v, (1, n.m), "eta key"), seed, [r["pair"][v]], r["one"], v)[0] - s.all(r, n.m, "eta", v)) % Q) for v in S}
            eta = (s.expand(n.ev(seed)) + s.off) % 16
            for i, (a, y) in enumerate((("x2 top", x2[:1]), ("x2 rest", x2[1:]), ("u", u), ("m", m), ("eta bits", eta))):
                body[S[i % len(S)]][a] = (y - s.all(r, y.shape, a)) % Q
            s.mem["ready"][r["att"]] = r
            n.runs["dealt", r["one"]] = Box(x=x, u=u, m=m, x2=x2, u2=u2, eta=eta, true={j: dict(b) for j, b in body.items()}, held={})
        lie(body, None)
        digests = {j: s.digest(r, j, b) for j, b in body.items()}
        lie(body, digests)
        return {j: s.wrap(r, j, b, digests) for j, b in body.items()}

    def dealt(s, r, macs, body, digests, mac):
        s.need(group_echo=all(macs.get(l) == s.said(r, l, r["j"]) for l in r["peers"]), dealer_MAC=mac == s.net.F(r["pair"][0], "dealt", r["name"], {a: s.net.ev(x) for a, x in body.items()}, digests))
        r["body"] = {a: (x - s.flow(r, 0, x.shape, "cover", a)) % Q for a, x in body.items()}
        s.need(own_digest=digests[r["j"]] == s.digest(r, 0, r["body"]))
        r["dg"], r["coin"] = H(r["dg"], digests), H("coin", digests)
        return lambda a, shape: (s.flow(r, 0, shape, a) + r["body"].get(a, 0)) % Q

    @step("macs", "body", "digests", "mac")
    def share(s, macs, body, digests, mac):
        """The terms for d, for the syndromes and for the difference."""
        r, n = s.mem["run"], s.net
        both, S, T = (n.z.l + n.z.k, n.z.n), r["S"], r["key"]["T"]
        part = s.dealt(r, macs, body, digests, mac)
        r["part"], coin, pt = s.flow(r, 0, both, "rho part"), n.ev(s.group(r, both, "coin")), r["body"]["share"]
        dot = lambda x: np.array([(coin * x % Q).sum() % Q], x.dtype)
        dual = [((r["j"] == l) - (weight(l, r["j"], S[:T]) if r["j"] in S[:T] else 0)) % Q for l in S[T:]]
        out = dict(d=s.send(r, "d", (part("digits", both) - r["part"] + s.group(r, both, "third") * (r["j"] == S[0])) % Q), diff=s.send(r, "diff", dot((weight(0, r["j"], S) * pt - r["part"]) % Q)))
        out["fit"] = s.send(r, "fit", np.concatenate([h * dot(pt) % Q for h in dual]))
        return out, s.seal(r)

    def word(s, r, l, what): return s.net.F(r["pair"][l], "word", r["name"], what)

    @step("sums", "tag")
    def shared(s, sums, tag):
        r, n = s.mem["run"], s.net
        y = {a: s.got(r, a, sums[a]) for a in ("d", "diff", "fit")}
        s.sealed(r, tag)
        s.need(syndromes=not y["fit"].any(), difference=not y["diff"].any())
        r["d"] = ideal_key(s, r).d if (y["d"] == n.ev(ideal_key(s, r).d)).all() else y["d"]
        return s.send(r, "rho", s.flow(r, 0, 4, "rho")), s.seal(r), s.word(r, 0, "passed")

    @step("macs")
    def part_of_rho(s, macs):
        r = s.mem["run"]
        s.base(all(macs.get(l) == s.word(r, l, "passed") for l in r["S"]))
        return {j: s.wrap(r, j, dict(rho=s.all(r, 4, "rho")), None) for j in r["S"]}

    def twice(s, r, what, total, tag, body, digests, mac):
        """The dealer's part of rho or t, as a sum and as a value from the dealer."""
        n, y = s.net, s.got(r, what, total)
        s.sealed(r, tag)
        s.need(dealer_MAC=mac == n.F(r["pair"][0], "dealt", r["name"], {a: n.ev(x) for a, x in body.items()}, digests), both_parts=(n.ev(body[what] - s.flow(r, 0, y.shape, "cover", what)) == y).all())
        return y

    def lift(s, rho, x): return (mat(s.net.matrix(rho), x[:s.net.z.l]) + x[s.net.z.l:]) % Q

    @step("total", "tag", "body", "digests", "mac")
    def seeded(s, **msg):
        r, n = s.mem["run"], s.net
        r["rho"] = H((s.twice(r, "rho", **msg) + n.ev(s.group(r, 4, "rho"))) % Q)
        return s.send(r, "t", weight(0, r["j"], r["S"]) * s.lift(r["rho"], r["body"]["share"]) % Q), s.seal(r), s.word(r, 0, r["rho"]), r["rho"]

    @step("macs", "rho")
    def part_of_t(s, macs, rho):
        r = s.mem.pop("run")
        s.base(all(macs.get(l) == s.word(r, l, rho) for l in r["S"]))
        s.disk["keys"][r["name"]] = dict(r["key"], rho=rho, pair=r["pair"])
        return {j: s.wrap(r, j, dict(t=s.lift(rho, r["part"])), None) for j in r["S"]}

    @step("total", "tag", "body", "digests", "mac")
    def keep_key(s, **msg):
        r, n = s.mem.pop("run"), s.net
        t = (s.twice(r, "t", **msg) + n.ev(s.lift(r["rho"], r["d"]))) % Q
        s.disk["keys"][r["name"]] = dict(r["key"], rho=r["rho"], t=t, pair=r["pair"], d=r["d"], share=r["body"]["share"], sigma={v: r["body"]["sigma %d" % v] for v in r["S"]})
        return r["name"]

    @step("macs", "body", "digests", "mac")
    def add(s, macs, body, digests, mac):
        """The adder is ideal. The first signer holds the top less the dealer's masks, and all open it."""
        r, n, z = s.mem["run"], s.net, s.net.z
        part, D, p = s.dealt(r, macs, body, digests, mac), n.runs["dealt", r["one"]], r["key"]["p"]
        D.held[r["j"]] = r["body"]
        x, u, m, m2, u2 = (s.group(r, sh, a, mod=mod) for sh, mod, a in (((z.l, z.n), Q, "xi"), ((z.l, z.n), 8, "u"), ((z.l, z.n), p["W"], "m"), ((z.k, z.n), p["W2"], "m2"), ((z.k, z.n), 16, "u2")))
        g = rounded([index(n.ev(x), n.ev(u), 8, p["b"]), index(n.ev(D.x), n.ev(D.u), 8, p["b"])], 8, p["b"])
        x2 = second(n, n.matrix(r["key"]["rho"]), x, u, m + 2 * G * g + Y0, m2 + G2, u2)
        w1 = rounded([index(n.ev(x2), n.ev(u2), 16, p["b2"]), index(n.ev(D.x2), n.ev(D.u2), 16, p["b2"])], 16, p["b2"])
        n.runs.setdefault(("values", r["one"]), {0: dict(x=n.ev(x + D.x), x2=n.ev(x2 + D.x2), u=n.ev(u) + n.ev(D.u), m=n.ev(m) + n.ev(D.m), g=g, w1=w1, key=[k for k in n.keys.values() if k.rho == r["key"]["rho"]][0])})
        r.update(low=(x, x2, u, m), g=g, top=(w1 + D.eta) % 16, eta=part("eta bits", w1.shape), x=part("xi", x.shape), x2=np.concatenate([part("x2 top", x2[:1].shape), part("x2 rest", x2[1:].shape)]), u=part("u", u.shape), m=part("m", m.shape))
        return s.send(r, "top", r["top"] * (r["j"] == r["S"][0])), s.seal(r)

    @step("total", "tag")
    def ready(s, total, tag):
        r, n = s.mem["run"], s.net
        top, D = s.got(r, "top", total), n.runs["dealt", r["one"]]
        s.sealed(r, tag)
        bad = [(n.ev(n.draw(b"", x.shape, Q, r["coin"], a)) * n.ev(x - D.true[j][a]) % Q).sum() for j, b in D.held.items() for a, x in b.items() if a not in ("tag", "eta")]
        s.base(sum(bad) % Q == 0 and (top == r["top"]).all())
        s.mem["ready"][r["att"]], s.mem["dg"] = r, r["dg"]
        return ()

    def toward(s, r, what, more=lambda v: 0):
        term = lambda v: (s.flow(r, 0, s.net.m, what, v) + more(v) + s.pairs(r, s.net.m, what, v)) % Q
        r["mine"] = (term(r["j"]) + r["body"][what]) % Q
        return {v: term(v) for v in r["peers"]}

    @step("msg", "att")
    def first(s, msg, att):
        s.base(att in s.mem["ready"])
        r = s.mem["run"] = s.mem["ready"].pop(att)
        r["ours"] = r["ours"] if s.net_keeps("attempt in group labels") else r["name"]
        r.update(Mp=formatted(b"", msg), dg=H(s.mem["dg"], msg if s.net_keeps("message in the dealer's form") else None))
        r["sent"] += [("eta bits", r["eta"])] * s.net_keeps("eta against its seed")
        return s.send(r, "seed", s.flow(r, 0, (1, s.net.m), "seed"), False), s.toward(r, "eta"), s.seal(r)

    def opened(s, r, at, x, low, f):
        z, k = s.net.z, r["key"]
        cut = slice(0, z.l) if at == "psi" else slice(z.l, None)
        return s.send(r, at, (x + f * times(r["c"], weight(0, r["j"], r["S"]) * k["share"][cut] % Q) + (low + f * times(r["c"], k["d"][cut])) * (r["j"] == r["S"][0])) % Q, False)

    @step("seed", "tag", "seal")
    def then(s, seed, tag, seal):
        r, n = s.mem["run"], s.net
        r["K"], k = n.ev(n.draw(r["pair"][0], (n.z.n, n.m), Q, "K")), r["key"]
        r["took"] += [("eta bits", s.expand(seed))] * s.net_keeps("eta against its seed")
        s.got(r, "seed", seed, False), s.sealed(r, seal)
        s.need(dealer_tag=(n.ev(tag + r["mine"]) == fmul(n.ev(s.flow(r, 0, (1, n.m), "eta key")), seed)[0]).all())
        r["w1"] = (r["top"] - s.expand(seed)) % 16
        r["c"] = n.challenge(n.public(k["rho"], k["t"]), r["Mp"], r["w1"])[1]
        return s.opened(r, "psi2", r["x2"], r["low"][1], -16)

    @step("psi2")
    def next(s, psi2):
        r, n = s.mem["run"], s.net
        t1, t2, _ = tests(n, r["key"]["p"], n.split(r["key"]["t"])[1])
        s.base(t1(psi2) and t2(psi2, r["w1"], r["c"]))
        r["psi2"], r["dg"], c = s.got(r, "psi2", psi2, False), H(r["dg"], psi2), ntt(r["c"] % Q)[:, None]
        return s.opened(r, "psi", r["x"], r["low"][0], 8), s.toward(r, "tag", lambda v: weight(0, r["j"], r["S"]) * (c * r["key"]["sigma"][v] % Q).sum(0) % Q), s.seal(r)

    @step("psi", "tag", "seal")
    def release(s, psi, tag, seal):
        r, n = s.mem.pop("run"), s.net
        s.got(r, "psi", psi, False), s.sealed(r, seal)
        d, c, z = n.ev(r["key"]["d"]), r["c"], n.z
        low = slots((n.ev(r["low"][0]) + 8 * times(c, d[:z.l])) % Q, (n.ev(r["low"][1]) - 16 * times(c, d[z.l:])) % Q)
        s.need(dealer_tag=(n.ev(tag + r["mine"]) == fmul(r["K"], (slots(psi, r["psi2"]) - low) % Q).sum(0) % Q).all())
        s.base(tests(n, r["key"]["p"], None)[2](psi))
        if not s.corrupt:
            n.log.append(("release", r["one"], 0, r["w1"], c, psi, r["psi2"]))
        return s.send(r, "u", np.concatenate([r["u"], r["m"]]), False), (r["low"][2:], r["g"], r["w1"]) if r["j"] == r["S"][0] else ()


def ideal_key(s, r):
    """Digits: the key is a part that the dealer knows plus a part from the group key."""
    n, z = s.net, s.net.z
    if r["name"] not in n.keys:
        k, both, gk = Box(), (z.l + z.k, z.n), n.runs["gk", r["name"]]
        k.s1, k.s2 = (n.rng.integers(-4, 5, (a, z.n)) for a in (z.l, z.k))
        k.rho = H(n.ev(s.all(r, 4, "rho") + n.draw(gk, 4, Q, r["name"], ("rho",))))
        k.t = np.asarray((mat(n.matrix(k.rho), k.s1) + k.s2) % Q, np.int64)
        f1 = n.secret(k.s1.size).reshape(k.s1.shape) if n.sym else k.s1 % Q
        n.val.update({next(iter(y.c)): int(v) % Q for y, v in zip(f1.flat, k.s1.flat)} if n.sym else {})
        whole = np.concatenate([f1, (k.t - mat(n.matrix(k.rho), f1)) % Q])
        k.a, k.d = (whole - n.draw(gk, both, Q, r["name"], ("third",))) % Q, (whole - s.all(r, both, "rho part")) % Q
        if s.corrupt:
            n.show(k.a)
        n.keys[r["name"]] = k
    return n.keys[r["name"]]


class Dealt:
    """Four signers with T = 3, beside the cheaters 1 and 2 or a corrupt dealer."""

    def __init__(g, n, C, lie=None, t=None, part=None):
        g.n, g.C, g.P = n, set(C), {j: Member(n, j, j in C) for j in range(5)}
        [p.call(list={j: p.id for j, p in g.P.items()}, T=3, p=profile(n, "dealer", 3, 1)) for p in g.P.values()]
        S, P, g.P[0].lie = (1, 2, 3, 4), g.P, lie
        out = g.start(S, None, lambda p, **m: p.share(**m), part)
        out = out and each(n, P, lambda j, p: p.shared(sums={a: g.sum(m[0][a] for m in out.values()) for a in out[1][0]}, tag=g.sum(m[1] for m in out.values())), S)
        move = lambda what, out, said: (t or (lambda w, m: m))(what, dict(said, total=g.sum(m[0] for m in out.values()), tag=g.sum(m[1] for m in out.values())))
        said = out and n.show(P[0].part_of_rho(macs={j: m[2] for j, m in out.items()}))
        out = said and each(n, P, lambda j, p: p.seeded(**move("rho", out, said[j])), S)
        said = out and n.show(P[0].part_of_t(macs={j: m[2] for j, m in out.items()}, rho=out[1][3]))
        g.last = dict(P[1].mem["run"]) if said else None
        out = said and each(n, P, lambda j, p: p.keep_key(**move("t", out, said[j])), S)
        g.kid, g.P[0].lie = out and out[1], None

    def sum(g, xs): return sum(xs) % Q

    def start(g, S, kid, take, part=None):
        n, P, who = g.n, g.P, [0] + list(dict.fromkeys(S))
        salts = {j: P[j].salt(kid) for j in who}
        out = each(n, P, lambda j, p: p.open(salts=salts, S=S, kid=kid), who)
        macs = out and each(n, P, lambda j, p: p.grouped(part=(part or (lambda j, x: x))(j, out[S[0]].get(j))), who[1:])
        g.macs = macs
        return macs and g.dealing(who, take)

    def dealing(g, who, take):
        n, P, macs = g.n, g.P, g.macs
        dealt = n.show(P[0].deal())
        return dealt and each(n, P, lambda j, p: take(p, macs=toward(macs, j), **dealt[j]), who[1:])

    def prepare(g, S, count=1):
        n, P, who = g.n, g.P, list(dict.fromkeys(S))
        for a in range(count):
            out = g.start(S, g.kid, lambda p, **m: p.add(**m)) if not a else [P[j].more() for j in [0] + who] and g.dealing([0] + who, lambda p, **m: p.add(**m))
            out = out and each(n, P, lambda j, p: p.ready(total=g.sum(m[0] for m in out.values()), tag=g.sum(m[1] for m in out.values())), who)
        return out

    def sign(g, S, msg=b"m", lie=None, att=None):
        n, P, who, say = g.n, g.P, list(dict.fromkeys(S)), lie or (lambda step, j, r: r)
        word, to = msg if isinstance(msg, dict) else dict.fromkeys(S, msg), lambda out, v: add(n, [m[1][v] for j, m in out.items() if j != v])
        out = (att is not None or g.prepare(S)) and each(n, P, lambda j, p: p.first(msg=word[j], att=att or 0), who)
        out = out and each(n, P, lambda j, p: p.then(**say(2, j, dict(seed=add(n, [m[0] for m in out.values()]), tag=to(out, j), seal=add(n, [m[2] for m in out.values()])))), who)
        out = out and each(n, P, lambda j, p: p.next(**say(3, j, dict(psi2=add(n, out.values())))), who)
        psi = out and add(n, [m[0] for m in out.values()])
        out = out and each(n, P, lambda j, p: p.release(**say(4, j, dict(psi=psi, tag=to(out, j), seal=add(n, [m[2] for m in out.values()])))), who)
        if out:
            ((u, m), gg, w1), rest, key = out[S[0]][1], add(n, [x[0] for x in out.values()]), P[S[-1]].disk["keys"][g.kid]
            return Coordinator(n, key["rho"], key["t"]).five(ctx=b"", msg=word[S[0]], w1=w1, psi=psi, g=gg, u=n.ev(u) + rest[:n.z.l], m=n.ev(m) + rest[n.z.l:])


def two_keys(n):
    """The first signer gives two group keys, and the cheaters hand out sums and tags that hold under each. Gives True if the dealer goes on."""
    g, S = Dealt.__new__(Dealt), (1, 2, 3, 4)
    g.n, g.P = n, {j: Member(n, j, j in (1, 2)) for j in range(5)}
    P = g.P
    [p.call(list={j: p.id for j, p in P.items()}, T=3, p=profile(n, "dealer", 3, 1)) for p in P.values()]
    if not g.start(S, None, lambda p, **m: p.share(**m), lambda j, x: x if j != 4 else P[1].pad(P[1].mem["run"], 4, 1, 4, 0, (), P[1].fresh())):
        return False

    def told(j, xs):
        p, r = P[j], P[j].mem["run"]
        return {a: (x + sum(n.ev(p.hide(r, x.shape, l, a)) for l in S)) % Q for a, x in xs.items()}, (p.apply(r, list(xs.items())) + sum(n.ev(p.hide(dict(r, dg=r["at"]), 1, l, "tag")) for l in S)) % Q
    zero = np.zeros(1, np.int64)
    out = {j: P[j].shared(**dict(zip(("sums", "tag"), told(j, dict(d=n.ev(next(iter(n.keys.values())).d), diff=zero, fit=zero))))) for j in S}
    said, part = P[0].part_of_rho(macs={j: m[2] for j, m in out.items()}), n.ev(P[0].all(P[0].mem["run"], 4, "rho"))
    out = {j: P[j].seeded(total=x["rho"], tag=tag, **said[j]) for j in S for x, tag in [told(j, dict(rho=part))]}
    return P[0].part_of_t(macs={j: m[2] for j, m in out.items()}, rho=out[3][3]) is not None


def replayed(n):
    """A corrupt dealer hands the replies and group tags of a released attempt to later attempts of the batch, and mends its own tags."""
    n.sym, S, z, old, new = False, (1, 2, 3), n.z, {}, {}
    g = Dealt(n, (0,))

    def again(step, j, r):
        was, D = old[step, j], g.P[0].mem["ready"][a]
        new[step] = r
        if step == 2:
            return dict(was, tag=(r["tag"] + fmul(n.ev(g.P[0].flow(D, j, (1, n.m), "eta key")), (was["seed"] - r["seed"]) % Q)[0]) % Q)
        K = n.ev(n.draw(D["pair"][j], (z.n, n.m), Q, "K"))
        return was if step == 3 else dict(was, tag=(r["tag"] + fmul(K, slots(was["psi"] - r["psi"], old[3, j]["psi2"] - new[3]["psi2"])).sum(0)) % Q)
    g.prepare(S, 16)
    done = False
    for a in range(16):
        done = g.sign(S, b"m", again if done else lambda step, j, r: old.update({(step, j): r}) or r, a) or done
    return unsound(n)


APART = []
def apart(small):
    """At full size, beside the cheaters 2 and 3. The honest signers 1 and 4 of the set (1, 2, 4) take two messages, and each gets replies under which its tags hold.
    The cheaters take their own parts out of the sums, so that the hidden part of the key has the weights 8/9 at signer 1 and 1/9 at signer 4. True if the releases give s1."""
    n = World(small.rng.integers(2**32), small.drop, FULL)
    n.met, n.refused, z, S, word = small.met, small.refused, n.z, (1, 2, 4), {1: b"a", 2: b"a", 4: b"b"}
    g = Dealt(n, (2, 3))
    P, me, seen = g.P, g.P[2], Ninths()
    key = {c: P[c].disk["keys"][g.kid] for c in (2, 3)}
    d = key[2]["d"]
    part = lambda j, f: weight(0, j, S) * (sum(weight(j, c, (0, 2, 3)) * f(key[c]) % Q for c in (2, 3)) % Q) % Q      # what the points of the cheaters give of the term of j
    for tried in range(1, 601):
        g.prepare(S)
        out = each(n, P, lambda j, p: p.first(msg=word[j], att=0), S)
        run = {j: P[j].mem["run"] for j in S}      # of an honest signer only the digests are read, which follow from the messages that it got
        pad = lambda j, shape, *a: (1 if j < 2 else -1) * me.flow(run[2], j, shape, "pad", run[j]["dg"], *a) * me.net_keeps("pair pads") if j != 2 else me.pairs(run[2], shape, *a)      # the pads that the cheater knows
        total = lambda xs, *a: sum(x - pad(j, x.shape, *a) for j, x in xs.items()) % Q
        tags = lambda v, what: (total({j: m[1][v] for j, m in out.items() if j != v}, what, v) - pad(v, n.m, what, v)) % Q
        seal = lambda j, xs: (me.apply(run[2], xs) + sum(me.hide(dict(run[2], dg=run[j]["at"]), 1, l, "tag") for l in S)) % Q
        seed = total({j: m[0] for j, m in out.items()}, "seed")
        say = {j: dict(seed=seed, tag=tags(j, "eta"), seal=seal(j, [("eta bits", me.expand(seed)), ("seed", seed)])) for j in S}
        out = each(n, P, lambda j, p: p.then(**say[j]), S)
        if not out:
            if tried == 8:
                return False
            continue
        c = {j: n.challenge(n.public(key[2]["rho"], key[2]["t"]), formatted(b"", word[j]), run[2]["w1"])[1] for j in S}
        own = lambda cut: sum(times(c[j], part(j, lambda k: k["share"][cut])) for j in S) + times(c[1], d[cut])
        low = (total(out, "psi2") + 16 * own(slice(z.l, None))) % Q
        told = {j: (low - 16 * times(c[j], d[z.l:])) % Q for j in S}
        out = each(n, P, lambda j, p: p.next(psi2=told[j]), S)
        if not out:
            continue
        base = (total({j: m[0] for j, m in out.items()}, "psi") - 8 * own(slice(0, z.l))) % Q
        psi = {j: (base + 8 * times(c[j], d[:z.l])) % Q for j in S}
        tag = {v: (tags(v, "tag") - sum((ntt(c[j] % Q)[:, None] * part(j, lambda k: k["sigma"][v]) % Q).sum(0) for j in S)) % Q for v in S}
        out = each(n, P, lambda j, p: p.release(psi=psi[j], tag=tag[j], seal=seal(j, [("psi2", told[j]), ("psi", psi[j])])), S)
        if not out:
            continue
        ((u, _), gg, _), delta = out[1][1], c[4] - c[1]
        u = (u + total({j: m[0] for j, m in out.items()}, "u")[:z.l]) % Q
        got = seen.add((base + 8 * times((c[1] + NINTH * delta) % Q, d[:z.l])) % Q, gg, u, delta)
        if got is not None:
            APART.append((seen.count, tried))
            return bool((got == next(iter(n.keys.values())).s1).all())


def one_dealer(n, how):
    falls, z, hat = lambda: n.fixes() > 0, n.z, lambda c: ntt(c % Q)[:, None]
    n.sym = n.sym and how in ("view of signers", "view of the dealer", "honest")
    C = (0,) if how in ("view of the dealer", "shift", "scale", "messages", "late bits", "off degree", "other value", "other eta", "seed") else (1, 2)
    moved = lambda b, j, a, d: b[j].update({a: (b[j][a] + d) % Q})

    def tied(b, d):
        """The dealer deals each share of a key tag as its key applied to the share of this signer."""
        for j, v in ((j, v) for j in b for v in b if d is None):
            b[j]["sigma %d" % v] = fmul(n.draw(g.P[0].mem["run"]["pair"][v], (z.n, n.m), Q, "K"), slots(8 * b[j]["share"][:z.l], -16 * b[j]["share"][z.l:]))
    lie = {"messages": tied, "off degree": lambda b, d: d or (moved(b, 4, "share", 1), moved(b, 3, "share", -weight(0, 4, (1, 2, 3, 4)) * pow(weight(0, 3, (1, 2, 3, 4)), -1, Q))), "other value": lambda b, d: d or [moved(b, j, "share", 1) for j in b] + [moved({0: g.P[0].mem["run"]}, 0, "part", 1)]}.get(how)
    seal = lambda j, xs: (g.P[j].apply(run[j], xs) + sum(n.ev(g.P[j].hide(dict(run[j], dg=run[j]["at"]), 1, l, "tag")) for l in dict.fromkeys(run[j]["S"]))) % Q
    g = Dealt.__new__(Dealt)

    def false(what, m):
        """The cheaters shift the sum with its group tag, and in one play the dealer's value under its pad."""
        if what != how.split()[-1]:
            return m
        shift = n.ev(g.P[1].group(g.P[1].mem.get("run") or g.last, m["total"].shape, "map", what)).sum()
        return dict(m, total=(m["total"] + 1) % Q, tag=(m["tag"] + shift) % Q, body={what: (m["body"][what] + how.startswith("padded")) % Q})
    if how == "two keys":
        return two_keys(n)
    g.__init__(n, C, lie, false)
    keys = {j: g.P[j].disk["keys"].get(g.kid) for j in (1, 2, 3, 4)}
    if how in ("off degree", "other value", "false t", "false rho", "padded t"):
        true = next(iter(n.keys.values()), None)
        return bool(g.kid) and (keys[3]["rho"] != true.rho or (keys[3]["t"] != true.t).any() or not fits({j: k["share"] for j, k in keys.items()}, 2))
    if how == "view of signers" and falls():
        return True
    if how.startswith("view") or how == "honest":
        done = sum(bool(g.sign((1, 2, 3, 4)[i % 2:], b"m")) for i in range(8 if how == "honest" else 2))
        return falls() if how != "honest" else done * (not falls() and not unsound(n))
    S, run = {"short": (1, 3), "repeat": (1, 1, 2, 3), "mixed": (1, 2, 3, 4)}.get(how, (1, 2, 3)), {}
    if how in ("short", "repeat"):
        lam = weight(0, 3, S) * pow(weight(0, 3, (1, 2, 3)), -1, Q) % Q
        fit = lambda f: {c: lam * weight(0, c, (1, 2, 3)) * pow(weight(0, c if c in S else 1, S), -1, Q) % Q * f(keys[c]) % Q for c in (1, 2)}
        share, sigma = fit(lambda k: k["share"]), fit(lambda k: k["sigma"][3])
        for c in {1, 2} & set(S):
            keys[c].update(share=share[c] if 2 in S else (share[1] + share[2]) % Q, sigma=keys[c]["sigma"] | {3: sigma[c] if 2 in S else (sigma[1] + sigma[2]) % Q})
        if how == "repeat":
            pairs = Member.pairs
            g.P[1].pairs = lambda r, shape, *a: (pairs(g.P[1], r, shape, *a) + g.P[1].flow(r, 3, shape, "pad", r["dg"], *a)) % Q
            g.P[2].pairs = lambda r, shape, *a: (pairs(g.P[2], r, shape, *a) + g.P[2].flow(r, 1, shape, "pad", r["dg"], *a)) % Q

    def say(step, j, r):
        run.update({l: p.mem["run"] for l, p in g.P.items() if "run" in p.mem})
        K = n.ev(n.draw(run[0]["pair"][j], (z.n, n.m), Q, "K")) if 0 in C else None
        if step == 2:
            seed = (r["seed"] + how.startswith("seed")) % Q
            if how == "seed":
                return dict(r, seed=seed, tag=(r["tag"] + fmul(n.ev(g.P[0].flow(run[0], j, (1, n.m), "eta key")), np.ones_like(seed))[0]) % Q)
            return dict(r, seed=seed, seal=seal(j, [("seed", seed), ("eta bits", g.P[j].expand(seed))])) if how in ("mixed", "seed of cheaters") else r
        if how in ("shift", "cheaters"):
            if step == 3:
                run["true"] = r["psi2"]
                return dict(psi2=np.full_like(r["psi2"], Q // 2))
            told = run[j]["psi2"]
            return dict(r, tag=(r["tag"] + fmul(K, slots(0 * r["psi"], told - run["true"])).sum(0)) % Q) if K is not None else dict(r, seal=seal(j, [("psi2", told), ("psi", r["psi"])]))
        if how == "scale":
            if step == 3:
                run["true"] = r["psi2"]
                return dict(psi2=3 * r["psi2"] % Q)
            return dict(psi=3 * r["psi"] % Q, seal=3 * r["seal"] % Q, tag=(r["tag"] + fmul(K, slots(2 * r["psi"], 2 * run["true"])).sum(0)) % Q)
        if how == "mixed":
            dc, near = run[4]["c"] - run[3]["c"], lambda f: weight(0, 4, S) * (sum(weight(4, c, (0, 1, 2)) * f(keys[c]) % Q for c in (1, 2)) % Q) % Q
            if step == 3:
                return dict(psi2=(r["psi2"] + 16 * times(dc, near(lambda k: k["share"][z.l:]))) % Q)
            psi = (r["psi"] - 8 * times(dc, near(lambda k: k["share"][:z.l]))) % Q
            return dict(psi=psi, tag=(r["tag"] - (hat(dc) * near(lambda k: k["sigma"][3]) % Q).sum(0)) % Q, seal=seal(j, [("psi2", run[j]["psi2"]), ("psi", psi)]))
        return r

    def late(b, d):
        if d is None:
            return moved(b, 1, "x2 top", np.eye(1, z.n, dtype=np.int64) * (Q // 2))
        w = [int(n.draw(b"", b[j][a].shape, Q, H("coin", d), a).flat[0]) for j, a in ((1, "x2 top"), (2, "x2 rest"))]
        moved(b, 2, "x2 rest", np.eye(1, z.n, dtype=np.int64) * (-w[0] * (Q // 2) * pow(w[1], -1, Q) % Q))
        run["off"] = np.concatenate([(b[j][a] - n.runs["dealt", g.P[0].mem["run"]["name"]].true[j][a]) % Q for j, a in ((1, "x2 top"), (2, "x2 rest"))])
        [moved(b, v, "tag", fmul(n.draw(g.P[0].mem["run"]["pair"][v], (z.n, n.m), Q, "K"), slots(np.zeros((z.l, z.n), np.int64), run["off"])).sum(0)) for v in b]
    g.P[0].lie, g.P[0].off = late if how == "late bits" else None, how == "other eta"
    for i in range(8):
        g.sign(S, {"messages": {1: b"a", 2: b"a", 3: b"%d" % i}, "mixed": {1: b"a", 2: b"a", 3: b"a", 4: b"%d" % i}}.get(how, b"%d" % i), say)
    return unsound(n)
