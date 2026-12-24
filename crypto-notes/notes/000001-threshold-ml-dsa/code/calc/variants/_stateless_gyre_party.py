"""A party of the stateless signer on the Gyre circuit. It makes the tests of Tables A, B and E of proofs/stateless.md, and each rule that a play drops has a name. The tests made by must() have none."""
from itertools import combinations

from _stateless_gyre_circuit import *

CAP = 1024
PLAN = [("round", 1), ("round", 2), ("check", "A"), ("round", 5), ("check", "B")] + [("round", L) for L in range(8, 14)] + [("check", "C"), ("open", "E"), ("open", "psi"), ("end",)]
def good(x, *n): return isinstance(x, np.ndarray) and x.dtype == np.int64 and x.shape == n and (not x.size or x.min() >= 0 and x.max() < Q)
def name(dealer, pub): return G("kd", dealer, pub)
def provers(W): return sorted({h for win, _ in W for h in win})
def hashed(b): return b.get("o", b.get("v")) if b else None      # what a step adds to the view


class Holder(Party):
    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.disk, s.mem, s.passed, s.yes, s.gate, s.code, s.host, s.want = j, {}, {}, set(), set(), set(), net.code, s.fresh(), None
        s.sk, s.vk = net.pair("sig")

    def form(s, rule, x, other=None):
        """A field of a label, or a value that a rule forms. Corrupt parties run the code that honest ones run."""
        s.net.met.add(rule)
        return other if rule in s.net.drop else x

    def must(s, t):
        if not t:
            raise Refused("form")

    def expect(s, dealer, setting): s.want = (dealer, setting)      # the caller; setting holds parties, f, d and blocks
    def approve(s, kd, ctx, msg): s.yes.add((s.form("approval kd", kd), ctx, msg))
    def release(s, kd, msg): s.gate.add((kd, s.form("gate message", msg)))
    def restart(s): s.mem, s.passed = {}, set()

    @step("link", "pub", "share", "seeds", "pairs", "kd?")
    def take(s, link, pub, share, seeds, pairs, kd=None):
        s.must(s.want)      # one word of the caller takes one record
        dealer, want = s.want
        want = {k: s.form("caller " + k, x, pub[k]) for k, x in want.items()}      # without its rule, a field comes from the dealer's copy
        who, f, d, blocks = (want[k] for k in ("parties", "f", "d", "blocks"))
        n = len(who)
        s.must(all(pub[k] == want[k] for k in want))
        s.need(dealer=link == dealer, enough=n >= 2 * d + f + 1, distinct_keys=len(set(who)) == n,
               blocks_size=all(len(set(B)) == len(B) == d for B in blocks), blocks_cover=all(any(set(C) <= set(B) for B in blocks) for C in combinations(range(1, n + 1), f)))
        s.must(set(seeds) == {B for B in pub["blocks"] if s.j not in B} and set(pairs) == set(range(1, n + 1)) - {s.j} and who[s.j - 1] == s.vk)
        s.need(seed_hash=all(G("seed", k) == pub["hashes"][B] for B, k in seeds.items()))
        kd = s.form("form kd", None, kd) or name(dealer, pub if s.form("kd hashes", True) else {**pub, "hashes": 0})
        s.need(new_kd=kd not in s.disk)
        rec = dict(pub, s1=share, seeds=seeds, pairs=pairs, kd=kd, ck=s.form("cookie key", s.fresh(), s.host))
        s.disk[kd], s.want = (rec, G(rec)), None
        return kd

    def rand(s, c, n, kind, *label, van=None):
        """Labels that read a view take kd and the version through it, as in section 2 and Table B. Without "names through view" each label holds both itself."""
        label = (s.form("label kind", kind), *label, *s.form("names through view", (), (c["kd"], c["ver"])))
        return sum((vals(k, n, label) * lag((0,) + B, s.j)[0] % Q for B, k in c["seeds"].items() if van is None or van in B), zeros(n)) % Q

    def whole(s, rule, x): return s.form(rule, x, x * one(x.shape[-1]))      # values of K, or of F_q if the rule is dropped
    def names(s, c, rule, a): return [s.form(rule + " " + k, v) for k, v in (("version", c["ver"]), ("kd", c["kd"]), ("mu", c["mu"]), ("attempt", a))]

    def cookie(s, c, a, r, V, fact):
        """Only a cookie on a pass covers a step and a view."""
        more = s.form("cookie names step", (r,), ()) + s.form("cookie names view", (V,), ()) if fact == "passed" else ()
        return r, V, G("cookie", c["ck"], s.names(c, "cookie", a), s.form("cookie fact", fact), *more)

    def tag(s, c, kind, frm, to, V, *body):
        return G("tag", c["pairs"][frm if to == s.j else to], c["kd"], c["ver"], s.form("tag kind", kind), s.form("tag ends", (frm, to)), V and s.form(kind + " tag view", V), body)

    def tags(s, c, kind, V, *body): return {i: s.tag(c, kind, s.j, i, V, *body) for i in c["pairs"]}
    def holds(s, c, t, kind, i, V, *body): return i in c["pairs"] and t == s.tag(c, kind, i, s.j, V, *body)
    def item(s, c, h, V, W, proof): return "proof", c["kd"], c["ver"], h, s.form("signed view", V), s.form("signed lists", W), proof

    def start(s, c, a):
        p, label = c["p"], s.names(c, "label", a)
        st = {k: c[k] for k in ("rho", "t", "s1")}
        x = s.rand(c, p.inputs, "input", label) * (s.net.plant if a == 0 else 1)
        part = lambda n, w, kind: sum((vals(k, n, kind, label) % w - w // 2) * lag((0,) + B, s.j)[0] % Q for B, k in c["seeds"].items()) % Q
        st.update(a=s.form("label place", x, x[:1].repeat(p.inputs)), m=part(p.nl, p.width - c["narrow"], "m") if p.short_m else None, mv=part(p.nk, 9, "mv") if p.short_v else None)
        return dict(st, V=G("V", s.names(c, "view", a)), r=0, phase=[], void=False, memo={}, plan=[x for k, x in enumerate(PLAN) if k not in s.form("step", (), c["say"].get("skip", ()))])

    def round(s, c, st):
        """The values of a product round on the shares of this party."""
        if "round" not in st["memo"]:
            L, V = st["plan"][0][1], st["V"]
            (m, b, pl), (X, Y, v) = shape(c["p"], L), gates(c["p"], st, L)
            flat = lambda rule, x: s.form(rule, x, x[:1].repeat(len(x)))
            l = flat("mask place", s.rand(c, m, "mask", V))
            Z = [flat("zero place", s.rand(c, m + b, "zero", V, *s.form("zero number", (e,), ()))) * s.form("zero", 1, 0) * s.form("zero terms", 1, e == 1) for e in range(1, c["d"] + 1)]
            st["memo"]["round"] = dict(X=X, Y=Y, mask=l, l=np.concatenate([l, zeros(b), -v % Q]), Z=np.array([np.append(z, zeros(pl)) for z in Z]), wide=m + b)
        return st["memo"]["round"]

    def points(s, c, st):
        x = s.round(c, st)
        return (np.append((x["X"] * x["Y"] % Q).sum(1), zeros(len(x["l"]) - x["wide"])) - x["l"] + mix([s.j ** e for e in range(1, c["d"] + 1)], x["Z"])) % Q

    def lists(s, c, st, W):
        """The test on a list of windows. Gives the powers of gamma."""
        M, d = sum(len(x["o"]) for x in st["phase"]), c["d"]
        s.must(all(set(win) <= set(range(1, len(c["parties"]) + 1)) and len(i) and 0 <= i.min() and i.max() < M for win, i in W))
        flat = np.concatenate([np.arange(len(x["o"])) >= x["wide"] for x in st["phase"]])
        s.need(cover=np.array_equal(np.sort(np.concatenate([i for _, i in W])), np.arange(M)), distinct=all(len(set(win)) == len(win) for win, _ in W),
               window=all(len(win) == 2 * d + 1 for win, i in W if not flat[i].all()), plain_window=all(len(win) == d + 1 for win, i in W if flat[i].any()))
        g = powers(vals(G("gamma", s.form("gamma view", st["V"]), s.form("gamma lists", W)), c["p"].e), M)
        return g[s.form("numbers", np.arange(M), np.concatenate([np.arange(len(x["o"])) for x in st["phase"]]))]

    def claim(s, c, st, W, g, h):
        """X, Y, the linear part, the masks and the number of halving rounds for prover h, on the shares of this party."""
        w, e, base = zeros(len(g)), c["p"].e, 0
        inside = np.zeros(len(g), bool)
        for win, i in W:
            if h in win:
                w[i], inside[i] = lag(win, 0)[win.index(h)], True
        w, lin, X, Y = g * w[:, None] % Q, zeros(e), [zeros(0, e)], [zeros(0)]
        for x in st["phase"]:
            n, k = len(x["o"]), np.flatnonzero(inside[base:base + x["wide"]])
            lin = (lin + (w[base:base + n] * ((mix([h ** q for q in range(1, c["d"] + 1)], x["Z"]) - x["l"]) % Q)[:, None] % Q).sum(0)) % Q
            X.append((w[base + k][:, None] * x["X"][k][..., None] % Q).reshape(-1, e))
            Y.append(x["Y"][k].ravel())
            base += n
        X, Y = np.concatenate(X), np.concatenate(Y)[:, None] * one(e)
        n = depth(len(X))
        M = s.rand(c, e * (2 * n + 4), "proof", s.form("mask view", st["V"]), G(s.form("mask lists", W)), s.form("mask prover", h)).reshape(-1, e)
        M = s.whole("mask whole", s.form("mask number", M, M[:1].repeat(len(M), 0)))
        M = np.concatenate([M[:-2] * s.form("proof masks", 1, 0), M[-2:] * s.form("blinds", 1, 0)])
        pad = lambda v: np.concatenate([v, zeros(2 ** n - len(v), e)])
        return pad(X), pad(Y), lin, M, n

    def levels(s, st, W, h):
        """The number of halving rounds in the proof of h."""
        mine, edge = np.concatenate([i for win, i in W if h in win]), np.cumsum([0] + [len(x["o"]) for x in st["phase"]])
        return depth(sum(int(((mine >= a) & (mine < a + x["wide"])).sum()) * x["X"].shape[1] for a, x in zip(edge, st["phase"])))

    def chain(s, st, W, h, nu): return G("chain", st["V"], W, h, s.form("chain sum", nu))
    def link(s, c, last, two): last = G("link", last, s.form("chain values", two)); return last, vals(last, c["p"].e)

    def prove(s, c, st, W, g, lie=None):
        """nu and the proof. lie gives a corrupt prover another sum or other values."""
        key = ("proof", G(W))
        if key not in st["memo"] or lie:
            X, Y, lin, M, n = s.claim(c, st, W, g, s.j)
            nu, P = (lin + dot(X, Y) + (lie or {}).get("nu", 0)) % Q, []
            last = s.chain(st, W, s.j, nu)
            for k in range(n + 1):
                if k == n:
                    X, Y = np.stack([M[-2], X[0]]), np.stack([M[-1], Y[0]])
                h = len(X) // 2
                two = (np.stack([dot(X[:h], Y[:h]), dot((2 * X[h:] - X[:h]) % Q, (2 * Y[h:] - Y[:h]) % Q)]) - M[2 * k:2 * k + 2] + (lie or {}).get(k, 0)) % Q
                P.append(two)
                last, r = s.link(c, last, two)
                X, Y = fold(X, r), fold(Y, r)
            if lie:
                return nu, np.concatenate(P)
            st["memo"][key] = nu, np.concatenate(P)
        return st["memo"][key]

    def ends(s, c, st, W, g, proofs):
        """The points of the three ends of each listed prover."""
        key = ("ends", G(W, proofs))
        if key not in st["memo"]:
            out = []
            for h, nu, P in proofs:
                X, Y, lin, M, n = s.claim(c, st, W, g, h)
                s.must(good(nu, c["p"].e) and good(P, 2 * n + 2, c["p"].e))
                last, S = s.chain(st, W, h, nu), (nu - lin) % Q
                for k in range(n + 1):
                    last, r = s.link(c, last, P[2 * k:2 * k + 2])
                    g0, g2 = (M[2 * k:2 * k + 2] + P[2 * k:2 * k + 2]) % Q
                    if k == n:
                        s.must(not np.array_equal(r, one(len(r))))
                        X, Y = np.stack([M[-2], X[0]]), np.stack([M[-1], Y[0]])
                    S, X, Y = quad(g0, S if k == n else (S - g0) % Q, g2, r), fold(X, r), fold(Y, r)
                v = s.rand(c, 3 * len(r), "vanish", G("proof", st["V"], W, h, s.form("vanish proof", (nu, P))), van=h).reshape(3, -1)
                out.append((np.stack([X[0], Y[0], S]) + s.whole("vanish whole", s.form("vanish end", v, v[:1].repeat(3, 0))) * s.form("vanish", 1, 0)) % Q)
            st["memo"][key] = np.array(out)
        return st["memo"][key]

    def listed(s, W, proofs): s.need(provers=[x[0] for x in proofs] == provers(W))
    def vector(s, c, st): return gates(c["p"], st, 14) if ("open", "E") in st["plan"] else response(c["p"], st)      # the next opening of the plan, which a party without "asked" gives at any step

    def checked(s, c, st, b):
        """Step 3 of the check."""
        W, proofs, d = b["W"], b["proofs"], c["d"]
        g = s.lists(c, st, W)
        s.listed(W, proofs)
        own = s.ends(c, st, W, g, proofs)
        got = {i: v for i, (v, t) in b["ends"].items() if i != s.j and good(v, *own.shape) and (not s.keeps("ends tags") or s.holds(c, t, "ends", i, st["V"], W, s.form("ends proofs", proofs), v))}
        s.need(ends_count=len(got) >= d + c["f"])
        pts = got | s.form("ends own", {s.j: own}, {})
        first = dict(list(pts.items())[:d + 1])
        s.need(ends_fit=lambda: fits(pts, d), product=lambda: all(np.array_equal(by_k(*at(first, h)[k][:2]), at(first, h)[k][2]) for k, (h, _, _) in enumerate(proofs) if h in provers(W)),
               sum=lambda: np.array_equal(sum(x[1] for x in proofs) % Q, (g * np.concatenate([x["o"] for x in st["phase"]])[:, None] % Q).sum(0) % Q))

    def opened(s, c, V, what, own, b):
        """The robust opening."""
        s.must(len(b["vecs"]) == c["d"] and all(good(v, len(own)) for v in b["vecs"].values()) and set(b["vecs"]) <= set(range(1, len(c["parties"]) + 1)))
        s.need(others=s.j not in b["vecs"])
        pts = {s.j: own} | b["vecs"]
        ok = [i for i, t in b["tags"].items() if i != s.j and (not s.keeps("open tags") or s.holds(c, t, "open", i, V, s.form("open step", what), G(at(pts, i))))]
        s.said = sorted(set(b["tags"]) - set(ok))      # the report that goes with a refusal
        s.need(open_count=len(ok) >= c["d"] + c["f"])
        return at(pts, 0)

    def absorb(s, c, st, b, free):
        """Takes one step of the transcript. free: a pass stands for its tests."""
        now, p, new = st["plan"][0], c["p"], dict(st, r=st["r"] + 1, plan=st["plan"][1:], memo={})
        kinds = dict(round=[{"o"}], check=[set(), {"W", "proofs", "ends"}], open=[{"v"}, {"v", "vecs", "tags"}])[now[0]]
        s.need(entry_fields=set(b or ()) in kinds)
        s.must(kinds[0] <= set(b or ()))
        if hashed(b) is not None:
            new["V"] = G("V", st["V"], s.form("view values", hashed(b)))
        if now[0] == "round":
            x, o = s.round(c, st), b["o"]
            s.must(isinstance(o, np.ndarray) and o.shape == x["l"].shape)
            s.need(range=good(o, len(o)))
            new["phase"] = st["phase"] + [dict(x, o=o % Q)]
            after(p, new, now[1], x["mask"], o)
            if new["void"]:
                new["plan"] = [("check", "A" if now[1] == 1 else "B"), ("end",)] if s.form("void checked", True) else [("end",)]
        if not s.keeps("keep tested"):
            s.mem[c["at"], new["r"], new["V"]] = dict(new, phase=[]) if now[0] == "check" else new
        if now[0] == "check":
            new["phase"] = []
            if not free and s.keeps("check " + now[1]):
                try:
                    s.must(b)
                    s.checked(c, st, b)
                except Refused:
                    if s.keeps("pass first"):
                        raise
                    new["owed"] = True
        if now[0] == "open":
            own, v = s.vector(c, st), b["v"]
            s.must(good(v, len(own)))
            if not free and not s.corrupt:
                s.must(set(b) == {"v", "vecs", "tags"})
                formed = s.opened(c, st["V"], now[1], own, b)
                s.need(copy_equal=np.array_equal(v, formed))
                v = formed
            if now[1] == "E":
                new["w1"] = (digits(v, 16, 5)[:p.nk] + 1 - st["D"]) % 16
                new["c"] = p.ball(challenge(c["mu"], new["w1"]))
            else:
                new["psi"], new["psi2"] = v[:p.nl], v[p.nl:]
        return new

    def replay(s, c, a, start, rounds, cookie):
        c["at"] = s.form("memory names", (c["kd"], c["ver"], c["mu"], a))
        st = s.mem.get((c["at"], *start)) if start else s.start(c, a)
        if st is None:
            return None
        views = {st["r"]: st["V"]}
        for k, b in enumerate(rounds, st["r"]):
            views[k + 1] = views[k] if hashed(b) is None else G("V", views[k], s.form("view values", hashed(b)))
        upto = max([k for k, V in views.items() if (c["at"], k, s.form("pass view", V)) in s.passed] + [-1])
        if cookie:
            ok = cookie[0] in views and (not s.keeps("cookie mac") or cookie == s.cookie(c, a, *cookie[:2], "passed")) and (not s.keeps("cookie view") or views[cookie[0]] == cookie[1])
            s.must(ok or s.form("cookie absent", True))
            upto = max(upto, s.form("cookie step", cookie[0], 99) if ok else -1)
        for b in rounds:
            s.must(st["plan"][0] != ("end",))
            st = s.absorb(c, st, b, st["r"] < upto)
            if "owed" in st:
                continue
            if st["plan"][0][0] != "round" or not c["p"].full:
                s.mem[c["at"], st["r"], st["V"]] = st
            if b is not None and "o" not in b:
                s.passed.add((c["at"], st["r"], s.form("pass view", st["V"])))
        s.must("owed" not in st)
        s.mem[c["at"], st["r"], st["V"]] = st
        return st

    def failed(s, c, st): return st["void"] or not s.form("verdict", None, c["say"].get("verdict")) and not c["p"].test(st["w1"], st["psi"], st["psi2"], st["c"], st["t"])

    def rejected(s, c, b, x):
        if isinstance(x, dict):      # a transcript, which may start from a state or hold a cookie
            st = s.replay(dict(c, say={}), b, x["start"], x["rounds"], x["cookie"])
            return st is not None and st["plan"][0] == ("end",) and s.failed(dict(c, say={}), st) or not s.keeps("rejection read")
        return x is not None and (x[2:] == s.cookie(c, b, None, None, "rejected")[2:] or not s.keeps("rejection mac"))

    def setting(s, kd, ctx, msg, say):
        s.must(kd in s.disk)
        rec, digest = s.disk[kd]
        s.need(approved=(s.form("approval kd", kd), ctx, msg) in s.yes, digest=lambda: G(rec) == digest, context=len(ctx) <= 255)
        code, p = s.form("version", None, say.get("code")) or s.code, s.net.size(len(rec["blocks"]))
        return dict(rec, say=say, p=p, ver=G("ver", code), narrow=int(code[1] or 0), gated=code[2], mu=s.form("mu", None, say.get("mu")) or p.mu(p.pk(rec["rho"], rec["t"]), ctx, msg))

    @step("kd", "ctx", "msg", "a", "lead", "start", "rounds", "cookie", "rejections", "do", "say?")
    def ask(s, kd, ctx, msg, a, lead, start, rounds, cookie, rejections, do, say={}):
        """One request. say holds the fields that a party drops while it keeps the rule which forms them."""
        s.said = None
        c = s.setting(kd, ctx, msg, say)
        s.must(type(a) is int and (lead == s.j or lead in c["pairs"]))
        s.need(attempt_low=a >= 0, attempt_high=a < CAP)
        st = s.replay(c, a, start, rounds, cookie)
        out = dict(lacks=True) if st is None else s.act(c, st, a, ctx, msg, rejections, do)
        req = G(kd, ctx, msg, a, start, rounds, cookie, rejections, do)
        return dict(out, tag=None if lead == s.j else s.tag(c, "answer", s.j, lead, None, s.form("answer request", req), out))

    def act(s, c, st, a, ctx, msg, rejections, do):
        V, now = st["V"], st["plan"][0]
        s.must(do[0] in ("points", "prove", "ends", "open", "end"))
        s.need(asked=dict(points="round", prove="check", ends="check").get(do[0], do[0]) == now[0])
        out = dict(cookie=s.cookie(c, a, st["r"], V, "passed"))
        if do[0] == "points":
            s.must(good(do[1], len(do[1])) and rising(do[1].tolist()) and (do[1] < len(s.round(c, st)["l"])).all())
            return dict(out, points=s.points(c, st)[do[1]])
        if do[0] == "prove":
            W = do[1]
            g = s.lists(c, st, W)
            s.must(s.j in provers(W) or s.corrupt)
            proof = s.prove(c, st, W, g)
            return dict(out, proof=proof, tags=s.tags(c, "proof", V, s.form("tag lists", W), proof), sig=s.net.sign(s.sk, s.item(c, s.j, V, W, proof)) if do[2] else None)
        if do[0] == "ends":
            _, W, proofs, tags, sigs = do
            g = s.lists(c, st, W)
            s.listed(W, proofs)
            s.need(own_proof=lambda: all(plain(x[1:]) == plain(s.prove(c, st, W, g)) for x in proofs if x[0] == s.j))
            signed = lambda h, x: h in sigs and (not s.keeps("signature") or s.net.valid(c["parties"][h - 1], sigs[h], s.item(c, h, V, W, x)))
            miss = [h for h, *x in proofs if h != s.j and not s.holds(c, tags.get(h), "proof", h, V, s.form("tag lists", W), x) and not signed(h, x)]
            if miss and s.keeps("proof tags"):
                s.must(s.keeps("false tag") or all(tags.get(h) is None for h in miss))
                return dict(out, complain=miss)
            v = s.ends(c, st, W, g, proofs)
            return dict(out, ends=v, tags=s.tags(c, "ends", V, W, s.form("ends proofs", proofs), v))
        if do[0] == "open":
            v = s.vector(c, st)
            return dict(out, vec=v, tags=s.tags(c, "open", V, s.form("open step", now[1]), G(v)))
        s.need(void_cookie=not st["void"] or now == ("end",))
        if s.failed(c, st):
            return dict(rejected=s.cookie(c, a, None, None, "rejected"))
        s.need(rejections=lambda: all(s.rejected(c, b, rejections.get(b)) for b in range(a)), gate=ctx != c["gated"] or (c["kd"], s.form("gate message", msg)) in s.gate)
        return dict(m=packed((st["m"] + s.form("offset", c["p"].off, 288)) % Q, 1024, 2))
