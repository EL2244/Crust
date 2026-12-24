"""The steps among N holders for smoothed_inputs_toy.py, over an ideal adder (form "ideal") or on the engine on seeds (forms "coarse", "fine" and "packed")."""
from _rounding_inputs import *

rows = lambda x, k: x.reshape(-1, k).T
flat = lambda xs: np.stack(xs, 1).reshape(-1)


class Adder:
    """The functionality of section 1 on the smoothed rounding, with its shift and its two further powers."""

    def __init__(a, honest): a.honest, a.at = set(honest), {}
    def enter(a, b, j, I): a.at.setdefault(b.rid, Box(b=b, I={}, calls={}, spoiled=False, told=False, shift=0)).I[j] = I
    def whole(a, rid): return a.honest & set(a.at[rid].b.makers) <= a.at[rid].I.keys()

    def deliver(a, rid):
        x = a.at[rid]
        x.told = x.told or a.whole(rid) and not x.spoiled
        return x.told

    def shift(a, rid, by):
        x = a.at[rid]
        x.shift = x.shift if x.told else by

    def spoil(a, rid):
        x = a.at[rid]
        x.spoiled = not x.told
        return dict(x.I) if x.spoiled else None

    def true(a, rid, k):
        b = a.at[rid].b.d["b"]
        return (sum(I[k] for I in a.at[rid].I.values()) + a.at[rid].shift + 2**(b - 1)) % 2**(b + 4) >> b

    def top(a, rid, k):
        x = a.at[rid]
        return a.true(rid, k) if a.whole(rid) and all((k, i) in x.calls for i in a.honest & set(x.b.S)) else None


class Seat(E.Party):
    def panel(s, name, size):
        use = name[0][0] if isinstance(name[0], tuple) else name[0]
        return tuple(s.roles[use + " window"]) if use in ("add", "top", "low") else super().panel(name, size)


def program(b, r, first):
    """Steps 1 to 5 of a batch, for a code, with the dealers and windows of the request."""
    d, S, V = b.d, b.S, tuple(b.roles["dealers"])
    fine, k, pl, f = d["form"] != "coarse", max(d["code"]).bit_length(), d["b"] + 4, d["f"]
    m, mod = 1536 * b.K // k, Q if d["form"] != "coarse" else 2**(d["b"] + 4)
    U = [tuple(sorted(J for J, c in zip(V, d["code"]) if c >> t & 1)) for t in range(k)]

    def prog(s):
        own, wire, res = {}, {}, {}
        if fine:
            s.start_link(sorted(set(V)))
        for n, J in enumerate(V):
            w = 4 if fine else pl
            x, wire[n] = s.know(B, "src", ("a", n), w * m, J), list(s.draw(B, "src", ("a", n), w * m, J).reshape(w, m))
            own[n] = None if x is None else E.word(x.reshape(w, m))
            if fine:
                R, res[n] = s.know(P, "src", ("R", n), m, J), s.draw(P, "src", ("R", n), m, J)
                wire[n] = (s.number(("F", n), J, m, lambda R=R: E.larger(R)), wire[n])
                s.ties.append((("tie", n), res[n], [(wire[n][0], lambda lam: lam)]))
                own[n] = None if x is None else (Q * own[n] + R) // 16
        X0 = lambda t: Q * s.piece(U[t], E.Z, "src", ("X0", t), m).astype(np.int64) + s.piece(U[t], P, "src", ("R0", t), m) if fine else E.word(s.piece(U[t], B, "src", ("X0", t), pl * m).reshape(pl, m))
        lead = lambda t: first or min(set(s.prep) - set(U[t]))

        def term(j):
            x = rows(s.entry, k).copy()
            for t in range(k):
                x[t] -= sum(own[n] for n, J in enumerate(V) if J == j and d["code"][n] >> t & 1)
                x[t] -= (X0(t) // 16 if fine else X0(t)) if len(U[t]) == f and j == lead(t) and j not in U[t] else 0
            return x.ravel()
        cut = 23 - d["r"]
        D = s.sum("D", k * m, s.prep, term, None, mod, (lambda x: x >> cut) if fine else lambda x: x, mod, (lambda xs: sum((x << cut) + (1 << cut - 1) for x in xs) % Q) if fine else lambda xs: sum(xs) % mod)
        yield
        Dt, adds, x, arc, Xs = D.e.reshape(k, m), [], [], [], []
        for t in range(k):
            seed = len(U[t]) == f
            X = None if seed and s.j in U[t] else ((X0(t) if seed else 0) + (16 * Dt[t] + 8 * G if fine else Dt[t] + 2**(pl - 5))) % (16 * Q if fine else mod)
            low = None if X is None or not fine else E.larger(X % Q) if seed else E.larger(X % Q) >> 4 + cut << 4 + cut
            I = lambda X=X, low=low: E.bits((X // Q << pl - 4) * seed + (low >> 27 - pl) if fine else X, pl).ravel()
            last = (s.of_set(B, U[t], I, pl * m) if seed else I()).reshape(pl, m)
            arc.append(X // Q if fine and not seed else np.zeros(m, np.int64))
            Xs.append(X)
            ops = [E.cols(w[0])[27 - pl:] + w[1] if fine else w for n, w in wire.items() if d["code"][n] >> t & 1]
            adds.append(E.adder(s, ("add", t), ops + [list(last)], pl))
            if fine:
                x.append((sum(res[n] for n in res if d["code"][n] >> t & 1) + (s.of_set(P, U[t], lambda: X % Q, m) if seed else E.gamma(low))) % Q)
        w = (yield from E.par(*adds, *([s.link()] if fine else [])))[:k]
        out = dict(w=np.array([flat([a[i] for a in w]) for i in range(pl - 4, pl)]).reshape(4, b.K, 1536), arc=flat(arc).reshape(b.K, 1536), top={}, low={}, own={})
        if fine:
            out["x"] = flat(x).reshape(b.K, 1536)
        if d["form"] == "packed":
            xp = np.zeros((b.K, 3, 256), np.int64)
            for W in s.keys.sets:
                if s.j not in W:
                    part = (sum(s.piece(W, P, "src", ("R", n), m) for n, J in enumerate(V) if J not in W) + (Xs[0] % Q if W == U[0] else np.zeros(m, np.int64))).reshape(b.K, 2, 3, 256) % Q
                    phi = lambda z: lagrange((0,) + W, 0, Q, z)
                    xp += sum(part[:, i] * (phi(s.j) * pow(phi(a), -1, Q) * lagrange(d["slots"], a, Q, s.j) % Q) % Q for i, a in enumerate(d["slots"]))
            out["xp"] = xp % Q

        def ride():
            for v in sorted(set(S)):
                kap = np.tile(r["kappa"][v], (b.K, 1, 1)) if d["lasting"] else s.draw(K2, "src", ("kappa", v), 20 * b.K, v).reshape(b.K, 20, 5)
                out["own"][v] = np.tile(r.get("own kappa"), (b.K, 1)) if d["lasting"] else s.know(K2, "src", ("kappa", v), 20 * b.K, v)
                out["top"][v] = s.show("loose", K2, ("top", v), b.K, lambda kap=kap: np.concatenate([K2.dot(kap[i], E.pack(out["w"][:, i].ravel())) for i in range(b.K)]), 0, to=v)
                if fine:
                    out["low"][v] = s.show("loose", F, ("low", v), b.K, lambda v=v: np.concatenate([F.dot(r["K"][v], E.slots(out["x"][i])) for i in range(b.K)]), 0, to=v)
        s.riders[s.r + 1] = ride
        return out
    return prog


class Holder(Host):
    def roles(s, d, S, roles, makers):
        if d["form"] == "ideal":
            return
        inside = lambda xs, of, n: len(xs) == len(set(xs)) == n and set(xs) <= set(of)
        s.need(dealers=inside(roles["dealers"], makers if s.keeps("roles in the set") else range(1, d["N"] + 1), len(d["code"])), windows=all(inside(roles[w], makers, 2 * d["f"] + 1) for w in ("add window", "top window", "low window")))
        if d["form"] != "coarse":
            s.need(senders=inside(roles["low"], S, d["f"] + (2 if d["form"] == "packed" else 1)))

    @step("kid", "S", "K", "roles", "entries", "row?", "makers?", "first?")
    def prepare(s, kid, S, K, roles, entries, row=None, makers=None, first=None):
        b, r = s.join(kid, S, K, roles, entries, row, makers)
        d, n = b.d, max(K, 0) % 64
        y = gauss(s.net.rng, d["sy"], (n, 5, 256))
        W = (image(r["A"], y) + gauss(s.net.rng, d["sn"], (n, 6, 256))) % Q
        b.W = entry = index(W, d["b"] + 4, s.j == b.makers[0]) if d["form"] in ("ideal", "coarse") else W
        out = dict(rid=b.rid, delta=[s.hand(b, r, k, y[k]) for k in range(n)] if s.j not in b.S else None)
        if s.j in b.S or s.corrupt:
            b.token = {k: Box(y=y[k]) for k in range(n)}
        if d["form"] == "ideal":
            s.net.adder.enter(b, s.j, entry)
            if d.get("lent") and s.j not in b.S:
                out["tags"] = {i: flow(32, "dealt", s.key(r, kid, i), b.rid, s.j, i) for i in b.S}
            return out
        keys = Box(f=d["f"], sets=list(combinations(range(1, d["N"] + 1), d["f"])), seeds={s.j: r["seeds"]}, pairs=r["pairs"], kid=kid, mem={s.j: {}})
        b.eng = Seat(keys, s.j, dict(kid=kid, prep=b.makers, outs=(), carried=(), fix={}, salts=b.rid), ("salt",), entry=entry.reshape(-1))
        b.eng.roles = roles
        b.run = b.eng.batch(program(b, r, None if s.uses("first") else first))
        return out | dict(join=next(b.run))

    @step("rid", "tags?")
    def deliver(s, rid, tags=None):
        """Over the ideal adder. In the form in which helpers stay outside the engine, it also takes their tags."""
        b = s.batch[rid]
        if b.d.get("lent"):
            s.ends(b, helper_tags=tags == {j: flow(32, "dealt", s.key(s.rec(b.kid), b.kid, j), rid, j, s.j) for j in b.makers if j not in b.S})
        b.passed = s.net.adder.deliver(rid)
        s.write(kept={rid: copy.deepcopy(b)}) if not s.uses("memory") else None
        return b.passed

    @step("rid", "reply")
    def round(s, rid, reply):
        """One round of the engine, whose tests are those of the base."""
        b = s.batch.get(rid)
        if b is None or b.passed:
            raise Refused("held")
        ring = {W.name: W for W in E.CHECK}
        try:
            out = b.run.send({ring.get(k, k): v for k, v in reply.items()} if isinstance(reply, dict) else reply)
        except E.Stop as e:
            del s.batch[rid]
            raise Refused("engine: %s" % e)
        except StopIteration as end:
            b.out, b.passed = end.value, True
            return "passed"
        if isinstance(out, dict):
            return dict(verdict={v: {W.name: m for W, m in x.items()} for v, x in out.items()})
        b.places = [Box(name=p.name, n=p.n, ring=p.ring, mod=p.mod, join=p.join) for p in out]      # the public shape of the round
        return {p.name: p.msg for p in out if p.msg is not None}

    def label(s, b, k, use, v, Mp, *more):
        return (use, b.rid, k if s.uses("attempt in pads") else 0, v if s.uses("target in pads") else 0, Mp if s.uses("message in pads") else 0) + more

    def top_share(s, b, k, v): return K2.sc(E.weight(0, 0, s.j, b.S), b.out.top[v].mu[k:k + 1]) ^ b.eng.pads(K2, 1, None, b.S, *s.label(b, k, "tag", v, b.bound[k]))

    @step("rid", "k", "Mp", "targets?")
    def open(s, rid, k, Mp, targets=None):
        b, r = s.held(rid, k)
        s.bind(b, k, Mp)
        if b.d["form"] == "ideal":
            s.net.adder.at[rid].calls[k, s.j] = Mp
            return True
        targets = [v for v in b.S if v != s.j] if s.keeps("targets") or targets is None else targets
        w = B.pr(B.mul(E.weight(0, 0, s.j, b.S), b.out.w[:, k].ravel())) ^ b.eng.pads(B, 6144, None, b.S, *s.label(b, k, "top", 0, Mp))
        return dict(w=w, tags={v: s.top_share(b, k, v) for v in targets})

    @step("rid", "k", "w", "tag", "Mp?", "mu?", "S?", "arc?", "c?")
    def answer(s, rid, k, w, tag, Mp=None, mu=None, S=None, arc=None, c=None):
        b, r = s.held(rid, k)
        if k not in b.bound:
            raise Refused("held")
        pick = lambda rule, copy_, own: own if s.uses(rule) or copy_ is None else copy_
        if b.d["form"] == "ideal":
            s.ends(b, tag=lambda: np.array_equal(w, s.net.adder.true(rid, k)))
            w1 = w
        else:
            s.ends(b, form=E.fits(w, B, 6144) and E.fits(tag, K2, 1),
                   tag=lambda: (b.out.top[s.j].e[k] ^ tag ^ s.top_share(b, k, s.j) == K2.dot(b.out.own[s.j].reshape(-1, 20, 5)[k], E.pack(w))).all())
            w1 = (E.word(w.reshape(4, 1536)) + pick("arc", arc, b.out.arc[k])).reshape(6, 256) % 16
        Mp = pick("bound message", Mp, b.bound[k])
        ct, true = ball(pick("mu", mu, mu_of(r, Mp)), w1)
        s.did.append(Box(rid=rid, k=k, w1=w1, c=true, step="top"))
        if b.d["form"] in ("ideal", "coarse"):
            return s.respond(b, r, k, Mp, ct, true, pick("weights", S, b.S))
        t = b.token[k]
        s.need(low_once=not hasattr(t, "w1"))
        t.w1, t.ct, t.c, t.Mp, ch = w1, ct, true, Mp, ntt(pick("challenge", c, true))
        name = lambda use, v: s.label(b, k, use, v, Mp, w1 if s.uses("top in pads") else 0)
        part = lambda v: (F.sc(E.weight(2, 0, s.j, b.S), (b.out.low[v].mu[k:k + 1] - 16 * F.total(F.sc(ch, r["sigma"][v]))) % Q) + b.eng.pads(F, 1, None, b.S, *name("low tag", v))) % Q
        t.own, low, out = part(s.j), tuple(b.roles["low"]), dict(tags={v: part(v) for v in b.S if v != s.j})
        if s.j in low and b.d["form"] == "packed":
            out["psi"] = (b.out.xp[k] - 16 * intt(ch * ntt(r["s2p"]) % Q)) % Q
        elif s.j in low:
            out["psi"] = (E.weight(2, 0, s.j, low) * ((b.out.x[k] - 16 * intt(ch * ntt(r["s2"]) % Q).ravel()) % Q) + b.eng.pads(P, 1536, Q, low, *name("low", 0))) % Q
        return out

    @step("rid", "k", "psi", "tag", "early?")
    def release(s, rid, k, psi, tag, early=None):
        b, r = s.held(rid, k)
        t, d = b.token[k], r["d"]
        if not hasattr(t, "own"):
            raise Refused("held")
        s.ends(b, low_count=lambda: E.fits(psi % Q, P, 1536) and E.fits(tag % Q, F, 1), low_range=all((x % Q == x).all() for x in (psi, tag)),
               low_tag=lambda: ((b.out.low[s.j].e[k] + tag + t.own) % Q == F.dot(r["own K"], E.slots(psi % Q))).all())
        seen = psi if s.uses("tagged value") or early is None else early
        if seen.min() < window(d)[0] or seen.max() >= window(d)[1]:
            del b.token[k]
            return "closed"
        s.did.append(Box(rid=rid, k=k, w1=t.w1, c=t.c, step="release"))
        return s.respond(b, r, k, t.Mp, t.ct, t.c, b.S, t.w1, seen)


def window(d): return d["f"] * -(-Q >> d["b"]) + d["f"] + 1 + 16 * MARGIN, Q - d["f"] - 1 - 16 * MARGIN


def deal(net, d, seeds=None, key=None, link=None):
    """The dealer: one message for each holder, and the key."""
    rng, N, f, fine = net.rng, d["N"], d["f"], d["form"] in ("fine", "packed")
    net.met.add("degree")
    if "degree" not in net.drop and not f <= d["degree"] < d["T"]:
        net.refused.append(("dealer", "deal", "degree"))
        return None, None
    rho, s1, s2 = key or (rng.bytes(32), gauss(rng, 64, (5, 256)), rng.integers(-4, 5, (6, 256)) if fine else gauss(rng, d["ss"], (6, 256)))
    t, all_, salt = (image(M.expand_a(rho), s1) + s2) % Q, range(1, N + 1), rng.bytes(64)
    pairs, seeds = {p: rng.bytes(32) for p in combinations(all_, 2)}, seeds or {j: v for v in [{U: rng.bytes(32) for U in combinations(all_, f)}] for j in all_}
    keys = {j: dict(share=x, pairs={p: k for p, k in pairs.items() if j in p}, seeds={U: k for U, k in seeds[j].items() if j not in U}) for j, x in share(rng, [s1], d["degree"], N, PR).items()}
    give = lambda name, points: [keys[j].update({name: x}) for j, x in points.items()]
    net.met.add("dealt points")
    g = f * ("dealt points" not in net.drop)      # the degree of all points of the engine
    if fine:
        give("s2", share(rng, [s2], g, N, Q)), give("s2p", share(rng, [s2[:3], s2[3:]], f + ("packed degree" not in net.drop), N, Q, d["slots"]))
        net.met.add("packed degree")
        Kv = {v: rng.integers(0, Q, (256, 11)) for v in all_}
        give("own K", Kv)
        for name, val in (("K", Kv), ("sigma", {v: F.mul(x, E.slots(s2.ravel() % Q)) for v, x in Kv.items()})):
            pts = {v: share(rng, [x], g, N, Q) for v, x in val.items()}
            give(name, {j: {v: pts[v][j] for v in all_} for j in all_})
    if d["lasting"]:
        co = {v: [K2.values(rng.bytes(800), 20) for _ in range(g + 1)] for v in all_}
        net.met.add("own coins")
        if "own coins" in net.drop:      # one slope for the polynomials of all signers
            co = {v: [c[0]] + [x ^ co[1][0] ^ c[0] for x in co[1][1:]] for v, c in co.items()}
        nodes = (0,) + tuple(range(N + 1, N + 1 + g))
        give("own kappa", {v: c[0] for v, c in co.items()})
        give("kappa", {j: {v: np.bitwise_xor.reduce([K2.sc(E.weight(0, j, a, nodes), x) for a, x in zip(nodes, c)]) for v, c in co.items()} for j in all_})
    return send(net, {j: dict(link=link or d["dealer"], name=H(d), number=j, salt=salt, rho=rho, t=t, keys=keys[j]) for j in all_}), Box(rho=rho, s1=s1, s2=s2, t=t, pk=public(rho, t)["pk"])


def send(net, deals):
    """A dealer puts its messages on its links."""
    net.links = getattr(net, "links", set()) | {H(m["link"], j, m["name"], m["number"], m["salt"], m["rho"], m["t"], m["keys"]) for j, m in deals.items()}
    return deals
