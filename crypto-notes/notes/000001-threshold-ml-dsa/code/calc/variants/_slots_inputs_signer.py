"""An online party of proofs/exact-on-slots.md: Table C, on the schedules of section 3."""
from _slots_inputs_holder import *

COPIES = dict(slots="slots from the record", wires="wires from the record", packs="packed places from the profile", cut="coordinates from the profile", panel="senders from the profile")


class Signer(Holder):
    @kit.step("kid", "O", "S", "mu", "digest", "attempts", "gates", "approval", *[x + "?" for x in COPIES])
    def start(s, **req):
        q, mem, p = Box(**req), s.mem, s.prof; key = s.keys[q.kid]; atts, gates = [mem[a] for a in q.attempts], [mem[g] for g in q.gates]; prep = atts[0].facts[2]; once = lambda x: len(set(x)) == len(x)
        for field, rule in COPIES.items():
            if field in req and s.keeps(rule): raise Refused(rule)      # only plays send these copies, which differ from the formed values
        must(once(q.O) and len(q.O) == p.T and s.j in q.O and set(q.O) <= set(prep) and once(q.S) and len(q.S) == p.nS and set(q.S) <= set(q.O), "sets")
        must(once(q.attempts) and once(q.gates) and 0 < len(gates) <= len(atts) <= 16 and all(a.state == "ready" for a in atts) and all(g.state == "free" for g in gates), "items")
        must(all(x.facts == (q.kid, key.su, prep, tuple(sorted(q.O)) if p.flag and p.T < p.M else None) for x in atts + gates), "record")
        must(s.corrupt or s.j not in q.S or any((kid, message_rep(key.pub.pk, M), H("message", M)) == (q.kid, q.mu, q.digest) for kid, M in s.approved), "approval")
        must(s.corrupt or q.approval is None or p.approve and s.kept == (q.approval, q.kid, q.mu, q.digest, sorted(q.O), sorted(q.S)), "kept approval")
        packs = req.get("packs", p.packs); covers = {}
        if packs: s.need(O_holds_all_preparers=set(q.O) == set(prep)); covers = s.packs(key.su, "run")
        must(all(hasattr(a, x) for a in atts for x in ["top"] * ("top" in packs) + ["x"] * ("low" in packs)) and all(hasattr(mem[a.K], "y2" if "low" in packs else "y") for a in atts), "sharings")
        g0 = digest("run", req); t = Steps(s, p, q.O, g0, covers); t.rid, t.cut = "run", req.get("cut", p.cut)
        if packs and s.uses("covers over the preparers"): t.made = prep      # else over O
        for a in atts: a.state = "running"
        for g in gates: g.state = g0
        return s.begin(g0, t, lambda t: s.run(t, q, req, key, atts, gates, packs))

    def run(h, s, q, req, key, atts, gates, packs):
        prof, O, f, pub, omega = h.prof, s.prep, s.f, key.pub, h.net.omega; R, ring = (f + 1) * (2**BITS - 1), 2 * tuple(sorted(O))
        few = req.get("panel") or tuple(sorted(O))[:(3 if prof.flat else 2) * f + 1]      # as many as the degree of Shift asks
        wide, tight, lowpack = None if "fetch" in packs else O, None if "shift" in packs else O if s.uses("Shift from all") else few, "low" in packs
        def read(item, field):
            """A wire that the record binds to an item, in the slot of the record."""
            x, t = getattr(h.mem[req.get("wires", {}).get((item.name, field), item.name)], field), req.get("slots", {}).get((item.name, field))
            return x if t is None else Box(v=x.v, s=np.broadcast_to(t, np.shape(x.s)))
        def lab(a, *role): return (a.name if s.uses("attempt in labels") else (a.name[0], a.i),) + role
        def go(makes):      # one round; each attempt keeps its own rows
            out = [make() for make in makes]
            for t, done in [(t, t.done) for t in s.places]: t.done = lambda e, t=t, done=done: (setattr(s, "rows", atts[t.name[-1]].rows), done(e))
            yield from s.round()
            return out
        def check(a, n, now=True, gate=None):
            mine, a.rows, s.lab = a.rows, [], lab(a, "check", n); tested = yield from s.tested(mine, prof.flat)
            if gate and not prof.late: gate.state = "spent"
            v = s.verdict(tested)
            if now:
                yield from s.round()
                passed(v, n)
            return v
        def passed(v, n): h.need(**{"own_pass_before_" + ("Low" if n == 1 else "Release"): v.ok})
        def cut(name, ring_, a, n, parts, packed):
            """An open place of degree one, packed or cut among panels of f + 1."""
            if packed: return [lambda: s.put("open", ring_, (name, 0, a.i), n, [x for t, v in parts for x in linear(t, v)])]
            ends = [n * i // len(O) for i in range(len(O) + 1)]
            one = lambda i: s.put("open", ring_, (name, i, a.i), ends[i + 1] - ends[i], [x for t, v in parts for x in linear(np.broadcast_to(t, n)[ends[i]:ends[i + 1]], v[ends[i]:ends[i + 1]])], tuple(sorted(ring[i:i + f + 1])))
            return [lambda i=i: one(i) for i in range(len(O)) if ends[i + 1] > ends[i]]
        def top(a):
            if "top" in packs: h.need(own_test_of_approval=approved)
            w = read(a, "top" if "top" in packs else "w1")
            if "top" in packs or prof.approve: return cut("top", B, a, 6144, [(w.s, w.v)], "top" in packs)
            return [lambda: s.put("open", B, ("top", 0, a.i), 6144, linear(w.s, w.v), q.S if prof.fixed else O)]
        def shifts(a, x, t):
            polys = dict(w=range(5, 11), K=range(3), F=range(3, 5))[x]
            if (x, t) not in a.e: a.e[x, t] = np.stack([times(a.c, key.p[i, t], p) for i in polys]).reshape(-1, 64 if x == "w" else 32)
            return a.e[x, t]
        def keyq(a, first, home):      # c times the key modulo q, each place in the slot that 'home' names
            out = np.zeros(len(home), np.int64)
            for t, i in lanes(home, len(home)):
                for u in np.unique(i // 256): k = i[i // 256 == u]; out[k] = times(a.c, key.q[first + int(u), t], Q)[k % 256]
            return home, out
        item = lambda a, x: a.P if x == "K" else a
        def first(x, b): return OFF[x] + (np.arange(len(b.v)) if s.uses("weights through slots") else rank(np.broadcast_to(b.s, len(b.v))))
        def fetch(a, x):
            b = read(item(a, x), x + "b"); J, n = len(b.v), 16 if x == "F" else 24; hs, at = np.arange(n), first(x, b)
            parts = [piece(t, (js[:, None] * n + hs).ravel(), val=(b.v[js] @ shifts(a, x, t).T % p).ravel(), join=(b.v[js], shifts(a, x, t), at[js], hs + 1)) for t, js in lanes(b.s, J)]
            a.Y[x] = s.put("kept", N_, ("fetch", x, a.i), J * n, parts, wide, pair=(np.repeat(at, n), np.tile(hs + 1, J)), label=lab(a, "fetch", x if x == "w" or s.uses("part in the position") else "nonce"))
        def shifted(a, x, Y):
            u, z = read(item(a, x), x + "a"), read(item(a, x), x + "zeta"); J = len(u.v)
            return [piece(t, js, [(u.v[js, k], Y(t, js)[:, k]) for k in range(u.v.shape[1])]) for t, js in lanes(u.s, J)] + linear(z.s, z.v), (first(x, u), np.zeros(J, int))
        def shift(a, x):
            b = read(item(a, x), x + "b"); J = len(b.v)
            if tight is None: h.need(degree_two_in_a_bundle=not prof.flat)
            parts, pair = shifted(a, x, (lambda t, js: b.v[js] @ shifts(a, x, t).T % p) if prof.flat else lambda t, js: a.Y[x].v.reshape(J, -1)[js])
            a.v[x] = s.put("open", N_, ("shift", x, a.i), J, parts, tight, not prof.flat, pair)
        def late(a, x):
            J = len(a.v[x].e); parts, pair = shifted(a, x, lambda t, js: a.Y[x].v.reshape(J, -1)[js])
            a.rows.append(Box(ring=N_, name=("shift", x, a.i), n=J, pieces=parts + linear(0, -a.v[x].e % p), pair=pair))
        def mark(a, x):
            A_, B_, lam = (read(item(a, x), x + t) for t in ("A", "B", "lam")); J = len(lam.v)
            T = (np.arange(34 * 32).reshape(1, 34, 32) + a.v[x].e[:, None, None] + 196) % p < 393
            full, some = T.all(2), T.any(2) & ~T.all(2); at = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, at, 1); r = np.arange(J)
            prods = [(A_.v[r, at[:, i]] * use[:, i], np.bitwise_xor.reduce(B_.v * T[r, at[:, i]], 1)) for i in range(3)]; lin = lam.v ^ np.bitwise_xor.reduce(A_.v * full, 1)
            a.m[x] = s.put("open", B, ("mark", x, a.i), J, [piece(t, js, [(u[js], v[js]) for u, v in prods], lin[js]) for t, js in lanes(lam.s, J)], O)
        def each(live, *steps): return go([lambda a=a, t=t, x=x: t(a, x) for a in live for t, xs in steps for x in xs])
        def keep(live, xs):
            for a in live:
                if any(a.m[x].e.any() for x in xs): a.state = "closed"; h.shut(a.name)
            live = [a for a in live if a.state == "running"]; must(live, "mark " + xs)
            return live
        def spent(live):
            for a in live: must(h.corrupt or h.state(a.P, a.tag) == ("bound", a.name), "K bound"); h.mark(a.P, a.tag, "spent")
        def low(a, gate):
            m, inv = read(gate, "m"), pow(16, -1, Q)
            if lowpack: x = read(a, "x"); return cut("low", P, a, 1536, [(x.s, (x.v - a.top_) * inv % Q), keyq(a, 5, x.s), (m.s, m.v)], True)
            yK, yF = read(a.P, "y"), read(a, "y"); pad = lambda y, at: np.concatenate([np.zeros((at, 256), np.int64), y, np.zeros((5 - at - len(y), 256), np.int64)]); mv = lambda y: -intt(mat(pub.A, ntt(y))).ravel() % Q
            return cut("low", P, a, 1536, [(yK.s, (mv(pad(yK.v, 0)) + ((Q - 1) // 2 - a.top_) * inv) % Q), (yF.s, mv(pad(yF.v, 3))), keyq(a, 5, np.zeros(1536, int)), (m.s, m.v)], False)
        def release(a):
            yK, yF = (read(t, "y2" if lowpack else "y") for t in (a.P, a)); at = np.concatenate([np.broadcast_to(yK.s, 768), np.broadcast_to(yF.s, 512)])
            return cut("z", P, a, 1280, [(at, np.concatenate([yK.v.ravel(), yF.v.ravel()])), keyq(a, 0, at if lowpack else 0 * at)], lowpack)
        try:
            approved = q.approval is not None      # start() has compared it with the kept one
            if prof.approve and not approved:
                approved = yield from s.macs("approve", q.S); h.need(own_test_of_approval=approved); h.kept = (s.g0, q.kid, q.mu, q.digest, sorted(q.O), sorted(q.S))
            for i, a in enumerate(atts): a.i, a.rows, a.P, a.e, a.Y, a.v, a.m = i, [], h.mem[a.K], {}, {}, {}, {}
            tops = yield from go([m for a in atts for m in top(a)]); n = len(tops) // len(atts)
            for a in atts: a.top_ = word(np.concatenate([t.e for t in tops[n * a.i:n * a.i + n]]).reshape(4, -1)); a.ct = challenge(q.mu, a.top_); a.c = sample_in_ball(a.ct); s.log["c", a.i] = a.c
            live, beside = atts, prof.flat and not prof.multi and len(atts) == 1
            if not prof.flat:
                for xs in ("w", "KF"):
                    if xs == "KF": spent(live)
                    for t in (fetch, shift, mark): yield from each(live, (t, xs))
                    live = keep(live, xs)
            else:
                yield from each(live, (shift, "w")); yield from each(live, (mark, "w")); live = keep(live, "w"); spent(live)
                yield from each(live, (shift, "KF"), (fetch, "w"))
                for a in live: late(a, "w")
                if beside: v = yield from check(live[0], 1, False, gates[0]); yield from each(live, (mark, "KF")); live = keep(live, "KF"); passed(v, 1)
                else:
                    yield from each(live, (mark, "KF"), (fetch, "KF"))
                    for a in live: late(a, "K"); late(a, "F")
                    live = keep(live, "KF")
            for a, gate in zip(live, gates):
                if not beside: yield from check(a, 1, gate=gate)
                gate.state = "spent"
                V = yield from go(low(a, gate) + [lambda x=x: fetch(a, x) for x in ("KF" if beside else "")])
                if beside: V = V[:-2]; late(a, "K"); late(a, "F")
                V = np.concatenate([t.e for t in V]); e0 = centre(times(a.c, pub.t0, Q).ravel()); must(197 <= V.min() and V.max() <= G - 197 + R, "range")
                lo, hi = hints(np.maximum(V - R, 197), e0, a.top_), hints(np.minimum(V, G - 197), e0, a.top_)
                if (lo & hi).sum() > omega: a.state = "closed"; h.shut(a.name); continue
                yield from check(a, 2)
                if (lo | hi).sum() > omega:
                    d = np.nonzero(lo ^ hi)[0]; m = read(gate, "m")
                    m = np.concatenate([t.e for t in (yield from go(cut("band", P, a, len(d), [(np.broadcast_to(m.s, 1536)[d], m.v[d])], "band" in packs)))]); must(m.max() <= R, "range")
                    if (lo & hi).sum() + hints(V[d] - m, e0[d], a.top_[d]).sum() > omega: a.state = "closed"; h.shut(a.name); continue
                    yield from check(a, 3)
                h.kept = None; [make() for make in release(a)]
                return dict(s.message()[2], release=a.i)      # the last message closes the run
            raise Refused("count")
        finally:
            for a in atts: a.state = "closed"; h.shut(a.name)
            for g in gates:
                if g.state == s.g0: g.state = "free"
                elif g.state == "spent" and not h.corrupt: h.mem.pop(g.name, None)
