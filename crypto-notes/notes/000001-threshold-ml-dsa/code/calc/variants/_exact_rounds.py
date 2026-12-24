"""Runs with locks (proofs/exact-fewer-rounds.md), on the engine and the group of the exact signer on seeds."""
from _exact_group import *

GAM = K.zero(64); GAM[:, 0] = [1 << i for i in range(64)]      # elements of K that are independent over GF(2)
stream = lambda ring, n, g, name, j, keys: values(ring, n, None, "shut", g, name, j, *keys)


class Keeper(Runner):
    def secret(s, W, name):
        """The points of a key of each keeper. A keeper notes the value of its own."""
        if s.j in s.keep: s.own[name] = s.know(W, "key", (name, s.j), 1, s.j)
        return {g: s.draw(W, "key", (name, g), 1, g) for g in s.keep}

    def shut(s, needs):
        p = s.places[-1]; p.needs, p.g = [n for n in needs if n[0] not in s.drop], s.g
        if s.j in s.keep and p.msg is not None and p.needs:
            p.msg = plus(p.ring, p.msg, stream(p.ring, p.n, s.g, p.name, s.j, [s.own[n] for n in p.needs]))

    def toward(s, W, name, form, needs):
        for g in s.keep:
            s.place("key", W, (name, g), 1, s.prep, lambda g=g: W.sc(weight(W.fam, 0, s.j, s.prep), form(g)), None, to=-1); s.shut(needs)

    def lock(s, W, name, wires, needs=()):
        """Shows the key of each keeper if all wires are zero."""
        k = s.secret(W, name)
        def form(g):
            out = k[g]
            for i, d in enumerate(wires): out = W.add(out, W.mul(s.draw(W, "blind", (name, 0 if "a blind for each keeper" in s.drop else g, i), 1), d))
            return out
        s.toward(W, name, form, needs)

    def turn(s, name, m, needs):
        """Shows the key of each keeper if m is not zero."""
        k = s.secret(K, name); s.toward(K, name, lambda g: K.mul(k[g], m), needs)

    def hidden(s, ring, name, x, senders, needs):
        s.place("open", ring, name, len(x), senders, lambda: ring.pr(ring.sc(weight(ring.fam, 0, s.j, senders), x)), None, to=-1); s.shut(needs)

    def tell(s, ring, name, n):
        box = Box(); s.place("tell", ring, name, n, (), None, lambda e: setattr(box, "e", e)); return box

    def join(s, W, rows):
        """Left and right factors and the linear part of the rows, under weights from the newest digest."""
        w, X, Y, Zs, at = s.weights(W, sum(len(r[3]) for r in rows)), [], [], W.zero(1), 0
        for ring, name, prods, lin, _ in rows:
            o, at = w[at:at + len(lin)], at + len(lin)
            X += [W.sc(x, o) for x, _ in prods]; Y += [W.up(y) for _, y in prods]; Zs = W.sub(Zs, W.total(W.sc(lin, o)))
            s.log.setdefault(("left", W.name), []).extend([(name, o)] * len(prods))
        return (np.concatenate(X), np.concatenate(Y), Zs) if X else (None, None, Zs)

    def wires(s, W, rows, label):
        """The wires of a lock. Among 2f + 1, rows with products take one level beside a block of masks, and an opening of the left vector."""
        X, Y, Zs = s.join(W, rows)
        if X is None: return [Zs]
        if s.req["fix"]["no fold"]: return [W.sub(W.dot(X, Y), Zs)]
        b = 12 if W is K else 25; m = -(-len(X) // b); s.rid = label
        last = W.zero(m) if "block of masks" in s.drop else s.draw(W, "last", W.name, m)
        X, Y = (np.concatenate([v, W.zero(b * m - len(v)), e]).reshape((b + 1, m) + W.tail) for v, e in ((X, last), (Y, W.zero(m))))
        def node(v, t):
            out = v[t] if t <= b else W.zero(m)
            for i in range(b + 1 if t > b else 0): out = W.add(out, W.sc(weight(W.fam, t, i, tuple(range(b + 1))), v[i]))
            return out
        Gk = s.show("kept", W, ("level", W.name, label), 2 * b - 1, lambda: np.concatenate([W.dot(node(X, t), node(Y, t)) for t in range(1, 2 * b + 1) if t != b]), len(s.prep))
        yield
        z = s.coin(W, 1, W.name, "level"); s.log["coin", W.name] = (b, m, z)
        mix = lambda v, n: W.total(np.stack([W.mul(c, x) for c, x in zip(basis(W, n, z.tobytes()), v)]))[0]
        Zs = mix(np.concatenate([W.sub(Zs, W.total(Gk.v[:b - 1])), Gk.v[:b - 1], W.zero(1), Gk.v[b - 1:]])[:, None], 2 * b + 1)
        X, Y = mix(X, b + 1), mix(Y, b + 1); s.rid = label
        x = s.show("open", W, ("open", W.name, label), m, lambda: X, len(s.prep))
        yield
        return [W.total(W.mul(s.coin(W, m, W.name, "vector"), W.sub(X, x.e))), W.sub(W.dot(x.e, Y), Zs)]

    def go(s, pub, omega):
        req, mem, O, f = s.req, s.mem, s.prep, s.f
        fix, gate, key, first = req["fix"], mem.get(req["gate"]), mem["key"], req["blocks"][0]
        s.keep, s.own, s.fixed, keeper, R, taken, proof = req["S"][:f + 1], {}, {}, s.j in req["S"][:f + 1], (f + 1) * (2**BITS - 1), [], mem.setdefault("proof", [])
        flat, eager, chain, ride, linear = fix["no fold"], fix["eager"], fix["chain"], fix["ride"], fix["turned"]
        def take(block, state):
            if any(mem.get(a) is None or mem[a].state != "ready" for a in block): raise Stop("request")
            for a in block: mem[a].state, mem[a].waits = state, s.g0
            taken.extend(block)
        members(s); named = [a for block in req["blocks"] for a in block]
        if len(set(named)) < len(named) and "named once" not in s.drop: raise Stop("request")
        if gate is None or gate.state != "free" or s.j in req["S"] and req["M"] not in mem["approved"]: raise Stop("request")
        s.g = s.other = s.g0 = H("run", sorted(req.items(), key=str)); take(first, "running"); gate.state = "locked"; s.closed = False; mu = message_rep(pub.pk, req["M"]); links = []
        def tops(block, needs):
            for a in block: s.hidden(B, ("top", a), mem[a].w1, (fix["panel"] if "all send" in s.drop else O) if needs else req["S"], needs)      # all of O send a Top that rides
            return [s.tell(B, ("told top", a), 6144) for a in block]
        def rounds(gens):
            run = par(*gens)
            while True:
                try: next(run)
                except StopIteration as end: return end.value
                yield from s.round()
        try:
            told = tops(first, []); yield from s.round()
            for n, block in enumerate(req["blocks"]):
                at = {}
                for a, t in zip(block, told):
                    A = mem[a]
                    if "one Shift" not in s.drop and (n and ride and (A.state not in ("waits", "rides") or A.waits != s.g0) or mem[A.K].state != "bound"): raise Stop("the attempt no longer waits")
                    A.state = "running"; w1 = word(t.e.reshape(4, -1)); ct = challenge(mu, w1); c = sample_in_ball(ct); e1, e2 = times(c, key.p1, p), times(c, key.p2, p)
                    Ks = mem[A.K].slots; Ks = Box(**(vars(Ks) | ({} if "a mask for each use" in s.drop else vars(A.Kmask))))
                    at[a] = Box(w1=w1, ct=ct, c=c, rows=[(B, ("top",), [], A.w1 ^ t.e, None)], parts={"w": (A.w, e2.reshape(24, 64)), "K": (Ks, e1[:3].reshape(24, 32)), "F": (A.F, e1[3:].reshape(16, 32))}, Y={}, v={})
                def each(step):      # a row joins the rows of its own attempt, also when it waits for the reply
                    for a in block:
                        s.rid, s.rows, new = a, at[a].rows, len(s.places)
                        for x in "wKF": step(a, x, *at[a].parts[x])
                        for t in s.places[new:] if "own rows" not in s.drop else ():
                            t.done = lambda e, rows=at[a].rows, done=t.done: (setattr(s, "rows", rows), done(e))
                pairs = lambda S, Y: [(S.a[:, h], Y.reshape(len(S.a), -1)[:, h]) for h in range(S.a.shape[1])]
                def fetch(a, x, S, e):
                    J, h = len(S.b), len(e)
                    at[a].Y[x] = s.send("kept", N_, ("fetch", x, a), [(np.repeat(S.b[:, i], h), np.tile(e[:, i], J)) for i in range(e.shape[1])], N_.zero(J * h), form=lambda: (S.b @ e.T % p).ravel())
                def shift(a, x, S, e):
                    prods = [] if linear else pairs(S, S.b @ e.T % p if flat else at[a].Y[x].v)
                    at[a].v[x] = s.send("open", N_, ("shift", x, a), prods, (S.zeta + S.S @ at[a].c) % p if linear else S.zeta, row=linear or not flat)
                def late(a, x, S, e):
                    if ("row", "shift") not in s.drop: s.row("open", N_, ("shift", x), pairs(S, at[a].Y[x].v), N_.sub(S.zeta, at[a].v[x].v))
                if not linear: each(fetch)
                if not linear and not flat: yield from s.round()
                each(shift)
                if "gate spent" not in s.drop: gate.state = "spent"
                for a in block: mem[mem[a].K].state, mem[mem[a].K].waits = "waits" if keeper and "proof" not in s.drop else "shifted", s.g0
                yield from s.round()
                if flat and not linear: each(late)
                def marks(a, x):
                    S = at[a].parts[x][0]; T = (np.arange(34 * 32).reshape(1, 34, 32) + at[a].v[x].e[:, None, None] + 196) % p < 393
                    if hasattr(S, "N"): return [], S.lam ^ np.bitwise_xor.reduce((S.N * T).reshape(len(T), -1), 1)
                    full, some = T.all(2), T.any(2) & ~T.all(2); r = np.arange(len(T))
                    i = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, i, 1)
                    return [(S.A[r, i[:, t]] * use[:, t], np.bitwise_xor.reduce(S.B * T[r, i[:, t]], 1)) for t in range(3)], S.lam ^ np.bitwise_xor.reduce(S.A * full, 1)
                def point(form):
                    out = form[1]
                    for x, y in form[0]: out = out ^ B.mul(x, y)
                    return out
                def low(a, wires, needs):
                    A = mem[a]; s.rid = a; y = np.concatenate([mem[A.K].y, A.y]); x = ((Q - 1) // 2 - 16 * intt(mat(pub.A, ntt(y)))).ravel() % Q
                    at[a].y, at[a].V, at[a].keys = y, ((x - at[a].w1) * pow(16, -1, Q) + times(at[a].c, key.q2, Q).ravel() + gate.m) % Q, [("lock 1", a, W.name) for W in (K, W_)]
                    for W, d, name in zip((K, W_), wires, at[a].keys): s.lock(W, name, d, needs)
                    s.hidden(P, ("low", a), at[a].V, s.keep, needs + at[a].keys)
                split = lambda rows: [[r for r in rows if r[0].fam == W.fam] for W in (K, W_)]
                after = req["blocks"][n + 1] if n + 1 < len(req["blocks"]) else []
                for i, a in enumerate(block):
                    s.rid = a; form = {x: marks(a, x) for x in "wKF"}; mw, my = point(form["w"]), np.concatenate([point(form[x]) for x in "KF"])
                    if ("row", "mark") not in s.drop: at[a].rows += [(B, ("mark", x), *form[x], None) for x in "wKF"]
                    at[a].needs = needs = list(links); pack = lambda m: K.total(K.sc(m, GAM[:len(m)]))
                    s.hidden(B, ("mark w", a), mw, O, needs); s.turn(("refused w", a), pack(mw), needs); s.lock(K, ("wrap", a), [] if "wire of wrap" in s.drop else [pack(mw)], needs)
                    s.hidden(B, ("mark y", a), my, O, needs + [("wrap", a)])
                    if chain or i < eager:
                        s.turn(("chain", a), pack(my), needs + [("wrap", a)])
                        for g in s.keep:
                            s.place("note", K, ("carry", a, g), 1, (g,), lambda: s.own["chain", a] ^ stream(K, 1, s.g, ("carry", a), s.j, [s.own["refused w", a]]), None, to=-1, pad=False); s.shut(needs)
                        links.append(("chain", a))
                    if i < eager: low(a, (yield from rounds([s.wires(W, r, a) for W, r in zip((K, W_), split(at[a].rows))])), needs)
                    if keeper: proof.append((s.g0, s.own["refused w", a], [mem[a].K], []))
                if ride and after: take(after, "waits" if keeper and "proof" not in s.drop else "rides"); told = tops(after, links)
                call, V = s.tell(P, ("call", n), 1), eager and s.tell(P, ("told low", n, 0), 1536)
                yield from s.round()
                i = int(call.e[0])
                if i >= len(block):
                    if not after: raise Stop("no attempt left")
                    if not ride: take(after, "running"); told = tops(after, []); yield from s.round()
                    continue
                a = block[i]; t = at[a]; mem[mem[a].K].state = "spent"
                if i >= eager:
                    low(a, (yield from rounds([s.wires(W, r, a) for W, r in zip((K, W_), split(t.rows))])), t.needs)
                    V = s.tell(P, ("told low", n, 1), 1536); yield from s.round()
                if keeper: proof.append((s.g0, s.own[t.keys[0]], [mem[x].K for j, x in enumerate(block) if j > i and ("chain", a) in at[x].needs], after * ride))
                e0, Vs = centre(times(t.c, pub.t0, Q).ravel()), V.e
                if Vs.min() < 197 or Vs.max() > G - 197 + R: raise Stop("range")
                lo, hi = hints(np.maximum(Vs - R, 197), e0, t.w1), hints(np.minimum(Vs, G - 197), e0, t.w1)
                if (lo & hi).sum() > omega: raise Stop("count")
                under = lambda: [] if "lists of locks" in s.drop else t.keys[:-1]      # lock 2 lists lock 1 and the links, lock 3 lists these and lock 2
                s.rid = a; t.keys = t.keys + t.needs + [("lock 2", a)]; s.lock(F, t.keys[-1], [s.join(F, [(P, ("low",), [], (t.V - Vs) % Q, None)])[2]], under())
                doubt = np.nonzero(lo ^ hi)[0] if (lo | hi).sum() > omega else []
                if len(doubt):
                    s.hidden(P, ("band", a), gate.m[doubt], s.keep, t.keys); m = s.tell(P, ("told band",), len(doubt)); yield from s.round()
                    if m.e.min() < 0 or m.e.max() > R or (lo & hi).sum() + hints(Vs[doubt] - m.e, e0[doubt], t.w1[doubt]).sum() > omega: raise Stop("count")
                    t.keys = t.keys + [("lock 3", a)]; s.lock(F, t.keys[-1], [s.join(F, [(P, ("band",), [], (gate.m[doubt] - m.e) % Q, None)])[2]], under())
                gate.state = "spent"      # by now also if the rule at Shift is dropped
                s.hidden(P, ("z", a), (t.y + times(t.c, key.q1, Q)).ravel() % Q, s.keep, t.keys)
                yield from s.round()
                return Box(a=a, ct=t.ct, c=t.c, w1=t.w1.reshape(6, 256))
        finally:      # to close: what waits for a proof stays shut
            gate.state, s.closed = "free" if gate.state == "locked" else gate.state, True
            for a in taken:
                mem[a].state = {"running": "closed", "rides": "ready"}.get(mem[a].state, mem[a].state)
                if mem[a].state == "closed" and mem[mem[a].K].state in ("bound", "shifted"): mem[mem[a].K].state = "free"


class Locked(Group):
    """Batches also give each attempt a mask set for its kept part, tables as one vector and turned keys, on values, and deal them."""
    def turned(g, S, s):
        ext = np.concatenate([-s, s], -1); n = S.b.shape[1]; out = np.zeros((len(S.a), 256), np.int64)
        for j in range(len(S.a)):
            for h in np.nonzero(S.a[j])[0]:
                for i in np.nonzero(S.b[j])[0]: at = h * n + i; out[j] = ext[at // 256, 256 + at % 256 - np.arange(256)] % p
        return out

    def batch(g, count, gates, carry=(), hot="", turn=False, **more):
        made = super().batch(count, gates, carry, **more)
        if made is None: return None
        for a in made[0]:
            t = g.true[a]; Kt = g.true[t.K]; U = Kt.y.ravel() + G1 - 1
            t.Kmask = m = g.slots("K", ((U >> 9 == 0) | (U >> 9 == 2047))[None].astype(np.int64), ((U & 511) + (U >> 19 << 9))[None])[0]
            assert (m.place == Kt.slots.place).all() and (m.lam == Kt.slots.lam).all()
            d = g.share(m)
            for j in g.all: g.keys.mem[j][a].Kmask = Box(zeta=d[j].zeta, A=d[j].A, B=d[j].B)
            for x, S, tab, s, where in (("w", t.w, t.w, g.s2, lambda j: g.keys.mem[j][a].w), ("K", Kt.slots, m, g.s1[:3], lambda j: g.keys.mem[j][a].Kmask), ("F", t.F, t.F, g.s1[3:], lambda j: g.keys.mem[j][a].F)):
                for name, ring, v in [("N", B, tab.A[:, :, None] * tab.B[:, None, :])] * (x in hot) + [("S", N_, g.turned(S, s))] * turn:
                    d = g.deal(ring, v.astype(ring.dtype) if ring is B else v)
                    for j in g.all: setattr(where(j), name, d[j])
        return made

    def prove(g, j, party, held, drop=()):
        """A keeper is shown keys. It takes them only after it has closed the run, for items that wait for this run. It erases the keys of a closed run when no item waits for it."""
        mem, loose = g.keys.mem[j], "proof names its run" in drop
        if not party.closed and "one Shift" not in drop: return
        mine = [v.tobytes() for (n, k), v in held.items() if k == j]
        for g0, value, parts, atts in mem["proof"]:
            if value.tobytes() in mine and (loose or g0 == party.g0):
                for x, to in [(x, "free") for x in parts] + [(x, "ready") for x in atts]:
                    if mem[x].state == "waits" and (loose or mem[x].waits == g0): mem[x].state = to
        waits = any(getattr(x, "waits", None) == party.g0 and x.state == "waits" for x in mem.values())
        if party.closed and not waits: mem["proof"] = [x for x in mem["proof"] if x[0] != party.g0]

    def sign(g, *a, **k):
        run = g.steps(*a, **k)
        while True:
            try: next(run)
            except StopIteration as end: return end.value

    def steps(g, blocks, gate, msg, S=None, omega=55, drop=(), move=None, rounds=99, mem=None, show=True, bad=(), old=(), reads=False, **fix):
        """The coordinator. It opens what the keys that it holds open, and 'move' may change what it tells. 'bad' names corrupt parties, whose keys it holds.
        With 'reads' it takes the product that a corrupt keeper reads in its own lock from the locks of the other keepers."""
        O = g.all; S = S or O
        for j in S: g.keys.mem[j]["approved"].add(msg)
        req = dict(kid=g.keys.kid, prep=O, outs=(), S=S, M=msg, blocks=blocks, gate=gate, fix=dict({"no fold": False, "eager": 0, "chain": False, "ride": False, "turned": False}, **fix))
        party = {j: Keeper(g.keys, j, req, drop) for j in O}
        live, out, reply, log, held, keep = {j: x.go(g.pub, omega) for j, x in party.items()}, {}, dict.fromkeys(party), {}, {}, S[:g.f + 1]
        while live and rounds:
            sent, rounds = {}, rounds - 1
            for j in list(live):
                try: sent[j] = live[j].send(reply[j])
                except (Stop, StopIteration) as end: out[j] = end.value if isinstance(end, StopIteration) else str(end); del live[j]
            if not sent: break
            told = {}
            for i, x in enumerate(next(iter(sent.values()))):
                needs, total = getattr(x, "needs", []), np.zeros((x.n,) + x.ring.vtail, x.ring.dtype)
                have = lambda j, n: party[j].own.get(n) if j in bad else held.get((n, j))
                whole = all(have(j, n) is not None for j in keep for n in needs if j in x.senders)
                for j, t in sent.items():
                    if t[i].msg is None: continue
                    total = plus(x.ring, total, t[i].msg)
                    if whole and needs and j in keep: total = plus(x.ring, total, stream(x.ring, x.n, t[i].g, x.name, j, [have(j, n) for n in needs]), None, -1)
                log.setdefault("sums", []).append(Box(x=x, whole=whole, total=total))
                if x.kind == "tell" or not whole: continue
                log[x.name] = total
                if x.to is None: told[x.name] = total.copy()
                if x.kind == "key":
                    (name, j), m = x.name, None
                    if name[0] in ("refused w", "chain"):
                        bitsm = log["mark w" if name[0] == "refused w" else "mark y", name[1]]; m = K.total(GAM[:len(bitsm)] * bitsm[:, None].astype(U))
                        if m.any(): held[name, j] = K.mul(total, K.inv(m))
                    elif not move and (name[0] == "wrap" and log["mark w", name[1]].any() or name[0] == "lock 1" and (("mark y", name[1]) not in log or log["mark y", name[1]].any())): pass
                    else: held[name, j] = total
                    for b in bad if reads else ():      # this gives the true key if one blind serves all keepers
                        if name[0][:4] in ("lock", "wrap") and (name, b) in log and j != b: held[name, j] = x.ring.sub(total, x.ring.sub(log[name, b], party[b].own[name]))
                if x.name[0] == "carry" and (("refused w", x.name[1]), x.name[2]) in held:
                    held.setdefault((("chain", x.name[1]), x.name[2]), total ^ stream(K, 1, sent[x.name[2]][i].g, ("carry", x.name[1]), x.name[2], [held[("refused w", x.name[1]), x.name[2]]]))
            for x in next(iter(sent.values())):
                if x.kind != "tell": continue
                zero = np.zeros(x.n, x.ring.dtype)
                if x.name[0] == "told top": told[x.name] = log.get(("top", x.name[1]), zero).copy()
                if x.name[0] == "call":
                    block = blocks[x.name[1]]; good = [i for i, a in enumerate(block) if ("mark y", a) in log and not log["mark w", a].any() and not log["mark y", a].any()]
                    log["called"] = block[good[0]] if good else None; told[x.name] = np.array([good[0] if good else len(block)])
                if x.name[0] == "told low": told[x.name] = log.get(("low", log.get("called")), zero)[:x.n].copy() if x.n else zero
                if x.name[0] == "told band": told[x.name] = log.get(("band", log.get("called")), zero).copy()
            if move: move(told, log)
            yield Box(told=told, log=log, party=party, held=held)
            reply = {j: told for j in sent}
        for x in live.values(): x.close()
        for j in keep if show else ():
            if hasattr(party[j], "closed"): g.prove(j, party[j], {**dict(old), **held}, drop)
        log["held"] = held
        log["party"], o = party, next((o for o in out.values() if not isinstance(o, str)), None)
        z = log.get(("z", o.a)) if o else None
        return out, log, max(x.r for x in party.values()), None if z is None else Box(z=centre(z.reshape(5, 256)), ct=o.ct, c=o.c, w1=o.w1, a=o.a)

    def state(g, name): return {g.keys.mem[j][name].state for j in g.all}
