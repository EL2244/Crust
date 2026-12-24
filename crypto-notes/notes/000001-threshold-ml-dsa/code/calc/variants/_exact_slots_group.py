"""Yedoma on slots (proofs/exact-on-slots.md, section 3): the run, and a group whose batches run on values and deal their outputs as forms from pieces."""
from collections import Counter

from _exact_group import *
from _exact_slots import *

OFF = dict(w=0, K=26, F=43)      # test slots are numbered through all parts


class Runner(Slot):
    def read(s, item, field):
        """The points of a carried wire and its slot. The request may name another slot."""
        x, named = getattr(item, field), s.req["slots"].get((item.name, field))
        return x if named is None else Box(v=x.v, s=np.broadcast_to(named, np.shape(x.s)))

    def go(s, prog):
        req, mem, O, prof = s.req, s.mem, s.prep, s.keys.prof
        atts, gates = [mem.get(a) for a in req["attempts"]], [mem.get(g) for g in req["gates"]]
        members(s); fixed = len(O) == s.keys.N
        if None in atts + gates or any(a.state != "ready" for a in atts) or any(g.state != "free" for g in gates) or len(set(req["attempts"])) < len(atts) or len(set(req["gates"])) < len(gates):
            raise Stop("request")
        if len(O) != prof.T or s.j in req["S"] and req["M"] not in mem["approved"]: raise Stop("request")
        if len(atts) > 1 and not prof.multi and "one attempt" not in s.drop: raise Stop("request")
        if not fixed and (2 * len(O) - s.keys.N <= s.f or prof.approve or prof.packed and "packing among all" not in s.drop): raise Stop("online set")
        if req["slots"] and "slot of a wire" not in s.drop: raise Stop("slot")
        if ("panel" in req) != ("panels of the profile" in s.drop): raise Stop("panel")
        terms = (req["kid"], req["M"], O, req["S"])
        if req.get("kept") and mem.get("kept") != (req["kept"], terms): raise Stop("approval")
        for a in atts: a.state = "running"
        for g in gates: g.state = "locked"
        s.rid = "run"
        s.g = g0 = H("run", sorted(req.items(), key=str))
        try:
            if prof.approve and not req.get("kept") and "approval" not in s.drop:
                tag = lambda a, v: values(K, 1, None, s.keys.pairs[min(a, v), max(a, v)], "approve", g0, a, v)[0, :4]
                got = yield {v: tag(s.j, v) for v in O if v != s.j and s.j in req["S"]}
                if "form" not in s.drop and not (isinstance(got, np.ndarray) and (got.shape, got.dtype) == ((4,), U)): raise Stop("form")
                if (got != np.bitwise_xor.reduce([tag(a, s.j) for a in req["S"] if a != s.j])).any(): raise Stop("approval")
                mem["kept"] = (g0, terms)
            return (yield from prog(s, atts, gates, mem["key"], prof, fixed))
        finally:
            for a in atts: close(mem, a)
            for g in gates: g.state = "free" if g.state == "locked" else g.state


def close(mem, a):
    a.state = "closed"
    if (mem[a.K].state, mem[a.K].att) == ("bound", a.name): mem[a.K].state = "free"


def signer(pub, omega=55):
    def prog(s, atts, gates, key, prof, fixed):
        O, f, R, kappa = s.prep, s.f, (s.f + 1) * (2**BITS - 1), s.keys.kappa
        wide = None if prof.packed else O; tight = None if "Shift from all" in s.drop else O
        def lab(a, *role): return ((a.name[0], s.req["attempts"].index(a.name)) if "attempt in labels" in s.drop else a.name,) + role
        def go(makes):      # one round; each attempt keeps its own rows
            out = [make() for make in makes]
            for t, done in [(t, t.done) for t in s.places]: t.done = lambda e, t=t, done=done: (setattr(s, "rows", atts[t.name[-1]].rows), done(e))
            yield from s.round()
            return out
        def check(a, n, mine, now=True):
            s.lab = lab(a, "check", n)
            tested = yield from s.tested(mine, prof.flat)
            v = s.verdict(tested, prof.short)
            if now:
                yield from s.round()
                if not v.ok: raise Stop(f"check {n}")
            return v
        for i, a in enumerate(atts): a.i, a.rows, a.P = i, [], s.mem[a.K]
        def top(a):
            w = s.read(a, "w1")
            return s.put("open", B, ("top", a.i), 6144, linear(w.s, w.v), None if prof.packed and prof.approve else s.req["S"] if fixed else O)
        for a, t in zip(atts, (yield from go([lambda a=a: top(a) for a in atts]))):
            a.top = word(t.e.reshape(4, -1)); a.ct = challenge(message_rep(pub.pk, s.req["M"]), a.top); a.c = sample_in_ball(a.ct)
            e1, e2 = times(a.c, key.p1, p), times(a.c, key.p2, p)
            a.parts = {"w": (a, "w", e2.reshape(kappa, 24, 64)), "K": (a.P, "K", e1[:, :3].reshape(kappa, 24, 32)), "F": (a, "F", e1[:, 3:].reshape(kappa, 16, 32))}
            a.Y, a.v, a.m = {}, {}, {}
        first = lambda x, js: OFF[x] + (js // kappa if "weights by slot" in s.drop else js)

        def fetch(a, x):
            item, _, e = a.parts[x]; b = s.read(item, x + "b"); J, h = len(b.v), e.shape[1]; hs = np.arange(h)
            parts = [piece(t, (js[:, None] * h + hs).ravel(), val=(b.v[js] @ e[t].T % p).ravel(), join=(b.v[js], e[t], first(x, js), hs + 1)) for t, js in lanes(b.s, J)]
            a.Y[x] = s.put("kept", N_, ("fetch", x, a.i), J * h, parts, wide, pair=(np.repeat(first(x, np.arange(J)), h), np.tile(hs + 1, J)), label=lab(a, "fetch", x))
        def shifted(a, x, Y):
            item = a.parts[x][0]; u, z = s.read(item, x + "a"), s.read(item, x + "zeta"); J = len(u.v)
            return [piece(t, js, [(u.v[js, h], Y(t, js)[:, h]) for h in range(u.v.shape[1])]) for t, js in lanes(u.s, J)] + linear(z.s, z.v), (first(x, np.arange(J)), np.zeros(J, int))
        def shift(a, x):
            item, _, e = a.parts[x]; b = s.read(item, x + "b"); J = len(b.v)
            parts, pair = shifted(a, x, (lambda t, js: b.v[js] @ e[t].T % p) if prof.flat else lambda t, js: a.Y[x].v.reshape(J, -1)[js])
            a.v[x] = s.put("open", N_, ("shift", x, a.i), J, parts, tight, not prof.flat, pair)
        def late(a, x):
            J = len(a.v[x].e); parts, pair = shifted(a, x, lambda t, js: a.Y[x].v.reshape(J, -1)[js])
            if ("row", "shift") not in s.drop: a.rows.append(Box(ring=N_, name=("shift", x, a.i), n=J, pieces=parts + linear(0, -a.v[x].e % p), pair=pair))
        def mark(a, x):
            item = a.parts[x][0]; A_, B_, lam = (s.read(item, x + t) for t in ("A", "B", "lam")); J = len(lam.v)
            T = (np.arange(34 * 32).reshape(1, 34, 32) + a.v[x].e[:, None, None] + 196) % p < 393
            full, some = T.all(2), T.any(2) & ~T.all(2)
            at = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, at, 1); r = np.arange(J)
            prods = [(A_.v[r, at[:, i]] * use[:, i], np.bitwise_xor.reduce(B_.v * T[r, at[:, i]], 1)) for i in range(3)]
            lin = lam.v ^ np.bitwise_xor.reduce(A_.v * full, 1)
            a.m[x] = s.put("open", B, ("mark", x, a.i), J, [piece(t, js, [(u[js], v[js]) for u, v in prods], lin[js]) for t, js in lanes(lam.s, J)], tight)
        def each(live, *steps): return go([lambda a=a, t=t, x=x: t(a, x) for a in live for t, xs in steps for x in xs])
        def keep(live, xs):
            for a in live:
                if any(a.m[x].e.any() for x in xs): close(s.mem, a)
            live = [a for a in live if a.state == "running"]
            if not live: raise Stop("mark " + xs)
            return live
        def spent(live):
            for a in live: spend(s, a.P, a.name)
        def cut(name, a, n, parts):
            """An open place of degree one, packed or cut among panels of f + 1."""
            if prof.lowpack and name != "band": return [lambda: s.put("open", P, (name, 0, a.i), n, [x for t, v in parts for x in linear(t, v)])]
            ends, k = [n * i // len(O) for i in range(len(O) + 1)], range(len(O))
            ring = 2 * (O if "O as a set" in s.drop else tuple(sorted(O)))      # panels do not read the order of O in the request
            panel = lambda i: s.req.get("panel") or tuple(sorted(ring[i:i + f + 1]))
            one = lambda i: s.put("open", P, (name, i, a.i), ends[i + 1] - ends[i], [x for t, v in parts for x in linear(np.broadcast_to(t, n)[ends[i]:ends[i + 1]], v[ends[i]:ends[i + 1]])], panel(i))
            return [lambda i=i: one(i) for i in k if ends[i + 1] > ends[i]]
        spread = lambda x, n: (np.arange(n) % kappa, x.reshape(kappa, n)[np.arange(n) % kappa, np.arange(n)])
        def low(a, gate):
            m, inv = s.read(gate, "m"), pow(16, -1, Q)
            if prof.lowpack: x = s.read(a, "x"); return cut("low", a, 1536, [(x.s, (x.v - a.top) * inv % Q), spread(times(a.c, key.q2, Q), 1536), (m.s, m.v)])
            yK, yF = s.read(a.P, "y"), s.read(a, "y"); pad = lambda y, at: np.concatenate([np.zeros((at, 256), np.int64), y, np.zeros((5 - at - len(y), 256), np.int64)])
            mv = lambda y: -intt(mat(pub.A, ntt(y))).ravel() % Q
            return cut("low", a, 1536, [(yK.s, (mv(pad(yK.v, 0)) + ((Q - 1) // 2 - a.top) * inv) % Q), (yF.s, mv(pad(yF.v, 3))), (0, times(a.c, key.q2[0], Q).ravel()), (m.s, m.v)])
        def release(a):
            yK, yF = (s.read(t, "y2" if prof.lowpack else "y") for t in (a.P, a))
            at = np.concatenate([np.broadcast_to(yK.s, 768), np.broadcast_to(yF.s, 512)])
            return cut("z", a, 1280, [(at, np.concatenate([yK.v.ravel(), yF.v.ravel()])), spread(times(a.c, key.q1, Q), 1280) if prof.lowpack else (0, times(a.c, key.q1[0], Q).ravel())])

        live, beside = atts, prof.flat and not prof.multi
        if not prof.flat:
            for xs in ("w", "KF"):
                if xs == "KF": spent(live)
                for t in (fetch, shift, mark): yield from each(live, (t, xs))
                live = keep(live, xs)
        else:
            yield from each(live, (shift, "w")); yield from each(live, (mark, "w")); live = keep(live, "w"); spent(live)
            yield from each(live, (shift, "KF"), (fetch, "w"))
            for a in live: late(a, "w")
            if beside:
                a = live[0]; mine, a.rows = a.rows, []
                if not prof.late: gates[0].state = "spent"
                v = yield from check(a, 1, mine, False)
                yield from each(live, (mark, "KF")); rest = keep(live, "KF")
                if "pick" not in s.drop: live = rest      # the first attempt with no mark
                if not v.ok: raise Stop("check 1")
            else:
                yield from each(live, (mark, "KF"), (fetch, "KF"))
                for a in live: late(a, "K"); late(a, "F")
                live = keep(live, "KF")
        for a, gate in zip(live, gates):
            if not beside:
                mine, a.rows = a.rows, []; s.lab = lab(a, "check", 1)
                tested = yield from s.tested(mine, prof.flat)
                if not prof.late: gate.state = "spent"
                v = s.verdict(tested, prof.short); yield from s.round()
                if not v.ok: raise Stop("check 1")
            gate.state = "spent"
            V = yield from go(low(a, gate) + [lambda x=x: fetch(a, x) for x in ("KF" if beside else "")])
            if beside: V = V[:-2]; late(a, "K"); late(a, "F")
            V = np.concatenate([t.e for t in V]); e0 = centre(times(a.c, pub.t0, Q).ravel())
            if V.min() < 197 or V.max() > G - 197 + R: raise Stop("range")
            lo, hi = hints(np.maximum(V - R, 197), e0, a.top), hints(np.minimum(V, G - 197), e0, a.top)
            if (lo & hi).sum() > omega: close(s.mem, a); continue
            mine, a.rows = a.rows, []; yield from check(a, 2, mine)
            if (lo | hi).sum() > omega:
                d = np.nonzero(lo ^ hi)[0]; m = s.read(gate, "m")
                m = np.concatenate([t.e for t in (yield from go(cut("band", a, len(d), [(np.broadcast_to(m.s, 1536)[d], m.v[d])])))])
                if m.max() > R: raise Stop("range")
                if (lo & hi).sum() + hints(V[d] - m, e0[d], a.top[d]).sum() > omega: close(s.mem, a); a.rows = []; continue
                mine, a.rows = a.rows, []; yield from check(a, 3, mine)
            s.mem.pop("kept", None)
            z = yield from go(release(a))
            return Box(z=centre(np.concatenate([t.e for t in z]).reshape(5, 256)), ct=a.ct, c=a.c, w1=a.top.reshape(6, 256), att=a.name, rounds=s.r)
        raise Stop("count")
    return prog


class Slots(Group):
    def __init__(g, N, f, kappa, seed, **prof):
        g.keys, g.N, g.f, g.rng, g.code, g.batches = SlotKeys(N, f, kappa, seed), N, f, np.random.default_rng(seed), X.leaders(f), 0
        XG.rng, g.all, g.true, g.kappa = g.rng, g.keys.all, {}, kappa
        g.keys.prof = g.prof = Box(**dict(T=N, flat=N > 3 * f, packed=True, approve=True, late=True, multi=False, lowpack=False, short=False, spread=True, wide=False, tight=False) | prof)
        g.keygen()

    def forms(g, ring, x, *slots):
        """One value in several slots, from the same pieces. A slot is a number, or one number for each row of x."""
        sets, m = g.keys.sets, ring.mod
        part = [g.rng.integers(0, m, x.shape) for _ in sets[1:]]; part.insert(0, (x - sum(part)) % m)
        out = {j: [] for j in g.all}
        for t in slots:
            t = np.asarray(t)
            for j in g.all:
                a = np.zeros(x.shape, ring.dtype)
                for V, u in zip(sets, part):
                    if j not in V: a = ring.add(a, ring.mul(g.keys.phi(ring.fam, j, V)[t].reshape(t.shape + (1,) * (x.ndim - t.ndim)), u.astype(ring.dtype)))
                out[j].append(Box(v=a, s=t))
        return out

    def deal(g, ring, x):      # the key: modulo p in all slots, modulo q in the first, or in all if Low and Release are packed
        d = g.forms(ring, x % ring.mod, *range(g.kappa if ring is N_ or g.prof.lowpack else 1))
        return {j: np.array([t.v for t in d[j]]) for j in g.all}

    def share(g, x, S, sb):
        J = len(S.zeta); turn = np.arange(J) % g.kappa; sp = turn if g.prof.spread else np.full(J, sb); bit = turn if g.prof.wide else np.full(J, sb)
        at = dict(a=sp, b=sp, zeta=sp if g.prof.tight else np.full(J, sb), lam=bit, A=bit, B=bit)
        d = {a: g.forms(B if a in ("lam", "A", "B") else N_, getattr(S, a), t) for a, t in at.items()}
        return {j: {x + a: v[j][0] for a, v in d.items()} for j in g.all}

    def batch(g, count, gates, carry=(), slot=None, drop=()):
        """Bits take the slots in turn. A carried part keeps the slot of its residues, and a new one takes the slot that has the fewest."""
        mem, rid, k = g.keys.mem, H("batch", g.batches), g.kappa; g.batches += 1
        if not g.joins(carry, drop): return None
        new, names, turn = count - len(carry), list(carry), lambda n, o=0: (np.arange(n) + o) % k
        load = Counter({t: 0 for t in range(k)}) + Counter(g.true[x].sr for x in carry)
        if new:
            y, near, pay = (x.reshape(new, 768) for x in g.nonce(768 * new))
            for i, S in enumerate(g.slots("K", near, pay)):
                sr = min(range(k), key=lambda t: load[t]); load[sr] += 1; name = (rid, "K", i); names.append(name)
                g.true[name] = Box(y=y[i].reshape(3, 256), slots=S, sr=sr, sb=(i + 1) % k if slot is None else slot[1])
                a, a2, b = g.forms(P, y[i].reshape(3, 256) % Q, sr), g.forms(P, y[i] % Q, turn(768)), g.share("K", S, g.true[name].sb)
                for j in g.all: mem[j][name] = Box(name=name, y=a[j][0], y2=a2[j][0], **b[j])
        yF, near, pay = (x.reshape(count, 512) for x in g.nonce(512 * count)); SF_ = g.slots("F", near, pay)
        y = np.array([np.concatenate([g.true[x].y, yF[i].reshape(2, 256)]) for i, x in enumerate(names)])
        x = ((Q - 1) // 2 - 16 * g.mv(y)).ravel() % Q
        c, T = g.line(x, Q, plus=g.f == 1); w1, near, pay = (number(c, t if isinstance(t, list) else [t], len(x)).reshape(count, 1536) for t in rounding(c, T, g.f == 1))
        out = []
        for i, S in enumerate(g.slots("w", near, pay)):
            name, sb, sr = (rid, "attempt", i), i % k if slot is None else slot[0], g.true[names[i]].sr
            out.append(name); g.true[name] = Box(y=y[i], K=names[i], w=S, F=SF_[i], w1=w1[i], sb=sb, sr=sr)
            d = dict(y=g.forms(P, y[i, 3:] % Q, sr), w1=g.forms(B, bits(w1[i], 4).ravel(), turn(6144) if g.prof.packed else sb))
            if g.prof.lowpack: d |= dict(y2=g.forms(P, y[i, 3:].ravel() % Q, turn(512, 768)), x=g.forms(P, x.reshape(count, -1)[i], turn(1536)))
            b, e = g.share("w", S, sb), g.share("F", SF_[i], sb)
            for j in g.all: mem[j][name] = Box(name=name, K=names[i], state="ready", **{a: v[j][0] for a, v in d.items()}, **b[j], **e[j]); mem[j][names[i]].state, mem[j][names[i]].att = "bound", name
        made = []
        for i in range(gates):
            made.append((rid, "gate", i)); g.true[made[-1]] = m = g.rng.integers(0, 2**BITS, (g.f + 1, 1536)).sum(0); a = g.forms(P, m, turn(1536) if g.prof.lowpack else i % k)
            for j in g.all: mem[j][made[-1]] = Box(name=made[-1], m=a[j][0], state="free")
        return out, made

    def request(g, atts, gates, msg, O=None, S=None, approve=True, **more):
        O = O or g.all; S = S or O
        for j in S if approve else (): g.keys.mem[j]["approved"].add(msg)
        return dict(kid=g.keys.kid, prep=O, outs=(), S=S, M=msg, attempts=tuple(atts), gates=tuple(gates), slots={}) | more

    def start(g, req, who=None, drop=(), omega=55, mem=None):
        out = {}
        for j in who or req["prep"]:
            x = Runner(g.keys, j, req, drop); x.mem = (mem or {}).get(j, x.mem); out[j] = Process(x, x.go(signer(g.pub, omega)))
        return out

    def run(g, atts, gates, msg, drop=(), omega=55, mem=None, move=None, rounds=999, who=None, zero=(), **more):
        return drive(g.keys, g.start(g.request(atts, gates, msg, **more), who, drop, omega, mem), move, rounds, zero)


import inspect      # the rounding with the digits of w1 as kept places
_text = inspect.getsource(X.rounding).split("    j = c.mul(sig")[0] + '''    j = c.mul(sig, c.xor(H0, beta)); near = c.mul(eq, g); w1 = [c.place([(near, j)], [l[0]], "digit")]
    for i in range(3): w1.append(c.place([(c.no(l[i]), w1[i])], [l[i + 1]] if c.fault != "digit" else [l[i]], "digit"))
    return w1, near, l[4:13] + [c.mul(c.no(l[3]), w1[3]), c.xor(sig, j)]
'''
_space = dict(vars(X)); exec(_text, _space); rounding = _space["rounding"]
