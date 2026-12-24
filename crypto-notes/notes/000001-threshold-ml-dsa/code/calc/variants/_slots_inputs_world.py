"""The ideal parts for the holders of _slots_inputs_signer.py, and the coordinator. Circuits on bits, the link and the keys of a set-up are ideal."""
from _slots_inputs_signer import *


class Net(kit.Net):
    omega = 55
    def __init__(n, seed=0, drop=()): super().__init__(seed, drop); n.seed = seed


class Stock(Group):
    """A key and the circuits of a batch on values."""
    made = {}
    def __init__(g, f, seed):
        g.f, g.all, g.code, g.cache, g.true, g.rng = f, (), X.leaders(f), {}, {}, np.random.default_rng(seed); XG.rng = g.rng; g.keygen()
    def deal(g, ring, x): return {}
    def once(g, at, make):
        if at not in g.cache: XG.rng = g.rng; g.cache[at] = make()
        return g.cache[at]
    def parts(g, kind, count, n):
        def make(): y, near, pay = (x.reshape(count, -1) for x in g.nonce(SLOTS[kind][0] * count)); return y, g.slots(kind, near, pay)
        return g.once((kind, count, n), make) if count else ((), ())
    def round(g, x):
        def make():
            c, T = g.line(x.ravel(), Q, plus=g.f == 1); w1, near, pay = (number(c, t if isinstance(t, list) else [t], x.size).reshape(x.shape) for t in rounding(c, T, g.f == 1))
            return w1, g.slots("w", near, pay)
        return g.once(x.tobytes(), make)


class World:
    """The holders of one profile. 'bad' lists the cheaters. 'false' holds what they add to the numbers that they enter, and 'lack' the test slots that get no digit.
    All holders lose the key of the set 'lose' before key generation, and that of 'later' after it."""
    base = {}
    def __init__(w, net, prof, bad=(1,), form="packed", anchors=None, move=None, lose=None, later=None, start=0):
        w.net, w.p, w.bad, w.joins, w.src, w.rnd, w.true, w.count, w.false, w.lack = net, Box(**prof), tuple(bad), {}, {}, {}, {}, start, {}, (); p_ = w.p; w.lost = (lose, later)
        w.secret, w.rng, w.all, w.points = net.rng.bytes(32), net.rng, tuple(range(1, p_.N + 1)), Points(p_); w.keys = World.base.setdefault((p_.N, p_.f), None) or Keys(p_.N, p_.f, 1); World.base[p_.N, p_.f] = w.keys
        w.g = Stock.made.setdefault((p_.f, net.seed % 2), None) or Stock(p_.f, 10 * p_.f + net.seed % 2); Stock.made[p_.f, net.seed % 2] = w.g
        w.h = {j: Signer(net, j, w, j in w.bad) for j in w.all}; w.good = [j for j in w.all if j not in w.bad]; w.form, w.up = form, False
        if not all([h.take(profile=prof) for h in w.h.values()]): return
        salts = [net.rng.bytes(16) for j in w.all]; su = {h.set_up(salts=salts, form=form, **({"anchors": anchors} if anchors else {})) for h in w.h.values()}; w.su = su.pop()
        if su or w.su is None: return
        for h in w.h.values(): h.store.setups[w.su].covers.pop(lose, None)
        salts = [net.rng.bytes(16) for j in w.all]; w.made = t = Talk(w, {j: h.generate(su=w.su, salts=salts, number=0) for j, h in w.h.items()}).run(move=move)
        kids = {t.ends.get(j) for j in w.good}; w.kid = kids.pop(); w.up = not kids and w.kid is not None
        for h in w.h.values(): h.store.setups[w.su].covers.pop(later, None)
    def lasting(w, j): return {V: x for V, x in w.keys.seeds[j].items() if j not in V}, Held({b: x for b, x in w.keys.pairs.items() if j in b})
    def cover_key(w, su, b): return H(w.secret, su, b, size=32)
    def joined(w, rid, j, q): w.joins.setdefault(rid, {})[j] = q
    def forms(w, ring, x, *slots):
        """One value in several slots, from the same pieces. A slot is a number, or one number for each row of x."""
        x, m, a = np.asarray(x) % ring.mod, ring.mod, set(w.points.slots(ring.fam)); sets = [V for V in w.points.sets if not a & set(V)]
        part = [w.rng.integers(0, m, x.shape) for _ in sets[1:]]; part.insert(0, (x - sum(part)) % m); out = {j: [] for j in w.all}
        for t in map(np.asarray, slots):
            for j in w.all:
                v = np.zeros(x.shape, ring.dtype)
                for V, u in zip(sets, part):
                    if j not in V: v = ring.add(v, ring.mul(w.points.phi(ring.fam, j, V)[t].reshape(t.shape + (1,) * (x.ndim - t.ndim)), u.astype(ring.dtype)))
                out[j].append(Box(v=v, s=t))
        return out
    def key(w, rid, j):
        if rid not in w.src:
            g, k = w.g, w.p.kappa; s = np.concatenate([g.s1, g.s2]).ravel(); home = ranged(even(2816, k), 2816)
            a = P.power(w.rng.integers(1, Q, 5632), 3 * ROOT) * UNITS[np.concatenate([(s + 4) // 3, (s + 4) % 3])] % Q      # uniform among the residues that give these trits
            r, t = w.forms(N_, s, home, *range(k)), w.forms(P, a, np.tile(home, 2), *range(k * (not w.p.again)))
            w.src[rid] = {i: Box(a=t[i][0].v, each=[x.v for x in t[i][1:]], p=r[i][0].v, ps=[x.v for x in r[i][1:]], pub=g.pub) for i in w.all}
        return w.src[rid][j]
    def share(w, x, S, sb, index, name):
        p_, J = w.p, len(S.zeta); sp = tests_of(p_, J, sb, index); bit = sp if p_.wide else np.full(J, sb); at = dict(a=sp, b=sp, zeta=sp if p_.tight else np.full(J, sb), lam=bit, A=bit, B=bit)
        return {x + a: w.forms(B if a in ("lam", "A", "B") else N_, getattr(S, a) + (w.false.get(("zeta",) + name, 0) if a == "zeta" else 0), t) for a, t in at.items()}
    def sources(w, rid, j):
        q = w.joins[rid][j]
        if rid not in w.src:
            at, n, p_, T = w.points.more, w.count, w.p, {}; w.count += 1; out = {i: Box(K=[], F=[], own=[], set=[]) for i in w.all}; spread = ranged(p_.y, 1280)
            for x, rows, lo, hi in (("K", q.slots["K"], 0, 768), ("F", list(zip(q.slots["attempt"], q.slots["F"])), 768, 1280)):
                for i, (y, S, (sb, sr)) in enumerate(zip(*w.g.parts(x, len(rows), n), rows)):
                    r = y - w.false.get(("y", x, i), 0); T["y", x, i], T["zeta", x, i] = y, S.zeta; T[x, i] = Box(y=r.reshape(-1, 256), slots=S, sb=at(sb), sr=at(sr))
                    d = dict(y=w.forms(P, r.reshape(-1, 256), at(sr)), **w.share(x, S, at(sb), i, (x, i)))
                    if "low" in p_.packs: d["y2"] = w.forms(P, r, spread[lo:hi])
                    for l in w.all: getattr(out[l], x).append(Box(**{a: v[l][0] for a, v in d.items()}))
            for i, u in enumerate(q.slots["gate"]):
                V = w.rng.integers(0, 2**BITS, (p_.f + 1, 1536)); T["gate", i], T["m", i] = V[:-1].sum(0), V.sum(0); d = w.forms(P, V[-1], ranged(p_.m, 1536) if "low" in p_.packs else at(u))
                for l in w.all: out[l].set.append(d[l][0].v); out[l].own.append(V[q.prep.index(l)] if l in q.prep[:p_.f] else 0 * V[0])
            w.src[rid] = out, T
        return w.src[rid][0][j]
    def rounded(w, rid, j, D):
        """The rounding of D' plus the line, on values."""
        at = (rid, np.array(D).tobytes())
        if at not in w.rnd:
            q, T = w.joins[rid][j], w.src[rid][1]; out = {l: [] for l in w.all}
            x = np.array([(e + sum(values(P, 1536, None, w.keys.seeds[0][V], V, "src", rid, ("xi", i)) for V in w.points.sets)) % Q for i, e in enumerate(D)])
            for i, (w1, S) in enumerate(zip(*w.g.round(x)) if len(x) else ()):
                sb = w.points.more(q.slots["attempt"][i]); have = np.array([(i, k) not in w.lack for k in range(26)], np.uint8); V = w.rng.integers(0, 64, 26) * have
                T["zeta", "w", i], T["w", i] = S.zeta, Box(w=S, w1=w1, x=x[i], V=V, sb=sb)
                d = dict(w1=w.forms(B, bits(w1, 4).ravel(), sb), V=w.forms(N_, V, tests_of(w.p, 26, sb, i)), place=w.forms(B, bits(S.place & 63, 6).ravel(), sb), bits=w.forms(B, bits(V, 6).ravel(), sb), **w.share("w", S, sb, i, ("w", i)))
                for l in w.all:
                    out[l].append(Box(have=have, **{a: v[l][0] for a, v in d.items()})); out[l][-1].bits.v *= np.tile(have, 6); out[l][-1].V.v *= have
            w.rnd[at] = out
        return [copy.copy(x) for x in w.rnd[at][j]]
    def link(w, rid, j, name, asked):
        at = (rid, name, H(*[lam for _, _, lam in asked]))
        if at not in w.rnd: W, T = RING[name], w.src[rid][1]; w.rnd[at] = w.forms(SE.POINT[W.fam], sum((np.ravel(T[n])[k][:, None] % W.mod * lam % W.mod).sum(0) for n, k, lam in asked) + np.zeros(WIDTH[name], np.int64), 0)
        return w.rnd[at][j][0].v[None]

    def order(w, count, gates, carry=(), prep=None, O=None, slots={}, **more):
        """A request of an honest coordinator: bits take the slots in turn, and a carried part keeps the slot of its residues."""
        k, new, prep = w.p.kappa, count - len(carry), prep or w.all[:w.p.M]; carry = tuple(c if len(c) == 2 else (c, 0) for c in carry)
        s = dict(K=[((i + 1) % k, i % k) for i in range(new)], attempt=[i % k for i in range(count)], gate=[i % k for i in range(gates)]) | slots
        s = dict(F=[w.true[n].sr for n, _ in carry] + [b for _, b in s["K"]]) | s
        return dict(kid=w.kid, su=w.su, prep=prep, salts={j: w.h[j].salt(kid=w.kid) for j in prep}, O=O, form=w.form, count=count, gates=gates, carry=carry, slots=s) | more
    def batch(w, count, gates, carry=(), move=None, **more):
        """Gives the names of attempts and gates, or None."""
        q = w.order(count, gates, carry, **more); w.last = t = Talk(w, {j: w.h[j].join(**q) for j in q["prep"]}).run(move=move); good = [j for j in q["prep"] if j not in w.bad]
        if any(t.ends.get(j) is None for j in good): return None
        names, T = t.ends[good[0]], w.src[t.id][1]; g = names[0][0]; K_ = [n for n, _ in q["carry"]] + [(g, "K", i) for i in range(count - len(carry))]
        for n in names: w.true[n] = T[n[1:]] if n[1] == "K" else T["m", n[2]] if n[1] == "gate" else None
        for i in range(count): w.true[g, "attempt", i] = Box(K=K_[i], y=np.concatenate([w.true[K_[i]].y, T["F", i].y]), F=T["F", i].slots, **vars(T["w", i]))
        return [n for n in names if n[1] == "attempt"], [n for n in names if n[1] == "gate"]
    def stock(w, a, msg, omega=55): w.g.true = w.true; return w.g.once((w.true[a].y.tobytes(), msg, omega), lambda: w.g.stock(a, msg, omega))
    def request(w, atts, gates, M, O=None, S=None, approve=True, approval=None, **more):
        O = O or w.all[:w.p.T]; S = S or O[:w.p.nS]
        for j in S if approve else (): w.h[j].approve(w.kid, M)
        return dict(kid=w.kid, O=O, S=S, mu=message_rep(w.g.pub.pk, M), digest=H("message", M), attempts=tuple(atts), gates=tuple(gates), approval=approval, **more)
    def clone(w, j):      # a cheater on a second view
        h = copy.copy(w.h[j]); h.mem, h.work, h.past = Held({n: copy.copy(x) for n, x in h.mem.items()}), Held(), {}
        for n, x in h.mem.items(): x.state = dict(x.state) if n[1] == "K" else x.state
        return h
    def start(w, req, who=None, zero=(), party={}): party = {j: party.get(j) or w.h[j] for j in who or req["O"]}; return Talk(w, {j: h.start(**req) for j, h in party.items()}, zero, party, req)
    def run(w, atts, gates, M, rounds=99, move=None, who=None, zero=(), **more): return w.start(w.request(atts, gates, M, **more), who, zero).run(rounds, move).end()


class Talk:
    """The coordinator of one key generation, batch or run. It keeps all messages by digest. 'zero' lists slots that it takes as fill."""
    def __init__(s, w, first, zero=(), party=None, req=None):
        s.w, s.zero, s.party, s.req, s.msgs, s.order, s.log, s.told, s.ends, s.last, s.z = w, zero, party or w.h, req, {}, {}, {}, [], {}, {}, None
        s.id = next((m["id"] for m in first.values() if m), None)
        for j, m in first.items(): s.take(j, m)
    def take(s, j, m):
        if m and "end" in m: s.ends[j] = m["end"]; m = m["end"] if isinstance(m["end"], dict) else None
        s.last[j] = m if m and "release" not in m else None
        for t in (m or {}).get("places", []) + (m or {}).get("bundles", []):
            at = (m["g"], t["name"])
            if at not in s.msgs: s.msgs[at] = {}; s.order.setdefault(m["g"], []).append(Box(**dict(members=None, senders=m["senders"]) | t | dict(ring=RING[t["ring"]], r=m["round"], g=m["g"])))
            if t["msg"] is not None: s.msgs[at][s.party[j].j] = t["msg"]
    def solve(s, g):
        out = {}
        for t in s.order.get(g, ()):
            got = s.msgs[g, t.name]
            if t.members is None:
                if set(got) == set(t.senders): out[t.name] = functools.reduce(lambda a, b: plus(t.ring, a, b), got.values())
                continue
            a = s.w.points.slots(t.ring.fam)[:s.w.p.kappa]
            if len(got) + len(s.zero) < len(t.senders): continue
            vals, at = [at_point(t.ring, x, got | {a[z]: None for z in s.zero if len(got) < len(t.senders)}) for x in a], [0] * len(a)
            if t.ring is B: vals = [(v[None] >> np.arange(5, dtype=np.uint8)[:, None] & 1).ravel() for v in vals]
            for x in t.members:
                out[x["name"]] = e = np.zeros(x["n"], t.ring.dtype)
                for i, idx in lanes(x["home"], x["n"]): e[idx], at[i] = vals[i][at[i]:at[i] + len(idx)], at[i] + len(idx)
        s.log |= out
        return out
    def reply(s, j):
        m = s.last[j]
        if "macs" in m: return dict(mac=np.bitwise_xor.reduce(list({s.party[i].j: x["macs"][s.party[j].j] for i, x in s.last.items() if x and s.party[j].j in x.get("macs", ())}.values()) + [np.zeros(4, U)]))
        got, want = s.solve(m["g"]), [(x, RING[b["ring"]]) for b in m["places"] + m["bundles"] for x in b.get("members", [b])]
        e = dict(values={x["name"]: got[x["name"]].copy() if x["name"] in got else np.zeros((x["n"],) + r.vtail, r.dtype) for x, r in want})
        if m["verdict"]:
            l = s.party[j].j; parts = [x["verdict"][l] for x in s.last.values() if x and x.get("verdict") and x["g"] == m["g"] and l in x["verdict"]]
            e["sums"] = {W: sum(x[W] for x in parts) % RING[W].mod + 0 * v for W, v in next(iter(m["verdict"].values())).items()}
        return e
    def step(s, who=None, move=None):
        """One round for these parties, each on the digest that it holds. 'move' may change a reply."""
        told = {j: s.reply(j) for j in who or list(s.last) if s.last[j]}
        for j, e in told.items():
            if move: move(e, s, j)
            s.take(j, s.party[j].reply(id=s.last[j]["id"], **e))
        s.told.append(told)
        return bool(told)
    def run(s, rounds=99, move=None):
        while rounds and s.step(move=move): rounds -= 1
        return s
    def end(s):
        for j, h in s.party.items(): h.close(s.id)
        for g in s.order: s.solve(g)
        for m in [m for m in s.ends.values() if isinstance(m, dict)][:1]:
            z = [v for k, v in s.solve(m["g"]).items() if k[0] == "z"]; i = m["release"]
            w1 = word(np.concatenate([v for e in s.told for x in list(e.values())[:1] for k, v in x.get("values", {}).items() if k[0] == "top" and k[-1] == i]).reshape(4, -1)); ct = challenge(s.req["mu"], w1)
            if sum(map(len, z)) == 1280: s.z = Box(z=centre(np.concatenate(z).reshape(5, 256)), ct=ct, c=sample_in_ball(ct), w1=w1.reshape(6, 256), a=s.req["attempts"][i])
        return s
    def steps(s, j=1): h = s.party[j]; return h.work.get(s.id) or h.past[s.id]      # the memory of a cheater
