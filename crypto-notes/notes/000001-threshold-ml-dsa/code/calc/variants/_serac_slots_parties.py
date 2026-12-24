"""Parties for serac_slots_inputs.py (Tables F and G of proofs/serac.md): Serac on slots and with panels, and signers in turns.

They extend the parties of serac_variants_inputs.py, with none of its variants. They test the number of slots and the panel in their own way. Slots are points of GF(32) and of GR(2^17, 5).
A field that ends in ? is a copy that a party drops while it keeps the rule which forms the value. A corrupt party runs the same code with no test, and at Open it drops such a copy together with the honest parties.
"""
from _serac_seeds_plays_c import *

BASE = {x for row in A + B + C + A_IDLE + B_IDLE + C_IDLE for x in row[0].split(", ")} - {"approvals end at a restart", "a party once", "roles inside", "keys inside the setup"}
MORE.add("appr")
R = 2 ** 17
lift = lambda a: np.array([a >> i & 1 for i in range(5)], np.int64)
def gr(a, b):      # products in Z[X]/(2^17, X^5 + X^2 + 1)
    a, b = np.broadcast_arrays(a, b); p = np.zeros(a.shape[:-1] + (9,), np.int64)
    for i in range(5): p[..., i:i + 5] += a[..., i:i + 1] * b % R
    for i in range(8, 4, -1): p[..., i - 5] -= p[..., i]; p[..., i - 3] -= p[..., i]
    return p[..., :5] % R
@lru_cache(maxsize=None)
def gr_weights(A, at):
    out = []
    for x in A:
        l = lift(1)
        for y in A:
            if y == x: continue
            d = (lift(x) - lift(y)) % R; i = lift(INV[x ^ y])
            for _ in range(5): i = gr(i, (2 * lift(1) - gr(d, i)) % R)
            l = gr(l, gr((lift(at) - lift(y)) % R, i))
        out.append(l)
    return out
def gr_share(g, v, f, n, at):
    co, out, v = [g.integers(0, R, v.shape + (5,)) for _ in range(f)], {}, v[:, None] % R * lift(1)
    for a in range(1, n + 1):
        y = np.zeros_like(v)
        for c in co: y = (gr(y, lift(a)) + c) % R
        out[a] = (v + gr(y, (lift(a) - lift(at)) % R)) % R
    return out
SUB = np.array([[v & ~t == 0 for v in range(64)] for t in range(64)])      # the cell v holds the product t of top bits


class Met(set):
    def add(m, rule): rule in BASE or super().add(rule)      # rules of the base have their rows in serac_variants_inputs.py
def make(seed, drop): n = Net(seed, drop); n.met = Met(); return n


class Slots(Prof):
    def __init__(p, **d): super().__init__(**(dict(rule="first", Tp=0, five=False) | d)); p.kap = len(p.slots); p.place = np.arange(1536) % p.kap
    def slot(p, index): return (index - 1) % p.kap
    def panel(p, S, prep):
        rest = [j for j in (p.A if p.rule == "holders" else prep) if j not in S][::-1 if p.rule in ("last", "holders") else 1]; S = S[p.rule == "apart":]      # short, holders and apart are faulty rules
        return tuple(sorted(tuple(S) + tuple(rest[:max(0, 2 * p.f + 1 - (p.rule == "short") - len(S))])))
    def arc(p, D):
        """The wires that b(D) sums, and its constant. Under layout (5) they are products of the top bits."""
        m = p.cells(D)
        if not p.five: return m, 0
        t = (SUB & m).sum(1) % 2 == 1; return np.append(False, t[1:]), int(t[0])
    def tag(p, net, K, W):
        out, n = np.zeros(52, np.int64), 24 // p.kap
        for s in range(p.kap if on(net, "tags read all slots") else 1):
            e = elems(np.pad(bits4(W)[:, p.place == s].ravel(), (0, 6144 - 6144 // p.kap)))[:n]; t = s * n * on(net, "own element for each slot"); out ^= xsum(m52(K[t:t + n], e))
        return out
def plan(net, p, j, panel, S, prep, slot, helper):
    """Weights of the products of party j: modulo P, on cells with the slot of the blind, at slot 1, on the constant of b with its slot, and on factor times screen."""
    if helper: O = G = panel if on(net, "deposits over the panel") else prep
    else: O, G = panel if on(net, "Open over the panel") else S, panel if on(net, "Answer over the panel") else S
    sc = slot if not helper or on(net, "cells at their slot") else 0; sb = 0 if helper or on(net, "one constant") else slot; w = lambda X, A, at=0: wt(X, A, j, at) if j in A else 0
    return dict(P=w("P", O), c=w("2", O, p.slots[sc]), sc=sc, one=w("2", O), b=w("2", O, p.slots[sb]), sb=sb, fP=w("P", G), f2=w("2", G))
def forms2(p, c, D, pool, kit, non):
    m, k = p.arc(D); return [(p.number(c, non["u"], pool["Gam"], kit["r"]) - mp(D, pool["one"])) % P, pool["one2"] ^ k * pool.get("oneb", pool["one2"]) ^ xsum(kit["cell"][m])]
def label(net, g, S, M, a, j): return ("approve", g if on(net, "batch in the MAC") else 0, S if on(net, "S in the MAC") else 0, H(M) if on(net, "message in the MAC") else 0, (a, j) if on(net, "ends in the MAC") else sorted((a, j)))


class Packed(Engine):
    """The ideal batches of the base, with their outputs dealt in slots."""
    def non(e, g, p, r, job, out, lie, void):
        pub, val = super().non(g, p, r, job, out, lie, void)
        for t, (n, x) in enumerate(zip(job["new"], val)):
            pt = gr_share(g, x["x"], p.f, p.N + 1, p.slots[p.slot(n)])
            for i in out: out[i]["items"][t].update(a=None, xp=pt[i], slot=p.slot(n))
        return pub, val
    def kit(e, g, p, r, job, out, lie, void):
        pub, val = super().kit(g, p, r, job, out, lie, void); sets = list(combinations(p.A, p.f)); one = draw(g, "2", (len(sets), 52))
        pieces = [one if on(e.net, "same pieces") else draw(g, "2", one.shape) for _ in p.slots]
        for i in out if p.kind == 1 else (): out[i]["pool"]["lam2"] = np.array([xsum(np.array([MUL[x, weights("2", (at, *U), i)[0]] for x, U in zip(pc, sets)])) for pc, at in zip(pieces, p.slots)])
        for t, (n, x) in enumerate(zip(job["new"], val)):
            pt = share(g, "2", (SUB[x["cell"]] if p.five else np.arange(64) == x["cell"]).astype(np.int64), p.f, p.N + 1, p.slots[p.slot(n)])
            for i in out: out[i]["items"][t].update(cell=pt[i], slot=p.slot(n))
        return pub, val
    def block(e, g, p, job, at): e.made.append(super().block(g, p, job, at)); return e.made[-1]
    def att(e, g, p, r, job, out, lie, void):
        e.made, S = [], job["S"]; O, W0 = p.panel(S, job["prep"]), r["who"][S[0]]["W"]
        class Entry(dict):      # the terms at Enter, if the points of a block take weights over the panel
            def __missing__(m, t):
                new = iter(e.made[len(e.made) - sum(not o for o in job["atts"][t]["old"]):]); bl = [e.items[o] if o else next(new) for o in job["atts"][t]["old"]]
                return W0[t] + sum((wt("q", S, a) - wt("q", O, a)) * pow(16, -1, Q) % Q * np.concatenate([x["pts"][a] for x in bl]) % Q for a in S)
        if not on(e.net, "entry among S"): r["who"][S[0]]["W"] = Entry()
        pub, val = super().att(g, p, r, job, out, lie, void); tags = e.keys[job["kid"]][1]
        for t, (x, J) in enumerate(zip(val, pub["J"])):
            W = (x["w1"] - (J >> (p.r - 4))) % 16; Wp = share(g, "2", bits4(W), p.f, p.N + 1, np.array(p.slots)[p.place])
            for i in out: out[i]["att"][t]["W"] = Wp[i]
            for v in job["S"] if p.kind == 1 else ():
                z = draw(g, "2", (52,)); zp = share(g, "2", z, p.f, p.N + 1); y = out[v]["att"][t]; y["tau"] = (y["tau"][0], p.tag(e.net, tags[v][1], W) ^ z)
                for i in out: y = out[i]["att"][t]; y["z"] = y["z"] | {v: (y["z"][v][0], zp[i])}
        return pub, val


class Signer(Holder):
    def take_profile(s, p):
        pan = [(S, M, p.panel(S, M)) for M in combinations(p.A, p.M) for S in combinations(M, p.T) if p.kind == 1]      # the three tests on panels stand for F2 and for the same clause of A6
        try: s.need(size_of_the_panel=all(len(set(O)) == len(O) == 2 * p.f + 1 for S, M, O in pan), panel_holds_S=all(set(S) <= set(O) for S, M, O in pan), panel_prepares=all(set(O) <= set(M) for S, M, O in pan),
                    number_of_slots=1 <= p.kap <= min(p.M - 2 * p.f, p.f + 1), fit_Tp=not p.Tp or p.T < p.Tp <= p.N and p.kind == 1)
        except Refused as e: return s.net.refused.append((s.j, "take profile", e.args[0]))
        return super().take_profile(p)
    def layer(s, kid, setup, v, run=None): s.need(keys_inside_the_setup=v in held(s.setups, setup)["hs"]); return super().layer(kid, setup, v, run)
    def approve(s, kid, S, ctx, msg):
        if s.j not in S and s.keeps("short context at an approver") and len(ctx) > 255: return s.net.refused.append((s.j, "approve", "short context at an approver"))
        super().approve(kid, S, ctx, msg)
    def deposits(s, p, pool, batch, panel): own = p.panel(pool["S"], pool["prep"]); return super().deposits(p, pool, batch, panel if s.corrupt or s.j not in own else own)
    @step("req")
    def join(s, req):
        p = s.profs[held(s.keys, req.get("kid"))["prof"]]; ap = req.get("appr")
        if (ap is not None) != bool(p.Tp and req.get("kind") == "att"): raise Refused("fields")
        if ap is not None: s.need(number_of_approvers=len(ap) == p.Tp - p.T, distinct_approvers=len(set(ap)) == len(ap), a_party_once=len(set(ap)) == len(ap), approvers_outside_S=not set(ap) & set(req["S"]), approvers_hold=set(ap) <= set(p.A))
        rid = super().join(req=req if on(s.net, "approvers in rid") else {k: v for k, v in req.items() if k != "appr"})
        if rid: s.pending[rid]["appr"] = ap
        return rid
    @step("rid")
    def verdict(s, rid):
        b, before = held(s.pending, rid), set(s.mem) | set(s.att); p = s.profs[s.keys[b["kid"]]["prof"]]; out = super().verdict(rid=rid); S, O = b["S"], p.panel(b["S"], b["prep"])
        for n in set(s.att) - before: s.att[n]["appr"] = b["appr"]
        for y in [s.mem[n] for n in set(s.mem) - before if s.mem[n]["kind"] == "non" and s.j in S]:
            A = S if on(s.net, "share among S") else O; y["a"] = p.k * gr(y["xp"], gr_weights(A, p.slots[y["slot"] * on(s.net, "share at its slot")])[A.index(s.j)])[:, 0] % R
        if out and p.kind == 1 and b["kind"] in ("kit", "non") and s.j not in O and not on(s.net, "only the panel deposits"):
            g = next(n[0] for n in set(s.mem) - before); return s.deposits(p, s.mem[b.get("pool", g), "pool"], s.mem[g, "batch"] if b["kind"] == "non" else None, b["prep"])
        return out
    def part(s, pool, batch, kind, y, panel, others, helper, slot=None):
        p = s.profs[s.keys[pool["kid"]]["prof"]]; w = plan(s.net, p, s.j, panel, pool["S"], pool["prep"], y.get("slot", 0) if slot is None else slot, helper); lam, l2, out = pool["lam"], pool["lam2"], {}
        if kind == "pool": v = [mp(w["P"], mp(lam, s.keys[pool["kid"]]["pts"]["Gam"][:, None])), mp(w["P"], lam), MUL[l2[0], w["one"]]]
        elif kind == "non": v = [mp(w["P"], mp(lam, y["u"][:, None]))]
        else: v = [mp(w["P"], mp(lam, y["r"])), mp(w["fP"], prod("P", y["fP"], y["aP"])), MUL[MUL[l2[w["sc"]][None], y["cell"][:, None]], w["c"]], MUL[prod("2", y["f2"], y["a2"]), w["f2"]]]
        for (what, X), x in zip(PLACES[kind], v):
            pads = [F(s.layer(pool["kid"], pool["setup"], l), X, x.shape, *hand(s.net, pool["g"], batch, *((s.j, l) if helper else (l, s.j)), kind, y.get("index"), what)) for l in others if l != s.j]
            out[what] = plus(X, [x * (not (s.corrupt and s.net.blank))] + [t if helper else neg(X, t) for t in pads])
        return out
    @step("kid", "S", "ctx", "msg", "g")
    def vouch(s, kid, S, ctx, msg, g):
        r = held(s.keys, kid); p = s.profs[r["prof"]]; k, t = s.keeps("approver reads kid"), s.keeps("approver reads S")
        if not p.Tp or len(g) != 32 or not len(set(S)) == len(S) == p.T or not set(S) <= set(p.A): raise Refused("fields")
        s.need(approver_approves=any((a[0] == kid or not k) and (a[1] == S or not t) and a[2:] == (ctx, msg) for a in s.approved), approver_is_no_signer=s.j not in S)
        return {l: mac(s.layer(kid, r["setup"], l), *label(s.net, g, S, formatted(ctx, msg), s.j, l)) for l in S if l != s.j}
    @step("al", "ctx", "msg", "macs?", "appr?", "slot?")
    def top(s, al, ctx, msg, macs=None, appr=None, slot=None):
        x = held(s.att, al); r = s.keys[x["kid"]]; p = s.profs[r["prof"]]; M = formatted(ctx, msg)
        s.closing(al, ready=x["step"] == "ready", approved=(x["kid"], x["S"], ctx, msg) in s.approved, short_context=len(ctx) < 256)
        if p.Tp:
            ap = appr if appr is not None and not s.keeps("approvers from the record") else x["appr"]
            s.closing(al, approvals=lambda: set(macs or {}) == set(ap) and all(macs[a] == mac(s.layer(x["kid"], x["setup"], a), *label(s.net, x["g"], x["S"], M, a, s.j)) for a in ap))
        x.update(M=M, step="top", d=H("d1", x["g"], al, M)); told = slot is not None and not s.keeps("places at their slots")
        w = lambda O: np.array([wt("2", O, s.j, at) for at in p.slots])[p.place * 0 + slot if told else p.place]; mine = [(b, p.openers(x["S"], b[1]), p.at(*b)) for b in p.blocks]
        return {b: ((MUL[x["W"][:, at], w(O)[at]] & 1) << np.arange(4)[:, None]).sum(0) ^ s.pad(x, O, "n", (at.stop - at.start,), x["d"], "top", b) for b, O, at in mine if s.j in O}
    @step("al", "sums", "D?", "tags?")
    def stage_reply(s, al, sums, D=None, tags=None):
        x, r, p = s.at(al, ("sent", 0), ("sent", 1)); st = x["step"][1]; at = slice(768 * st, 768 * st + 768)
        s.closing(al, forms=sums.shape == (768,) and 0 <= sums.min() and sums.max() < Q and (D is None) == (st == 0) and 0 <= (D or 0) < P, window=p.inside((sums + 16 * p.om * x["J"][at]) % Q))
        x["sums"][at] = sums; x.update(d=H("reply", x["d"], sums, D), D=D, step=1 if st == 0 else "release")
        if st and p.kind == 1:
            (K, K2), (a, b), own = r["pts"]["tag"], x["tau"], x["tags"][s.j]
            s.closing(al, tags=lambda: tags is not None and same((tags[0] + own[0] + a) % Q, inner(K, slots(x["sums"].reshape(6, 256)))) and same(tags[1] ^ own[1] ^ b, p.tag(s.net, K2, x["Ws"])))
        return True
    @step("al", "panel?", "slot?")
    def release(s, al, panel=None, slot=None):
        x, r, p = s.at(al, "release"); n, S, y = s.mem[x["nonce"]], x["S"], x["kit"]; pool = s.mem.get((y["g"], "pool"))
        if p.kind == 2: return s.second(al, x, r, p, n, S, y)
        s.closing(al, nonce_bound=n["st"] == ("bound",) and al in n["set"], pool_held=pool is not None and pool["st"][0] != "dropped"); n["st"] = ("spent",)
        O = panel if panel and not on(s.net, "panel at Open from the record") else p.panel(pool["S"], pool["prep"]); at = slot if slot is not None and not on(s.net, "slot from the record") else y["slot"]; hs = [h for h in O if h not in S]
        x["vw"] = x["d"]; x["z"] = (x["y"] + wt("q", S if on(s.net, "response among S") else O, s.j) * cmul(x["c"], r["pts"]["s1"])) % Q; w = plan(s.net, p, s.j, O, S, pool["prep"], at, False)
        x["kp"], pp = s.part(pool, None, "kit", y, O, hs, False, at), s.part(pool, None, "pool", pool, O, hs, False)
        pp["oneb"] = pp["one2"] ^ (MUL[pool["lam2"][0], w["one"]] ^ MUL[pool["lam2"][w["sb"]], w["b"]]) * (not (s.corrupt and s.net.blank))
        f = forms2(p, x["c"], x["D"], pp, x["kp"], s.part(pool, n["g"], "non", n, O, hs, False)); x["step"] = "answer"
        return [plus(X, [v, neg(X, times(X, wt(X, S, s.j), y["a" + X])), s.pad(x, S, X, SHAPE[X], x["vw"], "open")]) for X, v in zip("P2", f)]
    def phi(s, su, X, lab, without=None, zero=False, at=0): return plus(X, [times(X, 1 if zero else weights(X, (at, *U), s.j)[0], F(k, X, SHAPE[X], *lab, U)) for U, k in su["seeds"].items() if without not in U])
    def second(s, al, x, r, p, n, S, y):
        """Release in the second kind, on slots."""
        s.closing(al, nonce_bound=n["st"] == ("bound",) and al in n["set"]); n["st"] = ("spent",); net, vw, su, K, m = s.net, x["d"], s.setups[x["setup"]], S[:p.f + 1], 24 // p.kap; (c1, c2), dW = chi(net, vw), x["W"] ^ bits4(x["Ws"])
        part = [xsum(m52(c1[t * m * on(net, "a weight for each slot"):][:m], elems(np.pad(dW[:, p.place == t].ravel(), (0, 6144 - 6144 // p.kap)))[:m])) for t in range(p.kap if on(net, "first wire on all slots") else 1)]
        low, sb, sw = np.concatenate([x["low"][b] for b in p.blocks]), *(p.slots[y["slot"] * on(net, "last %s in the slot of the kit" % t)] for t in ("blind", "weight")); vals, keys = {}, []
        for i in K:
            bl = lambda t, at=0: s.phi(su, WIRES[t], ("release", x["kid"], vw, "blind", t, i), at=at); key = lambda t, zero=False: s.phi(su, WIRES[t], ("release", x["kid"], vw, "key", t, i), i, zero)
            v = [xsum(np.array([MUL[m52(bl(0, at), e), wt("2", S, s.j, at)] for at, e in zip(p.slots, part)])), wt("q", S, s.j) * m11(bl(1), inner(c2, groups((low - x["sums"]) % Q))) % Q,
                 mp(wt("P", S, s.j), mp(bl(2), (x["T"] - x["D"]) % P)), MUL[MUL[bl(3, sb), xsum(y["cell"][p.cells(x["D"])]) ^ 1], wt("2", S, s.j, sw)]]
            for t, X in enumerate(WIRES): vals[i, t] = plus(X, [times(X, wt(X, S, s.j), key(t)), v[t], s.pad(x, S, X, SHAPE[X], vw, "release", i, t)])
            if i == s.j: keys = [key(t, True) for t in range(4)]
        last, z = np.array([vals.pop((i, 3)) for i in K]), x["y"] + wt("q", S, s.j) * cmul(x["c"], r["pts"]["s1"]) + s.pad(x, S, "q", (1280,), vw, "response")
        if keys: last, z = last ^ wrap("wrap", vw, s.j, len(K), *keys[:3]), z + lock("lock", vw, s.j, *keys)
        if s.corrupt: s.kept = dict(keys=keys)
        s.close(al); return dict(first=vals, last=last, z=z % Q)


class Field(World):
    """The coordinator. It keeps deposits helper by helper, and asks approvers for MACs."""
    def __init__(w, net, N=5, bad=(2,), prep=None, appr=None, kits=16, blank=False, **d):
        if not hasattr(net, "eng"): net.eng, net.bad, net.quiet, net.bend, net.blank = Packed(net), set(bad), False, 0, blank; expand.cache_clear()
        w.prep, w.appr, w.kits, w.rows, w.flip, w.macs, w.told, w.use = prep, appr, kits, {}, 0, None, {}, None
        super().__init__(net, N, bad, {j: Signer(net, j, j in bad) for j in range(1, N + 1)}, **(MAIN | dict(f=1, M=4, T=2, kind=1, slots=(0, 31)) | d))
    def profile(w, **more): p = Slots(holders=tuple(x.key for x in w.J.values()), **(w.d | more)); [x.take_profile(p) for x in w.J.values()]; return p
    def preparers(w, su=None): return w.prep or w.p.A[:w.p.M]
    def ask(w, kind, *a, **k): r = super().ask(kind, *a, **k); return r | (dict(appr=w.appr) if w.p.Tp and kind == "att" else {})
    def get(w, kind, peek=False, fit=lambda n: True, **more):
        pool = w.stock.setdefault((w.kid, kind, repr(more), w.su, w.S, w.prep), [])
        for _ in range(12):
            for n in pool:
                if fit(n): peek or pool.remove(n); return n
            pool += w.batch(kind, 3 if kind == "non" else w.kits, **more)
        raise Stop
    def add(w, pool, batch, raw_): w.rows.setdefault((pool, batch), {}).update({h: {(k, i): v for k, i, v in rows} for h, rows in raw_.items()})
    def sums(w, pool, batch, kind, index):
        T, got = len(w.info[pool]["S"]), w.rows.get((pool, batch), {}); shape = dict(Gam=(128, 4), one=(4,), one2=(52,), r=(4,), fa=(T, 4), cell=(64, 52), fa2=(T, 52), u=(256, 4))
        return {x: plus(X, [np.zeros(shape[x], np.int64)] + [must(got.get(h))[kind, index][x] for h in (w.helpers(pool) if w.use is None else w.use)]) for x, X in PLACES[kind]}
    def vouches(w, al, msg, ctx=b"", who=None, **lie): B = w.att[al]; return {a: w.J[a].vouch(**(dict(kid=B["kid"], S=B["S"], ctx=ctx, msg=msg, g=al[0]) | lie)) or {} for a in who or w.info[al[0]]["appr"] if a in w.J}
    def top(w, al, msg, ctx=b"", who=None, **ask):
        B = w.att[al]; m = ((w.macs or w.vouches)(al, msg) if w.p.Tp else {}); more = lambda j: dict(macs={a: x[j] for a, x in m.items() if j in x}) if w.p.Tp else {}
        got = [must(w.J[j].top(al=al, ctx=ctx, msg=msg, **more(j), **w.told, **ask)) for j in B["S"]]
        return np.concatenate([xsum(np.array([x[b] for x in got if b in x])) for b in B["p"].blocks]) ^ w.flip
    def opened(w, al, **ask):
        B = w.att[al]; got = [must(w.J[j].release(al=al, **ask)) for j in B["S"]]; (g, i), (b, n) = B["kit"], B["nonce"]
        f = forms2(B["p"], B["c"], B["told"], w.sums(g, None, "pool", None), w.sums(g, None, "kit", i), w.sums(g, b, "non", n)); return [plus(X, [f[t]] + [m[t] for m in got]) for t, X in enumerate("P2")]
