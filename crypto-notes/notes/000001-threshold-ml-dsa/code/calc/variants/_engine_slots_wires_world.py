"""The coordinator for engine_slots_wires.py. It relays, merges and adds. A play changes what it sends through hooks."""
from _engine_slots_wires_batch import *

A9, X9, PAIRS, BAD = search(9, 3, 2, 1)
X7 = tuple(range(2, 12))
SIZES = dict(seven=dict(N=7, f=2, M=7, k=2, points=X7[:7], slots=(0, 1), anchors=((0, 1), (2, 3), (4, 5)), named=()),
             nine=dict(N=9, f=2, M=9, k=3, points=X9[:9], slots=A9, anchors=PAIRS, named=tuple(range(9))))
def profile(size="seven", **kw): return dict(SIZES[size], exit="hand", tags=True, shared=False, T=3, unpacked=True, family=(), equal=False) | kw


class World:
    def __init__(s, net, prof, C, setup=True):
        s.net, s.prof, s.C, s.N = net, prof, set(C), prof["N"]
        key = {c: net.rng.bytes(32) for c in combinations(range(s.N), 2)}
        s.p = {j: Signer(net, j, j in s.C, {l: key[min(j, l), max(j, l)] for l in range(s.N) if l != j}) for j in range(s.N)}
        s.good = [j for j in s.p if j not in s.C]
        s.ok = all([p.profile(prof=prof) for p in s.p.values()])
        s.su = s.ok and setup and s.setup(terms(prof))
        s.kid = None

    def setup(s, T):
        salts = {j: p.salt(su=None) for j, p in s.p.items()}
        sent = {j: p.join_setup(terms=T, salts=salts) for j, p in s.p.items()}
        if None in sent.values():
            return None
        macs = {j: p.echo_setup(sent={B: v for l in sent if l != j for B, v in sent[l][j].items()}) for j, p in s.p.items()}
        name = {p.store_setup(macs={l: macs[l][j] for l in macs if l != j}) for j, p in s.p.items()}.pop()
        [p.admitted.update((name, b"run")) for p in s.p.values()]
        return name

    def key(s, **kw):
        r = s.batch(kind="key", attempts=0, prep=tuple(range(s.N)), **kw)
        s.kid = s.p[s.good[0]].kid
        return r.passed == s.good

    def batch(s, hook=lambda r, j, pub, priv, run: (pub, priv), until=10, **kw):
        run = Run(s, kw)
        run.go(hook, until)
        return run


class Run:
    def __init__(s, w, kw):
        p = w.prof
        P = kw.get("prep", tuple(range(p["M"])))
        D = p["f"] + p["k"] - 1
        s.w, s.P, s.passed, s.sent, s.pub, s.delta = w, P, [], {}, {}, {}
        s.req = dict(kind="batch", kid=w.kid, su=w.su, prep=P, S=P[-p["T"]:], attempts=1, turn=0, blocks=(), wires=(), win=P[:2 * D + 1], lin=P[:D + 1], copy={}) | kw
        s.req["salts"] = {j: w.p[j].salt(su=s.req["su"]) for j in P}
        s.L, s.src, s.good = layout(p["points"], p["slots"], P), program(p, s.req), [j for j in P if j not in w.C]

    def toward(s, m, j): return total(m[l]["mac"][j] for l in s.P if l != j)
    def add(s, m, field): return [xs(c) for c in zip(*[m[l][field] for l in s.P if m[l][field] is not None])]
    def el(s, m, field="el"): return [[OUT[v] for v in s.L.slots(dict(zip(s.P, c)))] for c in zip(*[m[l][field] for l in s.P])]

    def slices(s, j): return {name: [xs(c) for c in zip(*[merged(s.L, j, s.sent[1][l]["lists"][name], n) for l in s.P if l != j and owner in (None, l)])] for name, owner, d, dom, n in s.src if owner != j}

    def go(s, hook, until):
        w, P, k = s.w, s.P, s.w.prof["k"]
        m = s.sent[1] = {j: w.p[j].request(req=s.req) for j in P}
        if None in m.values():
            return
        s.rid = w.p[P[0]].b["rid"]
        out = {}
        for j in P:
            sl, join = hook(1, j, s.slices(j), total(m[l]["join"][j] for l in P if l != j), s)
            out[j] = w.p[j].slices(join=join, slices=sl)
        for r in range(2, until):
            m = s.sent[r] = out
            if None in m.values():
                return
            val = lambda v: [v[k * t:k * t + k] for t in range(len(v) // k)]
            pub = {2: lambda: dict(notes={j: m[j]["note"] for j in P}, el=s.el(m)), 3: lambda: dict(el=val(s.add(m, "val"))), 4: lambda: dict(pts={j: m[j]["pt"] for j in P}),
                   5: lambda: dict(el=s.el(m), kept=s.el(m, "kept") if w.p[min(w.C, default=P[0])].b["elements"] else s.add(m, "kept")), 6: lambda: dict(lv=s.add(m, "lv")), 7: lambda: dict(lv=s.add(m, "lv")),
                   8: dict, 9: lambda: dict(pts={j: m[j]["pts"] for j in P})}[r]()
            s.pub[r] = pub
            if r == 5:
                s.tau = s.add(m, "tags")
            priv = lambda j: s.toward(m, j) if r in (3, 4, 8, 9) else (s.tau[s.req["S"].index(j)::len(s.req["S"])] if j in s.req["S"] else []) if r == 5 else None
            out = {j: w.p[j].reply(r=r, **dict(zip(("pub", "priv"), hook(r, j, pub, priv(j), s)))) for j in P}
        if until == 10:
            s.passed = [j for j in s.good if out[j] is not None]
            s.delta = {j: out[j]["delta"] for j in P if out[j]}

    def lump(s, name, u, panel=None):
        """The coordinator's part of a value that is handed off."""
        panel = panel or s.w.p[s.P[0]].last["panel"]
        return xs(ke(s.L.over(panel, j, u), s.delta[j][name]) for j in panel)

    def true(s, name, who=None):
        """Slots of a wire, read from honest points. Only judges of plays call this."""
        who = (who or s.good)[:s.w.prof["f"] + s.w.prof["k"]]
        pt = lambda b: b["w"][name] if name in b["w"] else b["pt"][name][0]
        return [read(a, [s.L.x[j] for j in who], [pt(s.w.p[j].last) for j in who]) for a in s.L.a]

    def open(s, t, msg=b"m", copy={}):
        S, k = s.req["S"], s.w.prof["k"]
        for j in S:
            s.w.p[j].approved = (msg,)
        m = s.tops = {j: s.w.p[j].top(rid=s.rid, t=t, msg=msg, copy=copy) for j in S}
        if None in m.values():
            return None
        hand = s.w.prof["exit"] == "hand"
        return [xs(m[j]["bits"][u] for j in S) ^ (OUT[DOWN[s.lump(("W", copy.get("wire", t)), u)]] if hand else 0) for u in range(k)]

    def show(s, i, copy):
        """The sums that the signers open on block i, by slot of the single wires."""
        for j in s.req["S"]:
            s.w.p[j].approved = (b"m",)
        m = [s.w.p[j].show(rid=s.rid, i=i, msg=b"m", copy=copy) for j in s.req["S"]]
        return {u: xs(x[u] for x in m) for u in m[0]}

    def gap(s, rows):
        """The errors of these rows, by slot and lane, from the last lists and the coins. All other rows hold."""
        L, p, b, pts = s.L, s.w.prof, s.w.p[min(s.w.C)].last, [s.pub[9]["pts"][l] for l in s.P]
        n = p["f"] + 2 * p["k"] - 1, p["f"] + p["k"], p["f"] + 1
        X, Y, Z = ([x[i] for x in pts[:n[i]]] for i in range(3))
        D = xs(trace(lmul(lread(a, L.xs[:n[0]], X), lread(a, L.xs[:n[1]], Y))) for a in L.a) ^ kread(L.a[0], L.xs[:n[2]], Z)
        return solve([b["om"](a, u, i) for a, u in rows for i in range(3)], km(D, ki(b["l0"])))

    def mask_sum(s, t, v, z=None, all_=False):
        z = z or s.w.p[v].mask_of(s.w.p[v].last, t, v)
        return xs(s.tops[j]["tags"][v] for j in s.req["S"] if j != v or all_) ^ s.lump(*z)

    def close(s, t, top, fix=lambda v: 0, bend=lambda vals, j: vals, macs=True):
        """The checks after Top. Gives the honest signers that accept this top."""
        S, p, rid = s.req["S"], s.w.p, s.rid
        hand = s.w.prof["exit"] == "hand"
        a = {j: p[j].check(rid=rid, t=t, top=top, sum=(s.mask_sum(t, j) ^ fix(j)) if hand and s.w.prof["tags"] else 0) for j in S}
        if not hand:
            v = s.vals = {j: p[j].points(rid=rid, t=t, macs={l: a[l][j] for l in S if l != j}) for j in S}
            if None in v.values():
                return []
            for j in S:
                vals = bend({l: v[l]["val"] for l in S}, j)
                p[j].finish(rid=rid, t=t, vals=vals, macs={l: p[l].F(j, 32, "step 8 points", p[l].held[rid]["d"], l, j, vals[l]) if l in s.w.C else v[l]["mac"][j] for l in S if l != j})
        return [j for j in S if j not in s.w.C and p[j].accepted.get((rid, t)) == top]
