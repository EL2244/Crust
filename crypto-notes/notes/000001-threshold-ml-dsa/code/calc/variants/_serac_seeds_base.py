"""Profiles, fields and the ideal engine for serac_variants_inputs.py (Tables A to C of proofs/serac-variants-joined.md).

Fields and streams are those of outside_serac_toy.py, at full size, with four residues modulo P in place of six. The engine draws its values from all seeds of the set-up and the name (a key is one of three, fixed by these, and the d_j of an attempt are fresh up to their sum),
and deals them as points of degree f. The copy of s1 in the ring is held modulo q. No place is packed, so slots serve this copy only.
"""
from itertools import combinations
from pathlib import Path

exec((Path(__file__).resolve().parent / "outside_serac_toy.py").read_text().split("class World:")[0])
from _inputs_kit import H, Net, Party, Refused, controls, step, xor

KEYS = [new_key() for _ in range(3)]
TABLES[320] = SC["coin_tables"](SC["mpf"](2 ** 17) / (9 * SC["mpf"](320) * Q / 2 ** 17) / 2 ** 41)
FIT = dict(margin=16 * BETA, noise=1.0, level=9.05, table="true", coin="true", dealers="first", rot=0, slots=(0,), k=480, r=10, r2=9, m0=1, V="", sets=None)
draw = lambda g, kind, shape: g.integers(0, MOD.get(kind, 32), shape)
F = lambda key, kind, shape, *lab: raw(kind, shape, H(key, kind, lab))
matrix = lru_cache(maxsize=None)(expand_a)
tr_of = lambda rho, t: hashlib.shake_256(pk_encode(rho, power2round(t)[0])).digest(64)
mu_of = lambda rho, t, m: hashlib.shake_256(tr_of(rho, t) + m).digest(64)
formatted = lambda ctx, msg: bytes([0, len(ctx) % 256]) + ctx + msg
near = lambda v: (P >> 17) * v + (v >> 16)
def on(net, rule): net.met.add(rule); return rule not in net.drop      # a rule on labels, programs or copies, which all parties read alike
def held(d, k):
    if k not in d: raise Refused("not held")
    return d[k]
def m52(a, b):
    a, b = np.broadcast_arrays(a, b); m, p = MUL[a[..., :, None], b[..., None, :]], np.zeros(a.shape[:-1] + (103,), np.int64)
    for i in range(52): p[..., i:i + 52] ^= m[..., i, :]
    for i in range(102, 51, -1): p[..., i - 52] ^= p[..., i]; p[..., i - 49] ^= p[..., i]
    return p[..., :52]
m11 = lambda a, b: fold(a[..., :, None] * b[..., None, :] % Q)
prod = lambda X, a, b: m11(a, b) if X == "q" else m4(*np.broadcast_arrays(a, b)) if X == "P" else m52(a, b)
xsum = lambda v: np.bitwise_xor.reduce(v, axis=0)
def elems(W):      # 4 x 1536 points of bits as 24 elements of K
    v = np.concatenate([W.ravel(), np.zeros(96, np.int64)]).reshape(24, 52, 5); return xsum(np.array([MUL[v[..., a], 1 << a] for a in range(5)]))
bits4 = lambda w: w[None] >> np.arange(4)[:, None] & 1
groups = lambda v: np.concatenate([v, np.zeros(4, np.int64)]).reshape(140, 11)
ONE = np.eye(52, dtype=np.int64)[0]
def wt(kind, A, j, at=0): return weights(kind, tuple(A), at)[tuple(A).index(j)]
cmul = lambda c, v: mul(c, v.reshape(-1, 256)).ravel()


class Prof:
    """A profile with its list, and what follows from it."""
    def __init__(p, **d):
        d = FIT | d; p.__dict__.update(d); p.hash, p.list = H("profile", d), H("list", p.holders); p.N, p.b = len(p.holders), d.get("b", 18); p.A = tuple(range(1, p.N + 1))
        s = p.step = p.k * Q / 2 ** 17; p.L = 2 ** 17 / (9 * s); h0 = max(1, p.T - p.f); p.V1, p.V2 = (1.7 * s ** 2 + 32 * 1183 ** 2) * p.noise / h0, 1200 ** 2 / h0
        p.g, p.om, n = 330 * 2 ** 16 // p.k, (Q - 1) >> p.r, p.f + 1; p.lev = lambda x: int(np.ceil(x * 843 / (3 * s) / p.L * 2 ** 41)); p.tables, p.cap = TABLES[p.k]
        p.lo, p.hi, p.nb = n * 2 ** (23 - p.b) - Q // 2 ** p.b, Q - n - 16, 1 if p.kind == 1 else p.T
        p.keys = {j: p.holders[j - 1] for j in p.A}; p.blocks = [(s_, i) for s_ in range(2) for i in range(p.nb)]; p.terms = (p.f, p.slots)
    def inside(p, ps, margin=None): m = p.margin if margin is None else margin; return bool(((ps >= p.lo + m) & (ps < p.hi - m)).all())
    def at(p, st, i): return slice(768 * st + 768 * i // p.nb, 768 * st + 768 * (i + 1) // p.nb)
    def openers(p, S, i): return tuple(S) if p.kind == 1 else tuple(sorted(S[(i + p.rot + t) % len(S)] for t in range(len(S) // 2 + 1)))
    def panel(p, S, prep): return tuple(sorted(tuple(S) + tuple(j for j in prep if j not in S)[:max(0, 2 * p.f + 1 - len(S))]))
    def deal_by(p, prep): return tuple(prep[:p.f + 1]) if p.dealers == "first" else (p.dealers,) * (p.f + 1)
    def cells(p, D, level=None): return (np.arange(64) + (-((D << 41) + p.lev(p.level if level is None else level) * P) // (P << 35))) % 64 < 33
    def number(p, c, u, gam, r): cc = star(c, c); return (c @ u + mp((p.g * np.append(49, 2 * cc[1:128]) % P)[:, None], gam.reshape(128, -1)).sum(0) + r) % P


def share(g, kind, v, f, n, at=0):
    """Points at 1 to n of a polynomial of degree f with the value v at the slot."""
    co, out = [draw(g, kind, v.shape) for _ in range(f)], {}
    for a in range(1, n + 1):
        y = np.zeros_like(v)
        for c in co: y = (mp(y, a) + c) % P if kind == "P" else (y * a + c) % Q if kind == "q" else MUL[y, a] ^ c
        out[a] = (v + mp(y, (a - at) % P)) % P if kind == "P" else (v + (a - at) * y) % Q if kind == "q" else v ^ MUL[y, a ^ at]
    return out
def key_points(net, g, p, key):
    n = p.N + 1; seed = g.integers(2 ** 62); own = lambda: g if on(net, "own polynomial") else np.random.default_rng(seed)
    out = dict(s1=share(own(), "q", np.append(key.s1.ravel(), [0] * 256) % Q, p.f, n), s2=share(own(), "q", key.s2.ravel() % Q, p.f, n), Gam=share(g, "P", key.gam[:128] % P, p.f, n))
    out["s1"] = {a: v[:1280] for a, v in out["s1"].items()}; tags = {}
    for t, at in enumerate(p.slots): out["ring", t] = share(g, "q", key.s1.ravel() % Q, p.f, n, at)
    for v in p.A if p.kind == 1 else ():
        K, K2 = tags[v] = draw(g, "q", (256, 11)), draw(g, "2", (24, 52))
        out["sig", v] = share(g, "q", slotwise(K, slots(-16 * key.s2 % Q)), p.f, n)
    return {a: {x: v[a] for x, v in out.items()} | dict(tag=tags.get(a)) for a in range(1, n + 1)}, tags


class Engine:
    """Ideal key generations and batches. A run goes on when all preparers have joined one name, and its values are a function of the seeds, the name and, in an attempt, the W that each signer hands in, but for the d_j, which are fresh up to their sum."""
    def __init__(e, net): e.net, e.keys, e.items, e.runs, e.next, e.drawn = net, {}, {}, {}, 0, {}
    def join(e, a, name, **job):
        r = e.runs.setdefault(name, dict(who={}, out=None))
        if a in r["who"]: r.update(who={}, out=None)      # the same name again
        r["who"][a] = job
    def end(e, a, name):
        r = held(e.runs, name)
        if r["out"] is None: raise Refused("no end")
        return r["ok"], r["out"][a]
    def run(e, name, fail=False, lie=None, void=(), off=0):
        """The adversary lets the run end. It may fail it or add a lie. It gets the public values, and all values on seeds that it knows or from a spoiled key generation."""
        r = e.runs.get(name); job = r and r["who"][min(r["who"])]
        if not r or any(a not in r["who"] for a in job["prep"]): return None
        seeds, p, split = {}, job["p"], False
        for x in r["who"].values():
            for U, k in x["seeds"].items(): split |= seeds.setdefault(U, k) != k
        g, out = stream(H(seeds, name)), {a: {} for a in range(1, p.N + 2)}; known = all(k in e.net.close() for k in seeds.values())
        if job["kind"] == "key":
            key = e.drawn.setdefault(H(seeds, name), KEYS[e.next % 3]); e.next += 1; pt, tags = key_points(e.net, g, p, key); e.keys[H("keyname", name)] = (key, tags)
            for a in out: out[a] = dict(rho=key.rho, t=key.t, pts=pt[a])
            pub, val = {}, key
        else: e.off = off; pub, val = getattr(e, job["kind"])(g, p, r, job, out, lie, void)
        last = H("last", name, pub.get("J"), pub.get("voids"))
        for i, (n, x) in enumerate(pub.pop("made", ())): e.items[last, n] = x
        for a in out: out[a]["g"] = last
        r.update(out=out, ok=not (fail or lie or split), val=val)
        return pub | dict(g=last) | ({"all": val} if known or (fail or split) and job["kind"] == "key" else {})
    def non(e, g, p, r, job, out, lie, void):
        key, val, S = e.keys[job["kid"]][0], [], job["S"]
        for n in job["new"]:
            x = SC["draw"](g, 1280) * (p.table == "true"); a = g.integers(0, 2 ** 17, (len(S), 1280)); a[-1] = (p.k * x - a[:-1].sum(0)) % 2 ** 17
            m = g.integers(0, 2 ** 17, (3, 256)); u0 = star(x, key.s1.ravel()); u = (near(m).sum(0) + near((u0 - m.sum(0)) % 2 ** 17)) % P
            pt = share(g, "P", u, p.f, p.N + 1); val.append(dict(x=x, u0=u0, u=u, pts=pt))
            for i in out: out[i].setdefault("items", []).append(dict(u=pt[i], a=a[S.index(i)] if i in S else None))
        return dict(made=zip(job["new"], val)), val
    def kit(e, g, p, r, job, out, lie, void):
        val, S, n = [], job["S"], p.N + 1; sh = lambda X, *s: share(g, X, draw(g, X, s + SHAPE[X]), p.f, n)
        lam = draw(g, "P", (4,)); pool = dict(lam=share(g, "P", lam, p.f, n), lam2=sh("2")) if p.kind == 1 else {}
        for _ in job["new"]:
            m, E = [int(v) for v in g.integers(0, P, 3)], 0
            for i, (keep, to) in enumerate(p.tables):
                j = int(g.integers(16)); E += (j if g.integers(2 ** 47) < keep[j] else to[j]) << 4 * i
            if g.integers(2 ** 47) < p.cap: E = 2 ** 40 + E % 2 ** 29
            if p.coin != "true": E = p.lev(9.05)
            cell = (sum((v << 41) // P for v in m) + E) % 2 ** 41 >> 35; bits = (np.arange(64) == cell).astype(np.int64)
            if lie == "cells": bits[::33] ^= 1      # a false reply adds 1 to two cells, of which most arcs hold one
            pts = dict(r=share(g, "P", np.array([sum(m) % P]), p.f, n), cell=share(g, "2", bits, p.f, n))
            if p.kind == 1: pts |= dict(aP=sh("P"), a2=sh("2"), fP=sh("P", len(S)), f2=sh("2", len(S)))
            val.append(dict(r=sum(m) % P, cell=cell, E=E, pts=pts))
            for i in out: out[i].setdefault("items", []).append({x: v[i] for x, v in pts.items()})
        for i in out: out[i]["pool"] = {x: v[i] for x, v in pool.items()}
        return dict(made=list(zip(job["new"], val)) + [("pool", dict(lam=lam, pts=pool))]), val
    def block(e, g, p, job, at):
        s = p.at(*at); xi = g.integers(0, Q, (p.f + 1, s.stop - s.start)); I = ((((-xi) % 16) << p.b) + (np.minimum(xi + xi // 1023, 2 ** 23 - 1) >> (23 - p.b))).sum(0) % 2 ** (p.b + 4)
        return dict(xi=xi.sum(0) % Q, top=I >> (p.b + 4 - p.r2), pts=share(g, "q", xi.sum(0) % Q, p.f, p.N + 1), shown=all(d in e.net.bad for d in job["dealers"]))
    def blk(e, g, p, r, job, out, lie, void):
        val = [e.block(g, p, job, at) for at in job["places"]]
        for i in out: out[i]["items"] = [dict(xi=x["pts"][i]) for x in val]
        return dict(made=zip(job["new"], val), shown=[x["xi"] for x in val if x["shown"]]), val
    def att(e, g, p, r, job, out, lie, void):
        pub, val, S, fresh_ = dict(J=[], voids=[], made=[], shown=[]), [], job["S"], iter(job["new"]); tags = e.keys[job["kid"]][1]
        for i in out: out[i].update(items=[], att=[])
        for t, A in enumerate(job["atts"]):
            bl = []
            for at, old in zip(p.blocks, A["old"]):
                x = e.items[old] if old else e.block(g, p, job, at); bl.append(x)
                if not old:
                    pub["made"].append((next(fresh_), x)); pub["shown"] += [x["xi"]] * x["shown"]
                    for i in out: out[i]["items"].append(dict(xi=x["pts"][i]))
            xi, top, k = np.concatenate([x["xi"] for x in bl]), np.concatenate([x["top"] for x in bl]), len(S)
            U, Wsum = g.integers(0, 16, (p.f + 1, 1536)).sum(0), sum(r["who"][a]["W"][t] for a in S)
            d = e.net.rng.integers(0, Q - 1, (k, 1536)); d[-1] = (Wsum + (U - xi) * pow(16, -1, Q) - d[:-1].sum(0)) % Q
            s = p.r - p.r2; J = (((d // p.om).sum(0) + 2 ** (p.r - 5) + (k + 2 ** s) // 2) >> s << s) % 2 ** p.r
            w1 = (((top + (J >> s)) >> (p.r2 - 4)) + U) % 16; J = J + e.off; W = (w1 - (J >> (p.r - 4))) % 16; Wp, tg = share(g, "2", bits4(W), p.f, p.N + 1), {}
            for v in S if p.kind == 1 else ():
                z, z2 = draw(g, "q", (11,)), draw(g, "2", (52,)); K, K2 = tags[v]
                tg[v] = (share(g, "q", z, p.f, p.N + 1), share(g, "2", z2, p.f, p.N + 1), (inner(K, slots(xi.reshape(6, 256))) - z) % Q, xsum(m52(K2, elems(bits4(W)))) ^ z2)
                if len(set(job["prep"])) <= 2 * p.f: tg[v] = (*tg[v][:2], draw(e.net.rng, "q", (11,)), draw(e.net.rng, "2", (52,)))      # a tag is a product of degree 2f, so fewer than 2f + 1 preparers give a false one
            if (d == Q - 1).any() or t in void: pub["voids"].append(t + 1)
            pub["J"].append(J); val.append(dict(x=(xi + 16 * p.om * J) % Q, w1=w1, Wsum=Wsum, U=U)); pub["made"].append((("att", t + 1), val[-1]))
            for i in out: out[i]["att"].append(dict(W=Wp[i], J=J, z={v: (x[0][i], x[1][i]) for v, x in tg.items()}, tau=tg[i][2:] if i in tg else None))
        for i in out: out[i]["voids"] = tuple(pub["voids"])
        return pub, val
