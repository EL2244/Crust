"""The profile and the ideal parts for serac_ring_inputs.py: runs, set-ups, key generation and batches of the form in a ring (proofs/serac-variants-joined.md, sections 3 and 4).

Rings, rows, coin and lifts are those of moulin_variants_toy.py, at full size. Programs run on values, and their outputs are dealt as points over GR(2^62, 5), its quotients and F_q.
The values of a run follow from its set-up and its name, but for the d_j of an attempt, which are fresh up to their sum, and the key, which is the next of three.
Behind them stands a real supply on residues: pair keys, keys of groups and seeds as the set-ups make them, and one wedge deal of each preparer (_dealt_inputs_values.py).
The adversary gets the values of a run only if its keys and the messages fix all these deals, or the sum of all pieces on seeds, by a solver.
"""
from functools import lru_cache
from math import comb
from pathlib import Path

exec((Path(__file__).resolve().parent / "moulin_variants_toy.py").read_text().split("class Signer:")[0])
from _dealt_inputs_values import Wedge, World as Net
from _inputs_kit import H as HK, Party, Refused, controls, step

num = lambda v: int((v & u64(1)).astype(np.int64) @ (1 << np.arange(len(v))))
MUL = np.array([[num(mul(point(x), point(y))) for y in range(32)] for x in range(32)])
IN2, OUT2 = np.array([num(U([x >> i & 1 for i in range(3)]) @ IN) for x in range(8)]), np.array([num(point(e) @ OUT) for e in range(32)])
TR2, TH2 = np.array([tr(point(e), 1) for e in range(32)]), [num(x) for x in THETA]
ONE, C0, FIT, BETA = E5[0] * u64(pow(5, -1, 2 ** 64)), 2 ** 20 - 8191, dict(margin=16 * 196, level=0, noise=1.0, dealers="rule", lines="rule"), 196
TOP = dict(e=P, e2=P, D=q, D1=2 ** 15, D2=2 ** 36, product=2)      # the moduli of the replies in key generation
stream = lambda *x: np.random.default_rng(np.frombuffer(HK("stream", *x), np.uint32))
xor = lambda xs: np.bitwise_xor.reduce(np.array(list(xs)), axis=0)
wq = lru_cache(None)(lambda x, node, nodes: int(np.prod([(x - m) * pow(node - m, -1, q) % q for m in nodes if m != node] + [1], dtype=object)) % q)
w2 = lru_cache(None)(lambda x, node, nodes: num(weight(x, node, nodes)))
matrix, rows_of = lru_cache(None)(lambda rho: expand_a(ps, rho)), lru_cache(None)(Row)
mv = lambda rho, v: mat_vec(matrix(rho), v % q, ZETAS)
pk_of = lambda rho, t: pk_encode(rho, power2round(t)[0])
tr_of = lambda rho, t: hashlib.shake_256(pk_of(rho, t)).digest(64)
passes = lambda g: bool(g[0] <= CAPS[0] and (g[1:128] ** 2).sum() <= CAPS[1])
def on(net, rule): net.met.add(rule); return rule not in net.drop      # a rule on programs or labels, which all parties read alike
def held(d, k):
    if k not in d: raise Refused("not held")
    return d[k]
@lru_cache(None)
def ball(ct): c = sample_in_ball(ps, ct); return c, star(c, c)
def wires(W):      # four bits of each place, three places to a wire, with lanes of fill at the end
    x = np.concatenate([W, np.zeros(-len(W) % 3, np.int64)]).reshape(-1, 3)
    return np.array([IN2[((x >> i & 1) << np.arange(3)).sum(1)] for i in range(4)])
def unwire(e, n): return sum(((OUT2_[:, None] >> np.arange(3) & 1) << i).reshape(-1)[:n] for i, OUT2_ in enumerate(e))


class Key:
    def __init__(k, g, s1=None):
        k.s1 = key(g)[0] if s1 is None else s1
        k.s2, k.rho = g.integers(-4, 5, 1536), g.bytes(32); k.gam = star(k.s1, k.s1)[:128]; k.t = (mv(k.rho, k.s1) + k.s2) % q
KEYS = [Key(np.random.default_rng(i)) for i in range(3)]
WIDE = Key(np.random.default_rng(9), np.random.default_rng(9).choice([-4, -3, 3, 4], 1280))      # it fails the key test


class Prof:
    """A profile with the list of holders, and what follows from it."""
    def __init__(p, keys, **d):
        d = dict(f=1, T=3, M=len(keys), g=2, two=False, way="dealer", k=480, m0=3, pts=tuple(range(1, len(keys) + 1)), ring=False, rot=0) | FIT | d
        p.__dict__.update(d); p.keys, p.N, p.hash = dict(enumerate(keys, 1)), len(keys), HK("profile", d, keys)
        p.all, p.row, p.pos = tuple(p.keys), rows_of(p.k), [(s, n) for s in range(ST) for n in range(p.T)]
        h = max(1, p.T - p.f); p.V1, p.V2 = (HIDDEN * p.row.step ** 2 + 32 * 1183 ** 2) / h * p.noise, 1200 ** 2 / h
        p.Lo, p.Up, p.om = (p.f + 1) * 2 ** (23 - b) - (q >> b), p.f + 1 + 16, (q - 1) >> r
    def at(p, S): return tuple(p.pts[j - 1] for j in S)
    def span(p, s, n): return range(768 * s + 768 * n // p.T, 768 * s + 768 * (n + 1) // p.T)
    def openers(p, S, n): return tuple(sorted(S[(n + p.rot + i) % len(S)] for i in range(p.T // 2 + 1)))
    def makers(p, prep, n, how): return [prep[(n + i) % len(prep)] if how == "rule" else prep[-1] for i in range(1 if how == "lone" else p.f + 1)]      # faulty rules: one party in all places, or a lone dealer
    def inside(p, x, margin=None): m = p.margin if margin is None else margin; return bool(x.min() >= p.Lo + m and x.max() < q - p.Up - m)
    def cells(p, D): return (int(p.row.start(u64((D + (p.level << 56)) % 2 ** 62))) + np.arange(33)) % 64
    def admits(p, g): return g == p.g or g == 2 and p.two
    def terms(p, kind): return dict(kind=kind, holders=p.keys, g=p.g if kind == "groups" else 0, f=p.f, pts=p.pts)
    def factors(p, c, cc, fac, lane):
        return mat(np.concatenate([lanes(U(c) << u64(45)) @ THETA, np.outer(U(cc[:128] * np.r_[1, [2] * 127]) * u64(p.row.g), DUAL[0]), np.outer(fac, THETA[lane])])).reshape(-1, 5)


@lru_cache(None)
def powers(pts, f):
    out = [[point(x)] for x in pts]
    for p in out:
        while len(p) < f: p.append(mul(p[-1], p[0]))
    return np.concatenate([np.concatenate([mat(p[i]) for p in out], 1) for i in range(f)])
def ring(g, p, v, n, whole=True):
    co = g.integers(0, 2 ** 64, (len(v), p.f, 5), dtype=u64) * (u64(1) if whole else E5[0])
    return dict(zip(p.all, cutto((co.reshape(len(v), -1) @ powers(p.pts, p.f)).reshape(len(v), p.N, 5).transpose(1, 0, 2) + v, n)))
def field(g, p, v, kind):
    co, out = [g.integers(0, q if kind == "q" else 32, v.shape) for _ in range(p.f)], {}
    for j, x in zip(p.all, p.pts):
        y = 0 * v
        for c in co: y = (y + c) * x % q if kind == "q" else MUL[y ^ c, x]
        out[j] = (y + v) % q if kind == "q" else y ^ v
    return out
def key_points(g, p, k, s17=None, gam=None, whole=True):
    s17, gam = k.s1 if s17 is None else s17, k.gam if gam is None else gam
    pt = dict(s1=field(g, p, k.s1 % q, "q"), s2=field(g, p, k.s2 % q, "q"), s17=ring(g, p, np.outer(U(s17), E5[0]), 17, whole), gam=ring(g, p, np.outer(U(gam), E5[0]), 62, whole))
    return {j: {x: v[j] for x, v in pt.items()} for j in p.all}


class Engine:
    def __init__(e, net): e.net, e.runs, e.setups, e.jobs, e.keys, e.items, e.next = net, {}, {}, {}, {}, {}, 0
    def make_run(e, holders, known=False):
        name = HK("run", holders, e.net.rng.bytes(32))
        e.runs[name] = dict(holders=holders, known=known, keys={x: e.net.rng.bytes(32) for x in combinations(sorted(holders), 2)})
        e.setups[name] = dict(kind="run", holders=holders, g=2, run=name, name=name, known=known, secret=e.net.rng.bytes(32)); return name
    def make_setup(e, name, terms, run, known=False, dealt=False): e.setups.setdefault(name, terms | dict(run=run, known=known, dealt=dealt, name=name, secret=e.net.rng.bytes(32))); return name
    def key_of(e, su, G):
        """The key of the set G, with what the adversary holds of it: from a dealer, from the run, or from a maker who sends it under pads."""
        n, pair = e.net, lambda a, z: e.runs[su["run"]]["keys"][min(a, z), max(a, z)]
        if len(G) == 2 and su["kind"] != "seeds" and (su["g"] != 2 or su["run"] == su["name"]): return pair(*G)
        if su.get("dealt"):
            k = HK(su["secret"], G)
            if su["known"] or {su["holders"][j] for j in G} & n.bad: n.tell(k)
            return k
        i = sum(G) % len(G); maker, nxt = G[i], G[i - 1]; k = n.F(pair(maker, nxt), "key", su["name"], G)
        for j in set(G) - {maker, nxt}: n.cover(n.F(pair(maker, j), "send", su["name"], G, j), k)
        return k
    def view(e, name, su, p, prep, g):
        """What the view fixes of the supply of a run: the number of sharings that are dealt, how many of them it fixes, and how many sums of the drawn outputs."""
        n, run = e.net, e.runs[su["run"]]; n.tell(*[k for (a, z), k in run["keys"].items() if run["known"] or {run["holders"][a], run["holders"][z]} & n.bad])
        if su["kind"] == "seeds":
            hs = sorted(su["holders"]); x = sum(n.value(e.key_of(su, tuple(j for j in hs if j not in U)), "piece", name) for U in combinations(hs, su["f"])); got = n.reads(x); return 1, got, got
        vals = {}
        for d in prep:
            rec = tuple(j - 1 for j in prep if j != d); w = Wedge(rec, rec[:max(len(prep) - p.f - 2, 0)], g - 1)
            val = lambda B: n.value(e.key_of(su, tuple(sorted((d, *(j + 1 for j in B))))), "deal", name, d)
            n.out(w.listed(val)); vals[d] = [w.own(0, J, val) for J in w.polys]
        outs = [sum(v[c] * d ** o for d, v in vals.items()) for o in range(len(prep) - p.f) for c in range(len(vals[prep[0]]))]
        return sum(map(len, vals.values())), n.reads(*sum(vals.values(), [])), n.reads(*outs)
    def join(e, j, name, su, **job):
        x = e.jobs.setdefault(name, dict(su=su, who={}, out=None, told={}, sums={}))
        if j in x["who"]: x.update(who={}, out=None, told={}, sums={})      # the same name again
        x["who"][j] = job
    def ready(e, name):
        x = e.jobs.get(name); job = x and x["who"][min(x["who"])]
        return (x, job, e.setups[x["su"]]) if x and set(x["who"]) >= set(job["prep"]) else (None, None, None)
    def end(e, j, name):
        x = held(e.jobs, name)
        if x["out"] is None: raise Refused("no end")
        return x["ok"], x["out"][j]

    def key_first(e, name, key=None, full=False):
        """The program of section 3 on values: on seeds up to the product of the test, and on dealt values up to the sums of step 2. It gives the true replies, and what the adversary holds."""
        x, job, su = e.ready(name)
        if not x: return None
        p, n, g = job["p"], e.net, stream(su["secret"], name); k = x["key"] = key or KEYS[e.next % 3]; e.next += 1
        bad, tie = [j for j in p.all if p.keys[j] in n.bad], {}
        if su["kind"] == "seeds":
            n0, top = comb(p.N, su["f"]), 2 ** 26 - 1      # with millions of sets the known pieces stand at their largest, or their sum is drawn from the normal law of a sum of uniform pieces
            piece = lambda m: (g.integers(0, 2 ** 26, m), np.full(m, (n0 - 1) * top) if full == "largest" else np.rint(g.normal((n0 - 1) * top / 2, top * (n0 / 12) ** .5, m)).astype(np.int64) if full else g.integers(0, 2 ** 26, (n0 - 1, m)).sum(0))
            (h1, k1), (h2, k2) = piece(1280), piece(128)
            if not on(n, "positions of r'"): h2, k2 = h1[:128], k1[:128]
            x["first"], x["mask"], pub, own = h1 + k1, h2 + k2, dict(e=(k.s1 + h1 + k1) % P, e2=(k.gam + h2 + k2) % P, product=int(passes(k.gam))), dict(r=k1, r2=k2)
        else:
            Y = np.r_[(k.s1 + 4).reshape(256, 5) @ 16 ** np.arange(5), 0, 0]; who = [p.makers(p.all, i // 3, p.lines) for i in range(258)]
            Vs = g.integers(0, q, (258, len(who[0]))) if on(n, "a number for each line") else np.repeat(g.integers(0, q, (86, len(who[0]))), 3, 0)
            R = [int(g.integers(2 ** 15)), int(g.integers(2 ** 36))]
            if not on(n, "sources of the test"): R[0] = R[1] % 2 ** 15
            x.update(V=Vs, R=R, parity=g.integers(0, 2 ** 20, 258), mask=g.integers(0, 2 ** 62, 1280))
            wire = len(set(who[0])) > p.f or not on(n, "dealers send the sum")      # a sum adds its wire only among f + 1 senders; with the rule dropped, f + 1 holders add it, whoever deals
            tie = dict(D=(Y + C0 - Vs.sum(1)) % q); pub = dict(D=((Y + C0) * wire - Vs.sum(1)) % q)
            own = dict(V=(Vs * np.isin(who, bad)).sum(1))
        x["true"] = pub | tie | dict(rho=k.rho, t=k.t)
        return pub, own | dict(view=lambda: e.view(name, su, p, p.all, job["g"]))
    def key_kept(e, name):
        """Steps 3 to 6 on the replies D' that all have taken. It gives the digits under their parities, the s_i under their masks, D1, D2 and the product."""
        x, job, su = e.ready(name); p = job["p"]; sums, x["sums"] = x["sums"], {}
        if set(sums) < set(p.all) or any((v != sums[1]).any() for v in sums.values()): return None      # pads cancel on one view only
        T = x["V"].sum(1) + sums[1]; dig = (T + 8191 * ((T >> 23) + 1)) % 2 ** 20
        s17 = ((dig[:256, None] >> 4 * np.arange(5) & 15) - 4).reshape(-1); gam = star(s17, s17)[:128]; x.update(D=sums[1], s17=s17, gam=gam)
        pub = dict(D1=(int(gam[0]) + x["R"][0]) % 2 ** 15, D2=(int((gam[1:] ** 2).sum()) + x["R"][1]) % 2 ** 36, product=int(passes(gam))); x["true"] |= pub
        return pub, dict(digits=dig ^ x["parity"], s=(s17 - x["mask"]) % 2 ** 62)
    def key_last(e, name, fail=False):
        """rho and t open once all have gone on, and the end is final for these replies. A pass needs true rows and ties in all views, each in its ring, and a failed run may be spoiled, which shows its key."""
        x, job, su = e.ready(name); p, k, n = job["p"], x["key"], e.net
        if set(x["told"]) < set(p.all): return None
        views, x["told"] = x["told"], {}; told = views[min(p.all)]; same = lambda f: not any(np.any((v[f] - x["true"][f]) % TOP[f]) for v in views.values())
        s17, gam, ok = None, None, not fail and same("product")
        if su["kind"] == "seeds":
            s17, gam = (told["e"] + 4) % P - 4 - x["first"], (told["e2"] + 2 ** 15) % P - 2 ** 15 - x["mask"]; ok &= same("e") and (same("e2") or not on(n, "rows of the move"))
        else:
            s17, gam = x["s17"], x["gam"]; ok &= same("D1") and same("D2") and (not ((x["D"] - x["true"]["D"]) % q).any() or not on(n, "tie"))
        x.update(pts=key_points(stream(su["secret"], name, "points"), p, k, s17, gam), ok0=ok, ring=(k.s1 if s17 is None else s17, gam))
        return dict(rho=k.rho, t=k.t) | ({} if ok else {"spoil": k})
    def key_verdict(e, j, name, rho, t):
        x = held(e.jobs, name); held(x, "pts"); k = x["key"]; g = HK("last", name, rho, t); e.keys[HK("keyname", g)] = (k, *x["ring"])
        return x["ok0"] and (rho == k.rho and np.array_equal(t, k.t) or not on(e.net, "rows of rho and t")), g, x["pts"][j]

    def run(e, name, fail=False, lie=None, void=(), want=None):
        """The adversary lets a batch end. It may fail it or add a lie, and it gets the public values."""
        x, job, su = e.ready(name)
        if not x: return None
        p, out = job["p"], {j: dict(new=[]) for j in x["who"]}; last = HK("last", name, lie, void); seed = lambda *i: stream(su["secret"], name, *i)
        pub = getattr(e, job["kind"])(seed, p, x, job, out, lie, void, want, last) | dict(g=last)
        for j in out: out[j]["g"] = last
        x.update(out=out, ok=not fail and (lie in (None, "J") or lie in ("b1", "b2") and not on(e.net, "rows of the domain")))
        return pub | dict(view=lambda: e.view(name, su, p, job["prep"], job["g"]))
    def non(e, seed, p, x, job, out, lie, void, want, last):
        for i, name in zip(job["idx"], job["names"](last)):
            g = seed("non", i); m, sign = places(g, 1280); v, const = m * (1 - 2 * sign.astype(np.int64)), g.integers(0, 2 ** 17, 1280)
            u = star(v, e.keys[job["kid"]][1]) + (lie == "u") * 2 ** 14; pt, part = ring(g, p, lanes(U(u)) @ IN, 17), {}
            for S in [*combinations(p.all, p.T), job["S"]]:      # the shares that points give under the weights of each set
                a = g.integers(0, 2 ** 17, (len(S), 1280)); a[-1] = (v - const - a[:-1].sum(0)) % 2 ** 17; part[S] = dict(zip(S, a))
            e.items[name] = dict(x=v, u=u)
            for j in out: out[j]["new"].append(dict(u=pt[j], const=const, part={S: a[j] for S, a in part.items() if j in a}))
        return {}
    def kit(e, seed, p, x, job, out, lie, void, want, last):
        names, pub, n = job["names"](last), {}, np.arange(62, dtype=u64)[:, None]
        for at in range(0, len(names), 3):
            g, real = seed("kit", job["idx"][at]), len(names[at:at + 3])
            while True:
                rho, E = g.integers(0, 2 ** 62, 3, dtype=u64), p.row.coin(g, 3); rho[real:] = 0; cell = p.row.cell(rho, E)
                if at or not want or all(w is None or p.row.verdict(cell[l:l + 1], cutto(want[0] + rho[l:l + 1], 62))[0] == w for l, w in enumerate(want[1])): break
            val, root, iv = lifted(g, rho >> n & u64(1), u64(62) - n); iv[:, real:] = 0
            z = g.integers(0, 2 ** 64, (6, 5), dtype=u64); z -= np.outer((z @ TR) * ONE[0], E5[0])
            if not on(e.net, "blinds of its own"): z[1:3], z[4:6] = z[0], z[3]
            if lie == "b1": z[:3] += ONE * u64(21 << 56)
            if lie == "b2": z[3:] += ONE
            bits = (cell == np.arange(64, dtype=u64)[:, None]).astype(u64)
            if lie == "cells": bits[::33] ^= u64(1)
            pt = ring(g, p, np.concatenate([val @ IN, z, bits @ IN]), 62)
            if not on(e.net, "blinds of its own"):
                for j in pt: pt[j][63:65], pt[j][66:68] = pt[j][62], pt[j][65]
            small = lambda v: (v & u64(1)).astype(np.int64) @ (1 << np.arange(5))
            for l in range(3):
                name = names[at + l] if l < real else (last, "kit", job["idx"][at] + l)
                pub[name] = dict(lane=l, fac=iv[:, l] << n[:, 0], const=int(cutto(-(root[:, l] * iv[:, l] << n[:, 0]).sum(keepdims=True), 62)[0]), roots=root)
                e.items[name] = dict(rho=rho, cell=cell, lane=l)
                for j in out: out[j]["new" if l < real else "fill"] = out[j].get("new" if l < real else "fill", []) + [pub[name] | dict(name=name, rho=pt[j][:62], b1=pt[j][62 + l], b2=int(small(pt[j][65 + l])), cells=small(pt[j][68:]))]
        return dict(kits=pub)
    def core(e, xi): bits = np.minimum(xi + xi // 1023, 2 ** 23 - 1); return dict(xi=xi.sum(0) % q, top=((((-xi) % 16) << b) + (bits >> (23 - b))).sum(0) % 2 ** (b + 4) >> (b - 5))
    def blk(e, seed, p, x, job, out, lie, void, want, last, made=()):
        seen = {}
        for i, name, at in zip(job["idx"], job["names"](last), job["ats"]):
            g = seed("blk", i); e.items[name] = made[name] if name in made else e.core(g.integers(0, q, (p.f + 1, len(p.span(*at))))); pt = field(g, p, e.items[name]["xi"], "q")
            for j in out: out[j]["new"].append(dict(xi=pt[j]))
            if all(p.keys[d] in e.net.bad for d in p.makers(job["prep"], at[1], p.dealers)): seen[name] = e.items[name]["xi"]
        return dict(xi=seen)
    def att(e, seed, p, x, job, out, lie, void, want, last):
        pub, names, made, S = dict(J=[], voids=[]), iter(job["names"](last)), {}, job["S"]
        for j in out: out[j]["W"] = []
        for t, (_, blocks) in enumerate(job["plan"]):
            g = seed("att", t); raw, u, d = g.integers(0, q, (p.f + 1, 1536)), g.integers(0, 16, (p.f + 1, 1536)).sum(0), e.net.rng.integers(0, q - 1, (len(S), 1536))
            new, edge = np.concatenate([np.full(len(p.span(*a)), n is None) for n, a in zip(blocks, p.pos)]), None
            old = [np.concatenate([e.items[n][f] if n else np.zeros(len(p.span(*a)), np.int64) for n, a in zip(blocks, p.pos)]) for f in ("xi", "top")]
            for _ in range(300):      # new cores are drawn again at some places, until the case that a play waits for comes up
                c = e.core(raw); xi, top = np.where(new, c["xi"], old[0]), np.where(new, c["top"], old[1])
                d[-1] = (sum(x["who"][j]["W"][t] for j in S) + (u - xi) * pow(16, -1, q) + G2 + (p.Lo - p.Up) // 32 - d[:-1].sum(0)) % q
                J = ((d // p.om).sum(0) + len(S) // 2 + 2 >> 2 << 2) % 2 ** r + 3 * (lie == "J"); xq = (xi + 16 * p.om * J) % q; gap = np.minimum(xq - p.Lo, q - p.Up - xq)
                if want == "edge" and edge is None: edge = next(iter(np.flatnonzero((gap > 1500) & (gap < 2000))), None)
                again = new & ((gap < 5000) & (np.arange(1536) != edge) if want != "edge" or edge is not None else True)
                if not want or not again.any(): break
                raw[:, again] = g.integers(0, q, (p.f + 1, again.sum()))
            for n, a in zip(blocks, p.pos):
                if not n: made[next(names)] = dict(xi=xi[p.span(*a)], top=top[p.span(*a)])
            w1 = (((top + (J >> 2)) >> 5) + u) % 16; W = (w1 - (J >> (r - 4))) % 16; pts = [field(g, p, wires(W[p.span(*a)]), "2") for a in p.pos]
            if (d == q - 1).any() or t in void: pub["voids"].append(t)
            pub["J"].append(J); e.items[last, "att", t] = dict(xq=xq, w1=w1, W=W, false=bool(((xq + q * ((u - xq) % 16)) // q != w1).any()))
            for j in out: out[j]["W"].append([v[j] for v in pts])
        for j in out: out[j].update(J=pub["J"], voids=tuple(pub["voids"]))
        return pub | e.blk(seed, p, x, job, out, lie, void, want, last, made)
