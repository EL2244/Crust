"""Parties for outside_serac_inputs.py: helpers, holders, a dealer and a publisher that take messages and make the tests of Tables A to D in proofs/outside-serac.md.

Fields, streams and bundles are those of outside_serac_toy.py, at full size. The engine, its set-up and key generation are one ideal part, which draws from the set-up and the name.
A field that ends in ? is a copy that a party drops while it keeps the rule which forms the value. A corrupt party runs the same code with no test, and plays read its state.
"""
from itertools import combinations
from pathlib import Path

exec((Path(__file__).resolve().parent / "outside_serac_toy.py").read_text().split("class World:")[0])
from _inputs_kit import H, Net, Party, Refused, controls, step

KEYS = [new_key() for _ in range(3)]
FIT = dict(extra=1, short=0, margin=16 * BETA, noise=1.0)      # makers beside h, senders left out, margin of the window, share of the variance
ENROL = dict(s1=("q", (5, 256), 0), Gam=("P", (128,), 0), K=("q", (256, 11), 0), lam=("P", (4,), 0), lam2=("2", (52,), 0), sig=("q", (256, 11), 1), lamGam=("P", (128, 4), 1))
draw = lambda g, kind, shape: g.integers(0, MOD.get(kind, 32), shape)
mac = lambda key, *x: np.frombuffer(H(key, *x), np.uint8).astype(np.int64)
matrix = lru_cache(maxsize=None)(expand_a)
tr_of = lambda rho, t: hashlib.shake_256(pk_encode(rho, power2round(t)[0])).digest(64)
mu_of = lambda rho, t, mp_: hashlib.shake_256(tr_of(rho, t) + mp_).digest(64)
formatted = lambda ctx, msg: bytes([0, len(ctx) % 256]) + ctx + msg
filed = lambda r: H("record", r["kid"], r["rho"], r["t"], r["run"], r["prof"])
ordered = lambda S: list(S) == sorted(S, key=lambda j: j if isinstance(j, int) else 99)
def on(net, rule): net.met.add(rule); return rule not in net.drop      # a rule on labels or programs, which all parties read alike
def held(d, k):
    if k not in d: raise Refused("not held")
    return d[k]


class Prof:
    """A profile with both lists, and what follows from it."""
    def __init__(p, **d):
        p.__dict__.update(FIT | d); p.hash, p.lists = H("profile", FIT | d), H("lists", p.helpers, p.holders)
        p.M, p.N, p.E, b = len(p.helpers), len(p.holders), np.array(p.E), 18
        s = p.k * Q / 2 ** 17; p.L = 2 ** 17 / (9 * s); p.V1, p.g, p.om = (1.7 * s ** 2 + 32 * 1183 ** 2) * p.noise, 330 * 2 ** 16 // p.k, (Q - 1) >> p.r
        p.level = int(np.ceil(9.05 * 843 / (3 * s) / p.L * 2 ** 41)); p.tables, p.cap = TABLES[p.k]
        pos, minus, kap = np.maximum(p.E, 0).sum(1), np.maximum(-p.E, 0).sum(1), 2 ** (23 - b)
        line = lambda v: np.tile(v, 1536 // len(v)).reshape(6, 256)
        p.lo0, p.hi0 = line(pos * kap + minus - Q // 2 ** b), Q - line(pos + minus * kap + 16)
        p.b, p.kap, p.wide, p.A, p.rows = b, p.M - 2 * p.h, p.M - p.h, tuple(range(1, p.M + 1)), 6 // p.nb
        p.all = {("a", a + 1): k for a, k in enumerate(p.helpers)} | {("j", j): k for j, k in enumerate(p.holders)}
    def inside(p, ps, margin=None): m = p.margin if margin is None else margin; return ps.shape == (6, 256) and bool(((ps >= p.lo0 + m) & (ps < p.hi0 - m)).all())
    def arc(p, n, at): return tuple(1 + (at + i) % p.M for i in range(n))
    def senders(p, name, n=1): return p.arc(p.h + n - p.short * (name[1:2] == ("kits",)), H(name)[0]), p.arc(2 * p.h + n, H(name)[1])
    def makers(p, nonce): return p.arc(p.h + p.extra, nonce[2])
    def bundle(p, kit): return (kit[0], "kits", (kit[2] - 1) // p.kap), (kit[2] - 1) % p.kap
    def cells(p, D): return (np.arange(64) + (-((D << 41) + p.level * P) // (P << 35))) % 64 < 33
    def number(p, c, u, gam, r): cc = star(c, c); return (c @ u + mp((p.g * np.append(49, 2 * cc[1:128]) % P)[:, None], gam.reshape(128, -1)).sum(0) + r) % P
    def forms(p, c, t, ps, D, tau, sig, K, lu, lg, lr, lam, lam2, lc, a):
        return [(tau + ntt(c) @ sig - inner(K, slots(ps + 16 * mul(c, t))) - a[0]) % Q, (p.number(c, lu, lg, lr) - mp(D, lam) - a[1]) % P, lam2 ^ plus("2", list(lc[p.cells(D)])) ^ a[2]]


FIELDS = {"kid", "setup", "kind", "count", "S", "salts", "plan"}
def program(s, p, req, rid):
    """New items, and attempts with their nonce, blocks and makers, read from the request and the profile."""
    if not FIELDS <= req.keys() <= FIELDS | {"index", "makers"} or req["kind"] not in ("non", "kit", "att"): raise Refused("fields")
    plan = req["plan"]; old = [n for x in plan for n in x if n]
    count = req["count"] if req["kind"] != "att" else sum(n is None for x in plan for n in x)
    if any(len(x) != 1 + p.nb or not x[0] for x in plan) or (plan and req["kind"] != "att") or len(req["salts"]) != p.M + len(req["S"]): raise Refused("fields")
    s.need(item_once=len(set(old)) == len(old))
    idx = req["index"] if "index" in req and not s.keeps("form indices") else range(1, count + 1)
    new = [(rid, req["kind"] if req["kind"] != "att" else "blk", i) for i in idx]; it, atts = iter(new), []
    for i, x in enumerate(plan):
        R = req["makers"] if "makers" in req and not s.keeps("form makers") else p.makers(x[0])
        atts.append(dict(name=(rid, "att", i + 1), nonce=x[0], blocks=[n or next(it) for n in x[1:]], old=x[1:], R=tuple(R)))
    return new, old, atts
def label(net, name, vec, place=None):
    return ("hand", name[0], name[1:] if on(net, "label item") or name[1] == "att" else 0, vec if on(net, "label vector") else 0, place if on(net, "label place") else None)
def enrolled(net, kid, S, vec): return ("enrol", kid if on(net, "label kid") else 0, H(S) if on(net, "label S") else 0, vec)
def oracle(net, kind, shape, use, kid, al, a, *x): return raw(kind, shape, "G", use, kid, al, a if on(net, "maker in G") else 0, *x)
def commit(net, kid, al, a, e): return oracle(net, "b", (64,), "commit", kid, al, a, e).astype(np.uint8).tobytes()
def wrap(net, p, kid, al, a, n, tk): return oracle(net, "2", (n, 52), "wrap", kid, al, a, *tk[:1 + on(net, "wrap on both")])
def cover(net, kid, al, a, tk): return oracle(net, "q", (5, 256), "V", kid, al, a, *tk[:2 + on(net, "third token")])
def token_label(net, al): return ("hand", al[0], al[1:] if on(net, "token name") else 0, "token")
def verdict(net, key, rid, voids, mine, a, j): return mac(key, "verdict", rid, voids if on(net, "mac voids") else 0, H(mine) if on(net, "mac commitments") else 0, a, j)
def keymac(net, key, r, a, j): return mac(key, "key", r["kid"], r["run"], (r["rho"], r["t"]) if on(net, "mac values") else 0, r["prof"] if on(net, "mac profile") else 0, a, j)


class Engine:
    """Ideal set-ups, key generations and batches. A run goes on when all helpers of the set-up have joined one name. Its values are a function of set-up and name."""
    def __init__(e, net): e.net, e.setups, e.keys, e.items, e.runs, e.next, e.factors = net, {}, {}, {}, {}, 0, None
    def setup(e, p, run, known=False):
        name = H("setup", p.lists, run, e.net.rng.bytes(32))
        e.setups[name] = dict(run=run, known=known, secret=e.net.rng.bytes(32), M=p.M, seeds={U: e.net.rng.bytes(32) for U in combinations(p.A, p.h)})
        return name
    def share(e, g, p, kind, v):
        co, out = [draw(g, kind, v.shape) for _ in range(p.h)], {}
        for a in range(1, p.M + 2):      # one more point, for a stranger
            y = np.zeros_like(v)
            for c in co: y = (y * a + c) % MOD[kind] if kind in MOD else MUL[y, a] ^ c
            out[a] = np.array([(x + (a + s) * z) % MOD[kind] if kind in MOD else x ^ MUL[z, a ^ at_slot(kind, s)] for s, (x, z) in enumerate(zip(v, y))])
        return out
    def points(e, g, p, key): return {"s1": e.share(g, p, "q", key.s1[None] % Q), "Gam": e.share(g, p, "P", key.gam[None, :128] % P)}
    def join(e, a, name, su, **job):
        r = e.runs.setdefault(name, dict(su=su, who={}, out=None))
        if a in r["who"]: r.update(who={}, out=None)      # the same name again
        r["who"][a] = job
    def end(e, a, name):
        r = held(e.runs, name)
        if r["out"] is None: raise Refused("no end")
        return r["ok"], r["out"][a]
    def run(e, name, fail=False, lie=None, void=()):
        """The adversary lets the run end. It may fail it or add a lie, and it gets the public values, and all values on a set-up that it knows or from a spoiled key generation."""
        r = e.runs.get(name)
        if not r or len(r["who"]) < e.setups[r["su"]]["M"]: return None
        su, job = e.setups[r["su"]], r["who"][max(r["who"])]; g, p = stream(su["secret"], name), job["p"]
        out, pub, val = {a: {} for a in r["who"]}, {}, {}
        if "key" in job:
            key = KEYS[e.next % 3]; e.next += 1; pt = e.points(g, p, key); e.keys[H("keyname", name), r["su"]] = key
            for a in out: out[a] = dict(g=name, rho=key.rho, t=key.t, pts={x: v[a] for x, v in pt.items()})
            pub, val = dict(kid=H("keyname", name), rho=key.rho, t=key.t), key
        else: pub, val = getattr(e, job["kind"])(g, p, r, job, out, lie, void)
        r.update(out=out, ok=not fail and not lie, val=val)
        return pub | ({"all": val} if su["known"] or fail and "key" in job else {})
    def non(e, g, p, r, job, out, lie, void):
        key, n0, val = e.keys[job["kid"], r["su"]] if (job["kid"], r["su"]) in e.keys else next(k for (i, _), k in e.keys.items() if i == job["kid"]), comb(p.M, p.h), []
        near = lambda v: (P >> 17) * v + (v + 2 ** 16 >> 17)
        for n in job["new"]:
            R = p.makers(n); x = SC["draw"](g, 1280); a = g.integers(0, 2 ** 17, (len(R), 1280)); a[-1] = (p.k * x - a[:-1].sum(0)) % 2 ** 17
            m = g.integers(0, 2 ** 17, (n0, 256)); u = (near(m).sum(0) + near((star(x, key.s1.ravel()) - m.sum(0)) % 2 ** 17)) % P
            pt = e.share(g, p, "P", bundles(u, p.kap)); val.append(dict(x=x, u=u)); e.items[n] = val[-1]
            for i in out: out[i].setdefault("items", []).append(dict(u=pt[i], a=a[R.index(i)] if i in R else None))
        return {}, val
    def kit(e, g, p, r, job, out, lie, void):
        val = []
        for at in range(0, len(job["new"]), p.kap):
            rr, cell = [], []
            for _ in range(p.kap):
                m, E = [int(v) for v in g.integers(0, P, comb(p.M, p.h))], 0
                for i, (keep, to) in enumerate(p.tables):
                    j = int(g.integers(16)); E += (j if g.integers(2 ** 47) < keep[j] else to[j]) << 4 * i
                if g.integers(2 ** 47) < p.cap: E = 2 ** 40 + E % 2 ** 29
                rr.append(sum(m) % P); cell.append((sum((v << 41) // P for v in m) + E) % 2 ** 41 >> 35)
            bits = (np.arange(64) == np.array(cell)[:, None]).astype(np.int64)
            if lie == "cells": bits[:, ::33] ^= 1      # a false reply adds 1 to two cells, of which most arcs hold one
            pts = dict(r=e.share(g, p, "P", np.array(rr)[:, None]), cell=e.share(g, p, "2", bits))
            if on(e.net, "one kit for a factor") or not e.factors: e.factors = {X: e.share(g, p, X, draw(g, X, (p.kap, p.h + p.extra, *((2, 4) if X == "P" else SHAPE[X])))) for X in "qP2"}
            for X in "qP2": pts["a" + X], pts["f" + X] = e.share(g, p, X, draw(g, X, (p.kap, *SHAPE[X]))) if on(e.net, "screens") else {i: np.zeros((p.kap, *SHAPE[X]), np.int64) for i in out}, e.factors[X]
            for s, n in enumerate(job["new"][at:at + p.kap]): val.append(dict(r=rr[s], cell=cell[s])); e.items[n] = val[-1]
            for i in out: out[i].setdefault("items", []).append({x: v[i] for x, v in pts.items()})
        return {}, val
    def att(e, g, p, r, job, out, lie, void):
        pub, val, n = dict(J=[], voids=[]), [], 1536 // p.nb // len(p.E); lines = lambda v: v.T.reshape(-1, 256)
        for i in out: out[i].update(blocks=[], W=[])
        for t, A in enumerate(job["atts"]):
            bl = []
            for name, old in zip(A["blocks"], A["old"]):
                if not old:
                    xi = g.integers(0, Q, (p.E.shape[1], n)); I = p.E @ ((((-xi) % 16) << p.b) + (np.minimum(xi + xi // 1023, 2 ** 23 - 1) >> (23 - p.b))) % 2 ** (p.b + 4)
                    xi = lines(p.E @ xi % Q); one, two = e.share(g, p, "q", xi[None]), e.share(g, p, "q", bundles(xi.ravel(), p.wide))
                    e.items[name] = dict(xi=xi, top=lines(I >> (p.b + 4 - p.r2)))
                    for i in out: out[i]["blocks"].append(dict(name=name, one=one[i][0], two=two[i]))
                bl.append(e.items[name])
            xi, top, k = np.concatenate([x["xi"] for x in bl]), np.concatenate([x["top"] for x in bl]), len(A["R"])
            U, Wsum = g.integers(0, 16, (k, 6, 256)).sum(0), sum(r["who"][a]["W"][t] for a in A["R"])
            d = e.net.rng.integers(0, Q - 1, (k, 6, 256)); d[-1] = (Wsum + (U - xi) * pow(16, -1, Q) - d[:-1].sum(0)) % Q
            s = p.r - p.r2; J = (((d // p.om).sum(0) + 2 ** (p.r - 5) + (k + 2 ** s) // 2) >> s << s) % 2 ** p.r
            w1 = (((top + (J >> s)) >> (p.r2 - 4)) + U) % 16; W = (w1 - (J >> (p.r - 4))) % 16; Wp = e.share(g, p, "2", (W[None] >> np.arange(4)[:, None, None] & 1)[None])
            if (d == Q - 1).any() or t in void: pub["voids"].append(t + 1)
            pub["J"].append(J); val.append(dict(xi=xi, w1=w1)); e.items[A["name"]] = dict(x=(xi + 16 * p.om * J) % Q, w1=w1)
            for i in out: out[i]["W"].append(Wp[i][0])
        for i in out: out[i].update(J=pub["J"], voids=tuple(pub["voids"]))
        return pub, val


class Node(Party):
    """Lists, profiles and the run for pair keys. Words of the caller are plain methods, and steps take messages."""
    def __init__(s, net, name, corrupt=False, keys=None):
        super().__init__(net, name, corrupt); (s.dk, s.ek), (s.sk, s.vk) = keys or (net.pair("kem"), net.pair("sig"))
        s.key, s.profs, s.runs, s.open_run = (s.ek, s.vk), {}, {}, None; s.restart()
    def take_list(s, p, me):
        try: s.need(distinct_keys=len({k[0] for k in p.all.values()}) == p.M + p.N, distinct_links=len({k[1] for k in p.all.values()}) == p.M + p.N, fit_T=1 <= p.T <= p.N, fit_makers=p.extra == 1, fit_senders=p.short == 0, fit_window=p.margin == 16 * BETA, fit_noise=p.noise == 1)
        except Refused as e: return s.net.refused.append((s.name, "take list", e.args[0]))
        assert p.all[me] == s.key; s.profs[p.hash] = (p, me)
    @step("prof")
    def run_salt(s, prof): s.open_run = dict(p=held(s.profs, prof), salt=s.fresh()); return s.open_run["salt"]
    @step("salts", "keys?")
    def run_name(s, salts, keys=None):
        r = s.open_run; p, me = r["p"]; s.need(run_salt=salts.get(me) == r.pop("salt", 0))
        peers = keys if keys and not s.keeps("peer keys") else p.all
        r["name"] = H("run", p.lists, salts); r["out"] = {v: s.net.encaps(k[0], s.fresh()) for v, k in peers.items() if v != me}
        return {v: x[0] for v, x in r["out"].items()}
    @step("cts")
    def run_keys(s, cts):
        r = s.open_run; me = r["p"][1]
        r["keys"] = {v: H("pair", r["name"], sorted((me, v)), *[x for _, x in sorted([(me, ss), (v, s.net.decaps(s.dk, held(cts, v)))])]) for v, (_, ss) in r.pop("out").items()}
        return {v: mac(k, "echo", r["name"], me, v) for v, k in r["keys"].items()}
    @step("macs")
    def run_store(s, macs):
        r, s.open_run = s.open_run, None; p, me = r["p"]
        s.need(echo=lambda: all(same(held(macs, v), mac(k, "echo", r["name"], v, me)) for v, k in r["keys"].items()))
        s.runs[r["name"]] = dict(lists=p.lists, keys=r["keys"], me=me); return r["name"]
    def layer(s, kid, run, v):
        r = held(s.runs, run); return H("layer", b"" if s.corrupt and v == r["me"] else held(r["keys"], v), kid if on(s.net, "layer kid") else 0, run, sorted((r["me"], v)))
    def pad(s, kid, run, group, kind, shape, *lab):
        role, u = s.runs[run]["me"]
        return plus(kind, [np.zeros(shape, np.int64)] + [(lambda x: x if u < v else neg(kind, x))(raw(kind, shape, "F", s.layer(kid, run, (role, v)), "pad", *lab, kind, min(u, v), max(u, v))) for v in set(group) - {u}])


class Helper(Node):
    def restart(s): s.salt_, s.pending, s.mem, s.open_run, s.joined = None, {}, {}, None, set()      # the store keeps profiles, runs, set-ups and keys
    def __init__(s, *a, **k): super().__init__(*a, **k); s.setups, s.admitted, s.dealers, s.keys, s.kept = {}, set(), set(), {}, {}
    @step("setup", "prof")
    def take_setup(s, setup, prof):
        p, me = held(s.profs, prof); su = held(s.net.eng.setups, setup)
        s.need(setup_run=lambda: held(s.runs, su["run"])["lists"] == p.lists)
        s.setups[setup] = dict(run=su["run"], origin="dealt" if su["known"] else "joint", seeds={U: k for U, k in su["seeds"].items() if me[1] not in U}); return True
    def locks(s, p, a, kid, setup):
        out = {}
        for x, kd, sh, n in (("K", "q", (256, 11), 1), ("lam", "P", (4,), p.kap), ("lam2", "2", (52,), p.kap)):
            out[x] = np.array([plus(kd, [times(kd, weights(kd, (at_slot(kd, t), *U), a)[0], raw(kd, sh, "F", k, "lock", kid, U, x)) for U, k in s.setups[setup]["seeds"].items()]) for t in range(n)])
        return out
    def store(s, kid, prof, setup, rho, t, pts, origin):
        p, me = s.profs[prof]; s.need(stored_kid=kid not in s.keys)
        s.keys[kid] = dict(kid=kid, prof=prof, setup=setup, run=s.setups[setup]["run"], rho=rho, t=t, pts=pts | s.locks(p, me[1], kid, setup), own=s.fresh(), origin=origin); return kid
    @step("prof")
    def key_salt(s, prof): held(s.profs, prof); s.salt_ = (prof, s.fresh()); return s.salt_[1]
    @step("setup", "salts")
    def key_join(s, setup, salts):
        prof, salt = s.salt_ or (None, None); s.salt_ = None; p, me = held(s.profs, prof); su = held(s.setups, setup)
        s.need(admitted=setup in s.admitted, setup_run=s.runs[su["run"]]["lists"] == p.lists, helper_salt=salts[me[1] - 1] == salt)
        name = H("keygen", prof if on(s.net, "profile in the name") else 0, setup, salts)
        s.pending[name] = (prof, setup); s.net.eng.join(me[1], name, setup, p=p, key=True); return name
    @step("name", "kid?")
    def key_end(s, name, kid=None):
        prof, setup = held(s.pending, name); ok, out = s.net.eng.end(s.profs[prof][1][1], name); del s.pending[name]; s.need(key_pass=ok)
        return s.store(kid if kid and s.corrupt else H("keyname", out["g"]), prof, setup, out["rho"], out["t"], out["pts"], "generated")
    @step("link", "salt", "rho", "t", "prof", "setup", "pts", "kid?", "dealer?")
    def take_deal(s, link, salt, rho, t, prof, setup, pts, kid=None, dealer=None):
        """link is the authentic key of the dealer at the other end of the private link, which the link gives and no sender can choose."""
        p, me = held(s.profs, prof); su = held(s.setups, setup); link = dealer if dealer and not s.keeps("dealer from the link") else link
        s.need(named_dealer=(prof, link) in s.dealers, admitted=setup in s.admitted, setup_run=s.runs[su["run"]]["lists"] == p.lists)
        return s.store(kid if kid and not s.keeps("form kid") else H("dealt", link, salt, prof, setup, rho, t), prof, setup, rho, t, pts, link)
    @step("kid")
    def key_macs(s, kid): r = held(s.keys, kid); p, me = s.profs[r["prof"]]; return {j: keymac(s.net, s.layer(kid, r["run"], ("j", j)), r, me[1], j) for j in range(p.N)}
    @step("kid")
    def report(s, kid):
        r = held(s.keys, kid); x = (filed(r), tr_of(r["rho"], r["t"]), (r["origin"], s.setups[r["setup"]]["origin"] if s.keeps("origin of the setup") else "joint")); return x, s.net.sign(s.sk, "report", *x)
    def end(s, j): return j if isinstance(j, tuple) else ("j", j)
    def signers(s, p, S, at): s.need(**{at + "_size": len(S) == p.T, at + "_distinct": len(set(S)) == len(S), at + "_holders": all(j in range(p.N) for j in S), "order_of_S": ordered(S)})
    def rs(s, r, j, kind, shape, lab): return raw(kind, shape, "F", s.layer(r["kid"], r["run"], s.end(j)), *lab, kind, s.runs[r["run"]]["me"][1], j)
    def row(s, r, S, kind, pts, lab):
        a = s.runs[r["run"]]["me"][1]; sl = tuple(at_slot(kind, t) for t in range(len(pts)))
        return plus(kind, [times(kind, l, v) for l, v in zip(weights(kind, sl, a), pts)] + [neg(kind, s.rs(r, j, kind, pts[0].shape, lab)) for j in S])
    @step("kid", "S", "setup?", "run?")
    def enrol(s, kid, S, setup=None, run=None):
        r = held(s.keys, kid); p, (_, a) = s.profs[r["prof"]]; s.signers(p, S, "enrol"); pt = {x: v[:1] for x, v in r["pts"].items()}
        if (setup or run) and not s.keeps("one setup"): pt, r = pt | ({x: v[:1] for x, v in s.locks(p, a, kid, setup).items()} if setup else {}), r | dict(run=run or r["run"])
        pt["sig"], pt["lamGam"] = slotwise(pt["K"][0], slots(16 * intt(mat(matrix(r["rho"]), ntt(pt["s1"][0])))))[None], mp(pt["lam"], pt["Gam"][0][:, None])[None]
        return {x: s.row(r, S, kd, pt[x], enrolled(s.net, kid, S, x)) for x, (kd, _, i) in ENROL.items() if a in p.senders(S)[i] or s.corrupt}
    @step("kid")
    def salt(s, kid): held(s.keys, kid); s.salt_ = (kid, s.fresh(64)); return s.salt_[1]
    @step("req")
    def request(s, req):
        kid, salt = s.salt_ or (None, None); r = held(s.keys, req.get("kid")); p, (_, a) = s.profs[r["prof"]]; rid = H("name", req); new, old, atts = program(s, p, req, rid)
        s.need(request_kid=req["kid"] == kid, helper_salt=req["salts"][a - 1] == salt, batch_setup=req["setup"] == r["setup"]); s.signers(p, req["S"], "batch"); held(s.setups, req["setup"])
        s.salt_, s.pending[rid] = None if s.keeps("helper forgets salt") else s.salt_, dict(r=r, S=req["S"], setup=req["setup"], kind=req["kind"], new=new, old=old, atts=atts); return rid
    def same_kid(s, x, r):
        if not s.corrupt and x["kid"] != r["kid"]: raise Refused("kid of an item")
    @step("rid", "tag")
    def join(s, rid, tag):
        b = held(s.pending, rid); r, S = b["r"], b["S"]; p, (_, a) = s.profs[r["prof"]]
        s.need(join_once=rid not in s.joined, vouch=lambda: same(tag, plus("b", [mac(s.layer(r["kid"], r["run"], s.end(j)), "vouch", rid, j, a) for j in S])))
        b["y"], W = {}, {}
        for t, A in enumerate(b["atts"]):
            for at, n in enumerate(A["old"]):
                if n: x = held(s.mem, n); s.same_kid(x, r); s.need(helper_S=x["S"] == S, helper_places=held(x, "at") == at)
            if a in A["R"]:
                s.need(held_nonce=A["nonce"] in s.mem); x = s.mem.get(A["nonce"]) or dict(kid=r["kid"], S=S, a=np.zeros(1280)); held(x, "a"); s.same_kid(x, r); s.need(helper_S=x["S"] == S)
                g = stream(s.fresh(48), r["own"], rid, t); quiet = s.corrupt and s.net.quiet
                b["y"][t] = np.rint(Q * x["a"] / 2 ** 17 + g.normal(0, p.V1 ** .5 * (not quiet), 1280)).astype(np.int64).reshape(5, 256) % Q
                W[t] = intt(mat(matrix(r["rho"]), ntt(b["y"][t]))) + np.rint(g.normal(0, 1200, (6, 256))).astype(np.int64)
        s.joined.add(rid); s.net.eng.join(a, rid, b["setup"], p=p, kid=r["kid"], kind=b["kind"], new=b["new"], atts=b["atts"], W=W); return True
    @step("rid")
    def hand(s, rid):
        b = held(s.pending, rid); r, S, n = b["r"], b["S"], s.net; p, (_, a) = s.profs[r["prof"]]; ok, out = n.eng.end(a, rid); del s.pending[rid]
        if not ok and s.keeps("own pass"):
            for x in b["old"]: s.mem.pop(x, None)
            raise Refused("own pass")
        rows, cms, pt, kid = [], [], r["pts"], r["kid"]
        def give(name, vec, kind, pts, A, place=None):
            if a in A: rows.append((name, vec, place, s.row(r, S, kind, pts, label(n, name, vec, place))))
        if b["kind"] == "non":
            for name, x in zip(b["new"], out["items"]):
                R, Pn = p.senders(name, p.kap); give(name, "u", "P", x["u"], R); give(name, "lam u", "P", mp(pt["lam"][:, None], x["u"][:, :, None]), Pn)
                if x["a"] is not None: s.mem[name] = dict(kid=kid, S=S, a=x["a"])
        if b["kind"] == "kit":
            for name, x in zip(b["new"][::p.kap], out["items"]):
                name = p.bundle(name)[0]; R, Pn = p.senders(name, p.kap)
                give(name, "r", "P", x["r"], R); give(name, "lam r", "P", mp(pt["lam"], x["r"]), Pn); give(name, "cells", "2", MUL[pt["lam2"][:, None, :], x["cell"][:, :, None]], Pn)
                for X in "qP2":
                    give(name, "a", X, x["a" + X], R); fa = np.array([circ(X, f, v) for f, v in zip(x["f" + X], x["a" + X])])
                    for i in range(fa.shape[1]): give(name, "f", X, x["f" + X][:, i], R, i); give(name, "f a", X, fa[:, i], Pn, i)
        fresh_ = iter(out.get("blocks", ()))
        for t, A in enumerate(b["atts"]):
            al, R, one = A["name"], A["R"], []
            for at, (name, old) in enumerate(zip(A["blocks"], A["old"])):
                if not old: x = next(fresh_); give(name, "xi", "q", x["two"], p.A); s.mem[name] = dict(kid=kid, S=S, at=at, one=x["one"])
                one.append(s.mem[name]["one"])
            if t + 1 in out["voids"]: continue
            xp = (np.concatenate(one) + 16 * p.om * out["J"][t]) % Q; give(al, "tau", "q", inner(pt["K"][0], slots(xp))[None], p.senders(al)[1])
            if a not in R: continue
            e = plus("b", [s.rs(r, j, "b", (32,), ("hand", *al, "seed", R.index(a))) for j in S]); tk = [plus(X, [s.rs(r, j, X, (TOK[X],), token_label(n, al)) for j in S]) for X in "qP2"]
            Lq, L2 = weights("q", R)[R.index(a)], weights("2", R)[R.index(a)]; cms.append(commit(n, kid, al, a, e))
            pad = lambda kd, sh, v: s.pad(kid, r["run"], R, kd, sh, "hand", *al, v)
            rows.append((al, "top", a, ((MUL[out["W"][t], L2] & 1) << np.arange(4)[:, None, None]).sum(0) ^ pad("n", (6, 256), "W") ^ oracle(n, "n", (6, 256), "top", kid, al, a, e)))
            rows.append((al, "V", a, ((Lq * xp - 16 * intt(mat(matrix(r["rho"]), ntt(b["y"][t]))))[:5] + pad("q", (5, 256), "V") - cover(n, kid, al, a, tk)) % Q))
            rows.append((al, "wrap", a, on(n, "wraps") * (wrap(n, p, kid, al, a, len(R), tk) ^ plus("2", [s.rs(r, j, "2", (len(R), 52), ("hand", *al, "wrap")) for j in S]))))
            if s.corrupt: s.kept[al] = dict(e=e, tk=tk, y=b["y"][t], xp=xp)
        if s.corrupt: s.kept[rid] = out
        voids = out.get("voids", ())
        return dict(rows=rows, cms=cms, voids=voids, macs={j: verdict(n, s.layer(kid, r["run"], s.end(j)), rid, voids, cms, a, j) for j in S})


class Dealer(Party):
    """It takes profile and set-up from its caller. Each call deals a key, and it keeps the last key and name, for World and the plays to read."""
    def __init__(s, net, p, setup, corrupt=False): super().__init__(net, "dealer", corrupt); s.p, s.setup, (s.sk, s.vk) = p, setup, net.pair("sig")
    @step("places?")
    def deal(s, places=None):
        e = s.net.eng; key = s.key = KEYS[e.next % 3]; e.next += 1; salt = s.fresh(64); pt = e.points(stream(s.fresh()), s.p, key)
        s.kid = H("dealt", s.vk, salt, s.p.hash, s.setup, key.rho, key.t); e.keys[s.kid, s.setup] = key
        return {a: dict(link=s.vk, salt=salt, rho=key.rho, t=key.t, prof=s.p.hash, setup=s.setup, pts={x: v[a] for x, v in pt.items()}) for a in (places if places and not s.keeps("dealer list") else s.p.A)}


class Publisher(Party):
    """It takes the profile with both lists and the origin from its caller."""
    def __init__(s, net, p, origin): super().__init__(net, "publisher"); s.p, s.origin = p, origin
    @step("kid", "rho", "t", "run", "reports", "lists?")
    def publish(s, kid, rho, t, run, reports, lists=None):
        p = s.net.profs[lists] if lists and not s.keeps("report lists") else s.p; x = (filed(dict(kid=kid, rho=rho, t=t, run=run, prof=p.hash)), tr_of(rho, t))
        good = {v for v, (y, sig) in reports.items() if v in p.all and s.net.valid(p.all[v][1], sig, "report", *y)}
        s.need(distinct_links=len({k[1] for k in p.all.values()}) == p.M + p.N, all_holders=all(("j", j) in good for j in range(p.N)), all_helpers=all(("a", a) in good for a in p.A), report_hash=all(tuple(reports[v][0][:2]) == x for v in good),
               report_origin=all(reports[v][0][2] == s.origin for v in good if v[0] == "a"))
        return True


class Holder(Node):
    def restart(s):      # the store keeps profiles, runs and records
        keep = {} if not hasattr(s, "snap") or s.keeps("drop at restart") else {n: dict(x, st=("free",)) for n, x in s.snap.items()}
        s.salt_, s.live, s.items, s.att, s.cache, s.open_run, s.old, s.vouched = None, {}, keep, {}, {}, None, getattr(s, "old", {}), set()
    def __init__(s, *a, **k): super().__init__(*a, **k); s.recs, s.approved, s.snap = {}, set(), {}
    def name_of(s, r): return filed(r) if s.keeps("record hash") or s.corrupt else r["kid"]
    def approve(s, r, S, ctx, msg): s.approved.add((s.name_of(r), tuple(S), ctx, msg))
    @step("kid", "rho", "t", "run", "prof", "tag", "helpers?")
    def store(s, kid, rho, t, run, prof, tag, helpers=None):
        p, (_, j) = held(s.profs, prof); r = dict(kid=kid, rho=rho, t=t, run=run, prof=prof); A = helpers if helpers is not None and not s.keeps("key macs") else p.A
        s.need(record_run=held(s.runs, run)["lists"] == p.lists); j = s.runs[run]["me"][1]
        if not s.corrupt and not same(tag, plus("b", [np.zeros(32, np.int64)] + [keymac(s.net, s.layer(kid, run, ("a", a)), r, a, j) for a in A])): raise Refused("key macs")
        s.need(stored_record=all((x["kid"], x["run"]) != (kid, run) for x in s.recs.values()))
        if filed(s.recs.setdefault(s.name_of(r), r)) != filed(r): raise Refused("filed")      # a store replaces nothing
        return s.name_of(r)
    @step("rec")
    def report(s, rec): r = held(s.recs, rec); x = (filed(r), tr_of(r["rho"], r["t"]), None); return x, s.net.sign(s.sk, "report", *x)
    def rs(s, r, a, kind, shape, lab): return raw(kind, shape, "F", s.layer(r["kid"], r["run"], ("a", a)), *lab, kind, a, s.runs[r["run"]]["me"][1])
    def mine(s, r, kind, shape, A, lab, at=0): return plus(kind, [times(kind, l, s.rs(r, a, kind, shape, lab)) for l, a in zip(weights(kind, tuple(A), at_slot(kind, at)), A)])
    def spread(s, r, kind, size, rest, A, lab, n): return flat(np.array([s.mine(r, kind, (-(-size // n), *rest), A, lab, t) for t in range(n)]), size)
    def own(s, r, S, x):
        kd, sh, i = ENROL[x]; k = (filed(r), S, x)
        if k not in s.cache: s.cache[k] = s.mine(r, kd, sh, s.profs[r["prof"]][0].senders(S)[i], enrolled(s.net, r["kid"], S, x))
        return s.cache[k]
    def close(s, al):
        if s.corrupt: return
        s.att.pop(al, None)
        for x in s.items.values():
            if x["st"] == ("bound", al): x["st"] = ("free",)
    def drop(s, names):
        for n in names:
            if n in s.items: x = s.items[n]; al, x["st"] = x["st"][1] if x["st"][0] == "bound" else None, ("dropped",); s.close(al)
    def mark(s, n, *st):
        if not (s.keeps("final marks") and s.items[n]["st"][0] in ("spent", "dropped")): s.items[n]["st"] = st
    def closing(s, al, **tests):
        try: s.need(**tests)
        except Refused: s.close(al); raise
    @step("rec")
    def salt(s, rec): held(s.recs, rec); s.salt_ = (rec, s.fresh(64)); return s.salt_[1]
    @step("req", "rec?")
    def vouch(s, req, rec=None):
        own, salt = s.salt_ or (rec, None); r = held(s.recs, own); p, (_, j) = s.profs[r["prof"]]; rid = H("name", req); new, old, atts = program(s, p, req, rid); S = req["S"]
        if j not in S: raise Refused("no place")
        s.need(request_kid=req["kid"] == r["kid"], signer_salt=req["salts"][p.M + S.index(j)] == salt, vouch_once=rid not in s.vouched, signer_S=len(S) == len(set(S)) == p.T and all(x in range(p.N) for x in S), order_of_S=ordered(S))
        places = [(n, at) for A in atts for at, n in [(None, A["nonce"]), *enumerate(A["old"])] if n]
        for n, at in places:
            s.need(item_held=n in s.items); x = s.items.get(n) or dict(st=("free",), rec=own, S=S, at=at)
            if not s.corrupt and n[1] != ("non" if at is None else "blk"): raise Refused("kind")
            s.need(item_free=x["st"][0] in ("free", "bound"), item_record=x["rec"] == own, item_S=x["S"] == S, item_places=x["at"] == at)
        for n, at in places:
            x = s.items.setdefault(n, dict(st=("free",), rec=own, S=S, at=at))
            if x["st"][0] == "bound" and s.keeps("close at vouch"): s.close(x["st"][1])
            s.mark(n, *(("locked", rid) if s.keeps("lock") or s.corrupt else ("free",)))
        s.salt_, s.live[rid] = None if s.keeps("signer forgets salt") else s.salt_, dict(rec=own, S=S, new=new, old=old, atts=atts); s.old[rid] = s.live[rid]; s.vouched.add(rid)
        return {a: mac(s.layer(r["kid"], r["run"], ("a", a)), "vouch", rid, j, a) for a in p.A}
    @step("rid", "voids", "cms", "tag", "helpers?", "rec?")
    def take(s, rid, voids, cms, tag, helpers=None, rec=None):
        s.need(live=rid in s.live); b = held(s.old, rid); s.live.pop(rid, None); r = s.recs[b["rec"]]; p, (_, j) = s.profs[r["prof"]]; k = held(s.recs, rec) if rec and not s.keeps("take keys") else r
        atts = [A for t, A in enumerate(b["atts"]) if t + 1 not in voids]; A_ = helpers if helpers is not None and not s.keeps("verdict macs") else p.A
        try:
            if len(cms) != len(atts): raise Refused("fields")
            s.need(commitment_count=all(tuple(a for a, _ in c) == A["R"] for c, A in zip(cms, atts)))
            if not s.corrupt and not same(tag, plus("b", [np.zeros(32, np.int64)] + [verdict(s.net, s.layer(k["kid"], k["run"], ("a", a)), rid, voids, [c for x in cms for m, c in x if m == a], a, s.runs[k["run"]]["me"][1]) for a in A_])): raise Refused("verdict macs")
        except Refused: s.drop(b["old"]); raise
        final = s.keeps("final marks"); new = [n for n in b["new"] if not (final and n in s.items and s.items[n]["st"][0] in ("spent", "dropped"))]
        for n in new: s.items[n] = dict(st=("free",), rec=b["rec"], S=b["S"], at=None)
        cm = iter(cms)
        for t, A in enumerate(b["atts"]):
            al, lack, got = A["name"], False, set()      # got: what this act has bound to the attempt
            for at, n in [(None, A["nonce"]), *enumerate(A["blocks"])]:
                x = s.items.get(n)
                if x and (n in new or n in got or x["st"] == (("locked", rid) if s.keeps("lock") else ("free",)) or s.corrupt): x.update(st=("bound", al), at=at); got.add(n)
                else: lack = True
            s.att[al] = dict(rec=b["rec"], S=b["S"], nonce=A["nonce"], blocks=A["blocks"], R=A["R"], cm=None if t + 1 in voids else next(cm), d1=None, c=None, kit=None, vw=None, low={}, answered=False)
            if t + 1 in voids: s.drop(A["blocks"])
            if t + 1 in voids or lack: s.close(al)
        s.snap |= {n: dict(s.items[n]) for n in new}; return True
    def timeout(s, rid): b = s.live.pop(rid, None); b and s.drop(b["old"])
    def at(s, al): x = held(s.att, al); r = s.recs[x["rec"]]; return x, r, s.profs[r["prof"]][0]
    def pads(s, x, r, kind, shape, *lab): return s.pad(r["kid"], r["run"], x["S"], kind, shape, *lab)
    @step("al", "ctx", "msg", "om", "jt", "M?")
    def top(s, al, ctx, msg, om, jt, M=None):
        x, r, p = s.at(al); by_rec, by_S = s.keeps("approval record"), s.keeps("approval S")
        yes = any((a[0] == x["rec"] if by_rec else s.recs[a[0]]["kid"] == r["kid"]) and (a[1] == x["S"] or not by_S) and a[2:] == (ctx, msg) for a in s.approved)
        s.need(ready=x["d1"] is None, approved=yes, form=om.shape == jt.shape == (6, 256) and 0 <= min(om.min(), jt.min()) and max(om.max(), jt.max()) < 16, short_context=len(ctx) < 256)
        M = M if M and not s.keeps("form M") else formatted(ctx, msg); late = on(s.net, "top before seeds")
        x.update(M=M, om=om, jt=jt, d1=H("d1", al, M if on(s.net, "message in d1") else 0, om if late else 0, jt, x["cm"]))
        return np.array([s.rs(r, a, "b", (32,), ("hand", *al, "seed", i)) for i, a in enumerate(x["R"])]) ^ s.pads(x, r, "b", (len(x["R"]), 32), x["d1"], "top")
    @step("al", "seeds", "om?", "jt?", "mu?", "c?")
    def reply(s, al, seeds, om=None, jt=None, mu=None, c=None):
        x, r, p = s.at(al)
        if x["d1"] is None or len(seeds) != len(x["R"]): raise Refused("order")
        sd = dict(zip(x["R"], seeds)); s.closing(al, reply_once=x["c"] is None, commit=lambda: all(commit(s.net, r["kid"], al, a, sd[a]) == dict(x["cm"]).get(a) for a in x["R"]))
        w1 = ((om if om is not None and not on(s.net, "top before seeds") else x["om"]) ^ plus("n", [oracle(s.net, "n", (6, 256), "top", r["kid"], al, a, e) for a, e in sd.items()]))
        w1 = w1 + (jt if jt is not None and not s.keeps("j before seeds") else x["jt"]) & 15
        c = c if c is not None and not s.keeps("form c") else sample_in_ball(challenge(mu if mu and not s.keeps("form mu") else mu_of(r["rho"], r["t"], x["M"]), w1))
        s.closing(al, admitted_challenge=(star(c, c)[1:128] ** 2).sum() <= SC["GMAX"]); x.update(c=c, low={}); return True
    @step("al", "block", "rows", "bits")
    def low(s, al, block, rows, bits):
        x, r, p = s.at(al); s.need(low_after_c=x["c"] is not None); y = held(s.items, block); c = x["c"] if x["c"] is not None else np.zeros(256, np.int64)
        ats = {t for t, m in enumerate(x["blocks"]) if m == block} or {y["at"]}; s.need(low_block=y["st"] in (("bound", al), ("spent", al)), inside_block=all(i // p.rows in ats for i in rows))
        if x["d1"] is None: raise Refused("order")
        if s.keeps("mark block"): s.mark(block, "spent", al)
        out = []
        for i in rows:
            n = block if i // p.rows in ats else x["blocks"][i // p.rows]; at = i // p.rows * p.rows
            if (n, at, x["c"] is None) not in x["low"]:
                xi = s.spread(s.under(x, n), "q", 256 * p.rows, (), p.A, label(s.net, n, "xi"), p.wide).reshape(-1, 256)
                x["low"][n, at, x["c"] is None] = (xi + 16 * mul(c, intt(mat(matrix(r["rho"]), ntt(s.own(r, x["S"], "s1"))))[at:at + p.rows]) + s.pads(x, r, "q", (p.rows, 256), x["d1"], "low", n)) % Q
            out.append(x["low"][n, at, x["c"] is None][i - at] >> (23 - bits))
        return np.array(out)
    def under(s, x, n):
        """The record whose keys give the shares of an item."""
        return s.recs[s.items[n]["rec"] if n in s.items and not on(s.net, "shares by the attempt") else x["rec"]]
    def part(s, x, kind, shape, i, vec, place=None, A=None):
        k = s.under(x, x["kit"]); p = s.profs[k["prof"]][0]; name, at = p.bundle(x["kit"])
        return s.mine(k, kind, shape, A or p.senders(name, p.kap)[i], label(s.net, name, vec, place), at)
    @step("al", "kit", "senders?")
    def mask(s, al, kit, senders=None):
        x, r, p = s.at(al)
        if x["c"] is None: raise Refused("order")
        s.need(mask_once=x["kit"] is None, kit_held=kit in s.items); y = s.items.setdefault(kit, dict(st=("free",), rec=x["rec"], S=x["S"], at=None))
        s.need(kit_free=y["st"] == ("free",), kit_record=y["rec"] == x["rec"], kit_S=(y["S"], kit[1]) == (x["S"], "kit"))
        s.mark(kit, "spent", al); x.update(kit=kit, d2=H("d2", x["d1"], kit if on(s.net, "kit in d2") else 0)); n = x["nonce"]
        u = s.spread(s.under(x, n), "P", 256, (), p.senders(n, p.kap)[0], label(s.net, n, "u"), p.kap)
        return (p.number(x["c"], u, s.own(r, x["S"], "Gam"), s.part(x, "P", (1,), 0, "r", None, senders if senders and not s.keeps("form senders") else None)) + s.pads(x, r, "P", (1,), x["d2"], "mask")) % P
    @step("al", "ps", "D", "t?")
    def open(s, al, ps, D, t=None):
        x, r, p = s.at(al); n, S = x["nonce"], x["S"]; st = lambda m: s.items[m]["st"]
        if x["kit"] is None: raise Refused("order")
        s.need(open_once=x["vw"] is None)
        s.closing(al, form=0 <= D < P, window=p.inside(ps), nonce_bound=st(n) == ("bound", al), blocks_bound=all(st(m) in (("bound", al), ("spent", al)) for m in x["blocks"]))
        for m in [n] * s.keeps("mark nonce") + x["blocks"] * s.keeps("mark blocks at Open"): s.mark(m, "spent", al)
        x["vw"] = H("vw", x["d2"], *((ps, D) if on(s.net, "values in vw") else ()))
        f = p.forms(x["c"], t if t is not None and not s.keeps("record values") else r["t"], ps, D, s.mine(r, "q", (11,), p.senders(al)[1], label(s.net, al, "tau")), s.own(r, S, "sig"), s.own(r, S, "K"),
                    s.spread(s.under(x, n), "P", 256, (4,), p.senders(n, p.kap)[1], label(s.net, n, "lam u"), p.kap), s.own(r, S, "lamGam"), s.part(x, "P", (4,), 1, "lam r"), s.own(r, S, "lam"), s.own(r, S, "lam2"),
                    s.part(x, "2", (64, 52), 1, "cells"), [s.part(x, X, SHAPE[X], 0, "a") for X in "qP2"])
        return [plus(X, [v, s.pads(x, r, X, SHAPE[X], x["vw"], "open")]) for X, v in zip("qP2", f)]
    @step("al", "e")
    def answer(s, al, e):
        x, r, p = s.at(al); R, out = x["R"], []
        if x["kit"] is None: raise Refused("order")
        s.need(answer_after_Open=x["vw"] is not None, answer_once=not x["answered"]); s.closing(al, form=all(v.shape == SHAPE[X] and 0 <= v.min() and v.max() < MOD.get(X, 32) for X, v in zip("qP2", e)))
        vw = H("vw'", x["vw"] or x["d2"], *(e if on(s.net, "values in vw") else ()))
        for X, v in zip("qP2", e):
            f = np.array([s.part(x, X, (2, 4) if X == "P" else SHAPE[X], 0, "f", i) for i in range(len(R))]); fa = np.array([s.part(x, X, (TOK[X],), 1, "f a", i) for i in range(len(R))])
            out.append(plus(X, [np.array([s.rs(r, a, X, (TOK[X],), token_label(s.net, al)) for a in R]), circ(X, f, v), fa, s.pads(x, r, X, fa.shape, vw, "answer")]
                            + [s.rs(r, a, X, fa.shape, ("hand", *al, "wrap")) for a in R if X == "2" and on(s.net, "wraps")]))
        x["answered"] = True
        if s.keeps("Answer closes"): s.close(al)
        return out
    @step("al")
    def end(s, al): s.close(al); return True


class Stop(Exception):
    """A party refused, so the coordinator cannot go on."""
def must(x):
    if x is None or isinstance(x, (bool, np.bool_)) and not x: raise Stop
    return x
SMALL = dict(h=1, T=3, k=480, r=10, r2=9, E=[[1, 1]], nb=1, stages=(4, 18))


class World:
    """One committee with its holders, and a coordinator that only passes messages and adds them. Helpers 1 to h and the last T - 1 holders are corrupt if bad is set."""
    def __init__(w, net, M=3, N=4, bad=True, helpers=None, holders=None, start=True, **d):
        w.net, d = net, SMALL | d
        if not hasattr(net, "eng"): net.eng, net.profs, net.quiet = Engine(net), {}, False; expand.cache_clear()
        w.A = helpers or {a: Helper(net, ("a", a), bad and a <= d["h"]) for a in range(1, M + 1)}
        w.J = holders or {j: Holder(net, ("j", j), bad and j > N - d["T"]) for j in range(N)}
        w.all = {("a", a): x for a, x in w.A.items()} | {("j", j): x for j, x in w.J.items()}
        w.p = w.profile(**d); w.S = (0, *range(N - d["T"] + 1, N)); w.en, w.rows, w.raw, w.att, w.stock, w.log, w.logs, w.count = {}, {}, [], {}, {}, None, [], dict(att=0, rel=0, asked=0, ok=0)
        if start: w.run = w.pairs(); w.su = w.setup(); w.keygen(); w.records()
    def profile(w, **d):
        p = Prof(helpers=tuple(x.key for x in w.A.values()), holders=tuple(x.key for x in w.J.values()), **d); w.net.profs[p.hash] = p
        for me, x in w.all.items(): x.take_list(p, me)
        return p
    def pairs(w):
        salts = {v: must(x.run_salt(prof=w.p.hash)) for v, x in w.all.items()}; cts = {v: must(x.run_name(salts=salts)) for v, x in w.all.items()}
        macs = {v: must(x.run_keys(cts={u: c[v] for u, c in cts.items() if u != v})) for v, x in w.all.items()}
        return [must(x.run_store(macs={u: m[v] for u, m in macs.items() if u != v})) for v, x in w.all.items()][0]
    def setup(w, known=False, admit=True, run=None):
        su = w.net.eng.setup(w.p, run or w.run, known)
        for x in w.A.values(): must(x.take_setup(setup=su, prof=w.p.hash)); admit and x.admitted.add(su)
        return su
    def keygen(w, su=None, profs={}, fail=False, kid=None):
        su = su or w.su; salts = [must(x.key_salt(prof=profs.get(a, w.p.hash))) for a, x in w.A.items()]
        names = [must(x.key_join(setup=su, salts=salts)) for x in w.A.values()]; pub = must(w.net.eng.run(names[0], fail))
        w.key = w.net.eng.runs[names[0]]["val"]; w.kid = [must(x.key_end(name=n, **({"kid": kid} if kid else {}))) for n, x in zip(names, w.A.values())][0]
        w.net.eng.keys[w.kid, su] = w.key; w.rec = dict(kid=w.kid, rho=pub["rho"], t=pub["t"], run=w.net.eng.setups[su]["run"], prof=w.p.hash); w.su = su; return pub
    def trust(w, *dealers): [x.dealers.add((w.p.hash, d.vk)) for x in w.A.values() for d in dealers]      # a word of the callers
    def dealt(w, dealer, named=True, **lie):
        named and w.trust(dealer); m = must(dealer.deal(**lie)); w.kid = [must(x.take_deal(**m[a])) for a, x in w.A.items()][0]
        w.key, w.su, w.rec = dealer.key, dealer.setup, dict(kid=w.kid, rho=dealer.key.rho, t=dealer.key.t, run=w.run, prof=w.p.hash); return m
    def records(w, who=None, by=None, **lie):
        macs = {a: must(w.A[a].key_macs(kid=w.kid)) for a in by or w.A}; w.rec = w.rec | {k: v for k, v in lie.items() if k in w.rec}
        for j in w.J if who is None else who: must(w.J[j].store(**w.rec, tag=plus("b", [m[j] for m in macs.values()]), **({"helpers": by} if by else {})))
    def name(w, j): return w.J[j].name_of(w.rec)
    def approve(w, msg, S=None, ctx=b""): [w.J[j].approve(w.rec, S or w.S, ctx, msg) for j in S or w.S]
    def weigh(w, kind, rows, n): A = tuple(rows); return np.array([plus(kind, [times(kind, l, rows[a]) for l, a in zip(weights(kind, A, at_slot(kind, t)), A)]) for t in range(n)])
    def enrol(w, S=None):
        S = S or w.S
        if S not in w.en: m = {a: must(x.enrol(kid=w.kid, S=S)) for a, x in w.A.items()}; w.en[S] = {v: w.weigh(kd, {a: m[a][v] for a in w.p.senders(S)[i]}, 1)[0] for v, (kd, _, i) in ENROL.items()}
        return w.en[S]
    def ask(w, kind, count=0, plan=(), S=None, signers=None, **more):
        S = S or w.S; salts = [must(x.salt(kid=w.kid)) for x in w.A.values()] + [w.J[j].salt(rec=w.name(j)) if j in w.J else b"" for j in S]
        return dict(kid=w.kid, setup=w.su, kind=kind, count=count, S=S, salts=salts, plan=[list(x) for x in plan]) | more
    def vouch(w, req, who=None): return [must(w.J[j].vouch(req=req, rec=w.name(j))) for j in (req["S"] if who is None else who)]
    def prepare(w, req, vouches, pending=False, **end):
        """Request, unless it is pending, Join, the engine and the hand-off at the helpers."""
        rid = H("name", req) if pending else [must(x.request(req=req)) for x in w.A.values()][0]
        for a, x in w.A.items(): must(x.join(rid=rid, tag=plus("b", [np.zeros(32, np.int64)] + [v[a] for v in vouches])))
        pub = must(w.net.eng.run(rid, **end) is not None and w.net.eng.runs[rid]); job = pub["who"][1]; got = {a: x.hand(rid=rid) for a, x in w.A.items()}; [must(m) for m in got.values()]
        by, p = {}, w.p
        for a, m in got.items():
            for name, vec, place, row in m["rows"]: w.raw.append((a, name, vec, place, row)); by.setdefault((name, vec, place, row.shape[-1] if vec in ("a", "f", "f a") else 0), {})[a] = row
        for (name, vec, place, z), rows in by.items():
            if name[1] == "att" and vec != "tau": continue
            kd = {11: "q", 4: "P", 6: "P", 52: "2"}[z] if z else dict(xi="q", tau="q", cells="2").get(vec, "P"); w.rows[name, vec, place, kd if z else 0] = w.weigh(kd, rows, {"blk": p.wide, "att": 1}.get(name[1], p.kap))
        voids, it, cms = got[p.M]["voids"], {a: iter(m["cms"]) for a, m in got.items()}, []
        for t, A in enumerate(job["atts"]):
            if t + 1 in voids: continue
            al, J = A["name"], pub["out"][1]["J"][t]; part = lambda v: [by[al, v, a, 0][a] for a in A["R"]]; cms.append([(a, next(it[a])) for a in A["R"]])
            w.att[al] = A | dict(S=req["S"], J=J, jt=J >> (p.r - 4), om=plus("n", part("top")), V=sum(part("V")) % Q, wr=plus("2", part("wrap")), cm=cms[-1])
        w.log = dict(req=req, rid=rid, voids=voids, cms=cms, macs={a: m["macs"] for a, m in got.items()}, new=job["new"], all=pub["val"] if w.net.eng.setups[req["setup"]]["known"] else None)
        w.logs.append(w.log); return w.log
    def take(w, b, by=None, who=None, **lie):
        m = dict(rid=b["rid"], voids=b["voids"], cms=b["cms"]) | ({"helpers": by} if by else {})
        for j in b["req"]["S"] if who is None else who: must(w.J[j].take(**(m | dict(tag=plus("b", [b["macs"][a][j] for a in by or w.A])) | lie)))
    def batch(w, kind, count=0, plan=(), S=None, end={}, **more):
        req = w.ask(kind, count, plan, S, **more); b = w.prepare(req, w.vouch(req), **end); w.take(b)
        return [al for al in w.att if al[0] == b["rid"]] if kind == "att" else b["new"]
    def get(w, kind, S=None, fit=lambda n: True):
        """An unused nonce or kit of the coordinator's stock."""
        while True:
            pool = w.stock.setdefault((kind, S or w.S), [])
            for n in pool:
                if fit(n): pool.remove(n); return n
            pool += w.batch(kind, 3 * (w.p.kap if kind == "kit" else 1), S=S)
    def attempt(w, nonce=None, blocks=None, S=None, maker=None, **more):
        while True:
            n = nonce or w.get("non", S, lambda n: maker is None or w.p.makers(n)[0] == maker); al = w.batch("att", plan=[[n, *(blocks or [None] * w.p.nb)]], S=S, **more)
            if al: return al[0]
    def seeds(w, al, msg, om=None, ctx=b"", **more): B = w.att[al]; return plus("b", [must(w.J[j].top(al=al, ctx=ctx, msg=msg, om=B["om"] if om is None else om, jt=B["jt"], **more)) for j in B["S"]])
    def top(w, al, om, sd, jt=None): B = w.att[al]; return (om ^ plus("n", [oracle(w.net, "n", (6, 256), "top", w.kid, al, a, e) for a, e in zip(B["R"], sd)])) + (B["jt"] if jt is None else jt) & 15
    def begin(w, al, msg, om=None, sd=None, M=None, ask={}, tell={}):
        """Top and its reply. Gives the challenge."""
        B = w.att[al]; om = B["om"] if om is None else om; sd = w.seeds(al, msg, om, **ask) if sd is None else sd; w.count["att"] += 1
        for ok in [w.J[j].reply(al=al, seeds=sd, **tell) for j in B["S"]]: must(ok)
        B["w1"] = w.top(al, tell.get("om", om), sd, tell.get("jt")); B["ct"] = challenge(tell.get("mu") or mu_of(w.rec["rho"], w.rec["t"], M or formatted(b"", msg)), B["w1"]); B["c"] = tell.get("c", sample_in_ball(B["ct"])); return B["c"]
    def xi0(w, n): return flat(w.rows[n, "xi", None, 0], 256 * w.p.rows).reshape(-1, 256)
    def public(w, al): B = w.att[al]; return (np.concatenate([w.xi0(n) for n in B["blocks"]]) + 16 * mul(B["c"], w.key.mul(w.enrol(B["S"])["s1"]) - w.key.t) + 16 * w.p.om * B["J"]) % Q
    def bits(w, al, at, bits=23, block=None, rows=None): B, m = w.att[al], w.p.rows; return [must(w.J[j].low(al=al, block=block or B["blocks"][at], rows=rows or tuple(range(m * at, m * at + m)), bits=bits)) for j in B["S"]]
    def low(w, al): return (np.concatenate([sum(w.bits(al, at)) for at in range(w.p.nb)]) + w.public(al)) % Q
    def of_kit(w, kit, vec, X=0, n=0): name, at = w.p.bundle(kit); return np.array([w.rows[name, vec, i, X][at] for i in range(n)]) if n else w.rows[name, vec, None, X][at]
    def mask(w, al, kit=None, **more):
        B = w.att[al]; B["kit"] = kit = kit or w.get("kit", B["S"]); got = [must(w.J[j].mask(al=al, kit=kit, **more)) for j in B["S"]]
        return int((sum(got) + w.p.number(B["c"], flat(w.rows[B["nonce"], "u", None, 0], 256), w.enrol(B["S"])["Gam"], w.of_kit(kit, "r")))[0] % P)
    def open(w, al, ps, D, t=None):
        B = w.att[al]; en, kit = w.enrol(B["S"]), B["kit"]; got = [w.J[j].open(al=al, ps=ps, D=D, **({} if t is None else {"t": t})) for j in B["S"]]; [must(x) for x in got]
        f = w.p.forms(B["c"], w.rec["t"] if t is None else t, ps, D, w.rows[al, "tau", None, 0][0], en["sig"], en["K"], flat(w.rows[B["nonce"], "lam u", None, 0], 256), en["lamGam"], w.of_kit(kit, "lam r"), en["lam"], en["lam2"],
                      w.of_kit(kit, "cells"), [w.of_kit(kit, "a", X) for X in "qP2"])
        return [plus(X, [f[i]] + [x[i] for x in got]) for i, X in enumerate("qP2")]
    def answer(w, al, e, unwrap=True):
        """The sums of Answer. A corrupt maker gives its own tokens for its wrap."""
        B = w.att[al]; n = len(B["R"]); got = [must(w.J[j].answer(al=al, e=e)) for j in B["S"]]
        s = [plus(X, [circ(X, w.of_kit(B["kit"], "f", X, n), e[i]), w.of_kit(B["kit"], "f a", X, n)] + [x[i] for x in got]) for i, X in enumerate("qP2")]
        if on(w.net, "wraps") and unwrap: s[2] = s[2] ^ B["wr"] ^ plus("2", [wrap(w.net, w.p, w.kid, al, a, n, w.A[a].kept[al]["tk"] if w.A[a].corrupt else (s[0][i], s[1][i])) for i, a in enumerate(B["R"])])
        return s
    def response(w, al, s, ps):
        """z from the sums and the true low part, or None if it is no response of this attempt. Only this test reads the ideal part."""
        B = w.att[al]; V = (B["V"] + sum(cover(w.net, w.kid, al, a, w.A[a].kept[al]["tk"] if w.A[a].corrupt else [x[i] for x in s]) for i, a in enumerate(B["R"]))) % Q
        z = centre(solve(w.key.inv, ((ps + 16 * mul(B["c"], w.key.t))[:5] - V) * pow(16, -1, Q) % Q)); job = w.net.eng.runs[al[0]]["who"]
        low = centre((sum(job[a]["W"][al[2] - 1] for a in B["R"]) - w.key.mul(z - mul(B["c"], w.key.s1))) % Q)
        return z if np.abs(low).max() < 20000 else None
    def signature(w, al, z):
        B = w.att[al]; hint = high_bits((w.key.mul(z) - mul(B["c"], w.key.t1 << D_)) % Q) != B["w1"]
        return sig_encode(B["ct"], z, hint) if np.abs(z).max() < G1 - BETA and hint.sum() <= OMEGA else None
    def verifies(w, sig, msg, ctx=b""):
        try: MLDSA65PublicKey.from_public_bytes(w.key.pk).verify(sig, msg, ctx or None); return True
        except InvalidSignature: return False
    def finish(w, al, ps, true=None, **more):
        """Mask, Open and Answer on true sums. Gives the response if it opens."""
        D = w.mask(al, **more); return w.response(al, w.answer(al, w.open(al, ps, D)), ps if true is None else true)
    def end(w, al): [w.J[j].end(al=al) for j in w.att[al]["S"]]
    def sign(w, msg, S=None):
        """An honest coordinator, in batches of three attempts, with staged bits and the reuse of items."""
        S, p, free = S or w.S, w.p, w.stock.setdefault(("free", S or w.S), dict(non=[], blk=[[] for _ in range(w.p.nb)], att=[]))
        while True:
            if not free["att"]:
                plan = [[free["non"].pop() if free["non"] else w.get("non", S), *[x.pop() if x else None for x in free["blk"]]] for _ in range(3)]; free["att"] = w.batch("att", plan=plan, S=S)
                free["non"] += [x[0] for x in plan if x[0] not in [w.att[a]["nonce"] for a in free["att"]]]; continue
            al = free["att"].pop(); B, used = w.att[al], 0
            try:
                w.begin(al, msg); pub = w.public(al)
                for at in range(p.nb):
                    s = slice(p.rows * at, p.rows * at + p.rows); used += 1; must(staged(lambda b: w.bits(al, at, b), p.T, pub[s], (p.lo0 + p.margin)[s], (p.hi0 - p.margin)[s], p.stages, 2.5)[0])
                ps = w.low(al); must(p.inside(ps))
            except Stop:
                w.end(al); free["non"].append(B["nonce"]); [free["blk"][at].append(B["blocks"][at]) for at in range(used, p.nb)]; continue
            z = w.finish(al, ps); sig = z is not None and w.signature(al, z); w.count["rel"] += z is not None
            if sig: w.count["asked"] += 1; ok = w.verifies(sig, msg); w.count["ok"] += ok
            if sig and (ok or not on(w.net, "Verify")): return sig
            if w.count["asked"] - w.count["ok"] > 1: return None
