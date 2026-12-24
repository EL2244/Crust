"""Parties for moulin_large_inputs.py: holders, dealers and a publisher that take messages and make the tests of Tables A to D in proofs/serac-large.md.

Rings, tables and the coin are those of moulin_large_toy.py, at full size on GF(32) with three lanes, two stages and the code (1, ..., 1) on f + 1 dealers. Runs for pair keys on an ideal KEM, deals, salts, admissions, marks, approvals, terms, all steps after the message, MACs on a key, reports, restarts and erasures are real.
The engine, with its links, key generation and the set-up of group keys, is one ideal part. It draws the values of a batch from the pair keys and the name, takes one of three fixed keys in turn, and deals all as points. All holders send the kept place of u. It shows the differences of step 2 of key generation and the constants of kits, and two more of its messages are written out: the slices of a new key, which give the point of a holder together with all its pair keys, and the message of one holder at the place of u.
A field that ends in ? may be absent. The kit of low, the D of reply_low and the setup of key_join are inputs of some stages or profiles, and the others are copies that an honest party drops while it keeps the rule which forms the value. A corrupt party runs the same code, skips the tests of need() and takes such copies, and plays read its state.
"""
import hashlib
from functools import lru_cache
from math import exp
from pathlib import Path
from types import SimpleNamespace as Box

from _inputs_kit import H, Net, Party, Refused, controls, flow, rising, step
from _moulin_large import *

OLD = {"__name__": "old", "__file__": __file__}
exec((Path(__file__).resolve().parent / "moulin_large_toy.py").read_text().split("class Group:")[0], OLD)
globals().update({k: OLD[k] for k in "ps q I SCALE LAST NONE TO STEP CIRCLE G62 TW COIN ZETAS star admitted first_cell ntt intt mat_vec times expand_a sample_in_ball centred power2round decompose w1_encode pk_encode sig_encode stock_verify".split()})
R, r_, r2, b_, OM, I16 = Ring(5, 3), 11, 10, 18, (q - 1) >> 11, pow(16, -1, q)
FIT = dict(margin=3136, short=0, keyshort=0, noise=1.0, vextra=0, vsame=0, ndshort=0, miss=None, share=None, onslot=0)      # what a fit profile holds
rng = lambda *a: np.random.default_rng(int.from_bytes(H(*a)[:16], "little"))
rnd = lambda g, shape, n: g.integers(0, 2 ** n, tuple(shape) + (5,), dtype=U)
plain = lambda x: np.asarray(x).astype(U)[..., None] * np.eye(5, dtype=U)[0]
lane = lambda x, n: (np.pad(np.asarray(x) % 2 ** n, (0, -len(x) % 3)).reshape(-1, 3).astype(U) @ R.IN) % U(2 ** n)
rows = lambda c, n: np.tile(c, (n, 1))
mac = lambda key, *x: np.frombuffer(H("mac", key, *x), np.uint8).astype(I)
xor = lambda xs: np.bitwise_xor.reduce(np.array([np.zeros(32, I), *xs]))
same = lambda a, b: np.shape(a) == np.shape(b) and bool((np.asarray(a) == np.asarray(b)).all())
matrix = lru_cache(None)(lambda rho: expand_a(ps, rho))
pk_of = lambda rho, t: pk_encode(rho, power2round(t)[0])
tr_of = lambda rho, t: hashlib.shake_256(pk_of(rho, t)).digest(64)
formatted = lambda ctx, msg: bytes([0, len(ctx) % 256]) + ctx + msg
ctilde = lambda mu, w1: hashlib.shake_256(mu + w1_encode(ps, w1 % 16)).digest(48)
passes = lambda gam: gam[0] <= 9125 and (gam[1:128] ** 2).sum() <= 10212485
def on(net, rule): net.met.add(rule); return rule not in net.drop      # a rule on labels or programs, which all parties read alike
def held(d, k):
    if k not in d: raise Refused("not held")
    return d[k]
def stream(n, mod, *label):
    raw = flow(n if mod <= 256 else 8 * n, *label)
    return np.frombuffer(raw, np.uint8).astype(I) % mod if mod <= 256 else (np.frombuffer(raw, U) % U(mod)).astype(I)
def new_key(seed, fit=True):
    g = rng("key", seed)
    while True:
        s1 = g.integers(-4, 5, 1280); gam = star(s1, s1)
        if passes(gam) == fit: break
    s2, rho = g.integers(-4, 5, 1536), g.bytes(32)
    return Box(s1=s1, s2=s2, rho=rho, gam=gam, t=(mat_vec(matrix(rho), s1 % q, ZETAS) + s2) % q)
KEYS, UNFIT = [new_key(i) for i in range(3)], new_key(3, False)
def solve(M, v):
    """s with sum_l M[i, l] s[l] = v[i] in the ring modulo q, for a square M in NTT form and v in coefficients, or None."""
    M, n = np.concatenate([M % q, np.array([ntt(x % q, ZETAS) for x in v])[:, None]], 1), len(M)
    for i in range(n):
        if not M[i, i].all(): return None
        M[i] = M[i] * np.array([pow(int(x), -1, q) for x in M[i, i]]) % q
        for k in range(n):
            if k != i: M[k] = (M[k] - M[k, i] * M[i]) % q
    return centred(np.concatenate([intt(np.ascontiguousarray(x), ZETAS) for x in M[:, n]]))
def forged(rho, t, s1, msg=b"never approved"):
    """True if s1, with s2 from the public t, signs this message for the stock verifier."""
    A, g = matrix(rho), rng("alone", rho); s2 = centred(t - mat_vec(A, s1 % q, ZETAS))
    if max(abs(s1).max(), abs(s2).max()) > 4: return False
    mu, t0 = hashlib.shake_256(tr_of(rho, t) + formatted(b"", msg)).digest(64), power2round(t)[1]
    while True:
        y = g.integers(1 - 2 ** 19, 2 ** 19, 1280); w = mat_vec(A, y % q, ZETAS); w1 = decompose(ps, w)[0]; ct = ctilde(mu, w1); c = sample_in_ball(ps, ct); z, r = y + times(c, s1), w - times(c, s2)
        hint = decompose(ps, (r + times(c, t0)) % q)[0] != w1
        if abs(z).max() < 2 ** 19 - 196 and abs(decompose(ps, r % q)[1]).max() < ps.gamma2 - 196 and hint.sum() <= 55: return stock_verify(ps, pk_of(rho, t), b"", msg, sig_encode(ps, ct, z, hint))
draft = lambda keys, n, mod, *label: sum(stream(n, mod, k, *label) for k in keys) % mod      # the streams of one holder under its pair keys
def terms_of_u(L, x, y):
    """The weighted term of one holder for the 256 coefficients of u, on its points x of a nonce and y of s1."""
    out, t = np.zeros(256, U), np.arange(256)
    for a in (a for i in np.flatnonzero(x.any(1)) for a in range(3 * i, min(3 * i + 3, 1280))):
        v = (scale(rows(mul(L, x[a // 3], R.taps), 256), np.ascontiguousarray(y[a // 256 * 256 + (a - t) % 256]), R.taps) @ R.OUT)[:, a % 3]; out += np.where(a % 256 >= t, v, -v)
    return out.astype(I) % 2 ** 17


@lru_cache(None)
def over(pts, kap):
    """Weights at the slots over these points, in the ring and modulo q. A point is its number in GF(32), and kap - 1 less this number modulo q."""
    return weights(R.at(pts), R.at(range(kap)), R.taps), qweights([x - kap + 1 for x in pts], [s - kap + 1 for s in range(kap)])
@lru_cache(None)
def toward(nodes, pts, kap): return weights(R.at(nodes), R.at(pts), R.taps), qweights([x - kap + 1 for x in nodes], [x - kap + 1 for x in pts])
def at(wt, x, n):
    """Applies weights to points, in GR(2^n, 5), or modulo q for n = 0."""
    x = np.asarray(x)
    if n: return (apply(wt[0], np.ascontiguousarray(x.reshape(len(x), -1, 5)), R.taps) % U(2 ** n)).reshape((len(wt[0]),) + x.shape[1:])
    return (wt[1] @ x.reshape(len(x), -1) % q).reshape((len(wt[1]),) + x.shape[1:])
@lru_cache(None)
def vander(points, lines, n):
    """The integer matrix of the drawn dither on these points of GF(2^n), by owner."""
    p = irreducible(n)[0]; X = np.eye(n, k=1); X[-1] = [p >> i & 1 for i in range(n)]; out = []
    for j in points:
        a, m, col, pw = 0 * X, np.eye(n), [], np.eye(n)
        for i in range(5): a, pw = (a + pw * (j >> i & 1)) % 2, pw @ X % 2
        for _ in range(lines): col.append(m.T); m = m @ a % 2
        out.append(np.concatenate(col))
    return np.array(out)


class Prof:
    """A profile with its list, and what follows from it."""
    def __init__(p, **d):
        d = FIT | d; p.__dict__.update(d); p.hash, p.list, p.M, p.d = H("profile", d), H("list", p.holders), len(p.holders), p.f + p.kap - 1
        p.pts = tuple(0 if j == 1 and p.onslot else p.kap + j for j in range(p.M))
        lines = p.T - p.f + p.vextra; p.nd = -(-512 // lines) - p.ndshort
        E = vander(tuple(0 if j == 2 and p.vsame else j for j in range(p.T)), lines, p.nd)[:, :512]; p.E = np.pad(E, ((0, 0), (0, 512 - E.shape[1]), (0, 0)))
        a = np.arange(1536); p.gF, p.eF, p.gW, p.eW = a // 96 * 9 + a % 96 // 11, a % 96 % 11, np.arange(512) // 32, np.arange(512) % 32
        p.inF, p.inW = np.ones(1536, I), np.ones(512, I); p.inF[0], p.inW[0], p.eF[1] = p.miss != "place", p.miss != "row", p.miss != "basis"
        p.block, p.lo, p.up, h0 = np.arange(768) * p.T // 768, (p.f + 1) * 2 ** (23 - b_) - (q >> b_), p.f + 17, max(1, p.T - p.f)
        p.sig = p.noise * ((1.7 * STEP ** 2 + 32 * 1183 ** 2) / h0) ** .5, p.noise * 1200 / h0 ** .5
    def inside(p, x, margin=None): m = p.margin if margin is None else margin; return bool(((x >= p.lo + m) & (x < q - p.up - m)).all())
    def arc(p, n, start): return tuple((start + i) % p.M for i in range(n))
    def run(p, S, blk): return tuple(S[(blk + i) % len(S)] for i in range(min(len(S), max(p.d, p.T // 2) + 1)))
    def w(p, who): return over(tuple(p.pts[j] for j in who), p.kap)
    def spot(p, typ, i):
        """Wire and slot or lane of a new item. Past the largest batch the rule starts again."""
        n = 3 if typ == "kit" else p.kap
        return (i - 1) // n % -(-p.largest // n), 0 if p.share == typ else (i - 1) % n
    def cols(p, s): return tuple((s + p.twist * c) % p.kap for c in range(8))
    def keyed(p, K):
        """K_g times the basis element of each place, so that x @ keyed(K) is the sum of K_g times the joined values."""
        k, out = K[p.gF], np.zeros((1536, 11), I)
        for e in range(11): m = p.eF == e; out[m] = np.c_[k[m, 11 - e:] * ROOT % q, k[m, :11 - e]]
        return out * p.inF[:, None]
    def hat(p, x, lo=0):
        """Rows from lo on, joined into elements of the check ring."""
        i, out = np.arange(lo, lo + len(x)), np.zeros((16, 52, 5), U); out[p.gW[i], p.eW[i]] = x * p.inW[i, None].astype(U)
        return out
    def deal(p, g, v, n, spare=None, one=False):
        """Points of all holders for values v[slot]. spare counts the free nodes, and one gives all values the same coins."""
        k = p.f if spare is None else spare; shape = (1,) * (v.ndim - 1 - bool(n)) if one else v.shape[1:v.ndim - bool(n)]
        coins = rnd(g, (k,) + shape, n) if n else g.integers(0, q, (k,) + shape)
        return at(toward(tuple(range(len(v))) + tuple(31 - i for i in range(k)), p.pts, p.kap), np.r_[v, np.broadcast_to(coins, (k,) + v.shape[1:])], n)
    def points(p, g, key, low=False, one=False, zero=(False, False)):
        """The points of a key, by holder: single wires, and wires with equal slots."""
        K, Kw = g.integers(0, q, (144, 11)) * (not zero[0]), rnd(g, (16, 52), 4) * U(not zero[1])
        sig = np.array([times(e, key.s2) % q for e in np.eye(256, dtype=I)]) @ p.keyed(K) % q
        eq, spare = lambda x: np.array([x] * p.kap), max(0, p.f - p.kap + 1) if low else None
        d = dict(s1=p.deal(g, key.s1[None] % q, 0, one=one), s2=p.deal(g, key.s2[None] % q, 0), gam=p.deal(g, plain(key.gam[:128])[None], 62), K=p.deal(g, K[None], 0), Kw=p.deal(g, Kw[None], 4), sig=p.deal(g, sig[None], 0),
                 e1=p.deal(g, eq(plain(key.s1 % 2 ** 17)), 17, spare), eK=p.deal(g, eq(K), 0, spare), eKw=p.deal(g, eq(Kw), 4, spare))
        return [{x: v[j] for x, v in d.items()} for j in range(p.M)]


FIELDS = {"kid", "run", "kind", "count", "S", "turn", "salts", "plan", "wires"}
def program(s, p, req):
    """New items and attempts with their wires, slots and roles, read from the profile, the request and the records of carried parts."""
    kind, plan, S = req.get("kind"), req.get("plan"), req.get("S")
    if not FIELDS <= req.keys() <= FIELDS | {"index", "spots", "dealers", "owners", "slots"} or kind not in ("prt", "att", "non", "kit") or len(req["salts"]) != p.M or req["count"] < 0: raise Refused("fields")
    if any(len(x) != 3 or not x[0] for x in plan) or bool(plan) != (kind == "att") or not set(S) <= set(range(p.M)): raise Refused("fields")
    counts = {0: sum(x[1] is None for x in plan), 1: sum(x[2] is None for x in plan), "att": len(plan)} if plan else {0: req["count"], 1: req["count"]} if kind == "prt" else {kind: req["count"]}
    old, nonces = [n for x in plan for n in x[1:] if n], [x[0] for x in plan]
    s.need(largest=max(counts.values()) <= p.largest, parts_alone=kind != "prt" or p.alone, admitted_S=tuple(sorted(S)) in p.sets, order_of_S=rising(S), turn=0 <= req["turn"] < p.M,
           part_once=len(set(old)) == len(old), nonce_count=all(nonces.count(n) <= p.m0 for n in nonces))
    told = lambda f, rule: f in req and not s.keeps(rule)
    idx = {t: list(req["index"][t]) if told("index", "form indices") else list(range(1, n + 1)) for t, n in counts.items()}
    new = {(t, i): tuple(req["spots"][t, i]) if told("spots", "form new slots") and (t, i) in req["spots"] else p.spot("prt" if t in (0, 1) else t, i) for t in idx for i in idx[t]}
    dealers = {(t, w): tuple(req["dealers"]) if told("dealers", "form dealers") else p.arc(p.f + 1 - p.short, req["turn"] + w + t) for (t, _), (w, _) in new.items() if t in (0, 1)}
    owners = tuple(req["owners"]) if told("owners", "form owners") else tuple(S)
    if any(len(d) != p.f + 1 - p.short for d in dealers.values()) or len(owners) != len(S): raise Refused("fields")
    s.need(distinct_dealers=all(len(set(d)) == len(d) for d in dealers.values()), senders=not plan or len(set(S)) > p.d, T_owners=not plan or len(set(owners) & set(S)) == len(owners) == p.T)      # tests of the engine and of lines on a formed program
    it, atts, wires = {h: iter(idx.get(h, ())) for h in (0, 1)}, [], set()
    for i, x in zip(idx.get("att", ()), plan):
        parts = []
        for h, n in enumerate(x[1:]):
            if n is None: k = next(it[h]); parts.append(("new", k, p.cols(new[h, k][1]), new[h, k][0])); continue
            s.need(part_held=n in s.items); y = s.items.get(n) or held(s.snap, n)
            s.need(part_kid=y["kid"] == req["kid"], part_S=y["S"] == tuple(S), part_stage=(y["typ"], y["stage"]) == ("prt", h))
            wires.add(y["wire"]); parts.append((n, None, tuple(req["slots"][n]) if told("slots", "form carried slots") and n in req["slots"] else y["cols"], y["wire"]))
        atts.append(dict(i=i, nonce=x[0], parts=parts))
    s.need(wires=len(req["wires"]) == len(wires) and set(req["wires"]) == wires)
    return dict(kind=kind, S=tuple(S), new=new, dealers=dealers, atts=atts, counts=counts, owners=owners)


class Engine:
    """Ideal key generations and batches. A run goes on when each number has a party on one name and program, or the adversary holds the keys toward it. Values follow from pair keys and name."""
    def __init__(e, net): e.net, e.runs, e.wires, e.items, e.next, e.unfit, e.kept = net, {}, {}, {}, 0, False, {}
    def join(e, s, j, rid, keys, **job):
        if j in e.runs.setdefault(rid, dict(who={}))["who"]: e.runs[rid] = dict(who={})      # the same name again
        e.runs[rid]["who"][j] = job | dict(keys=keys, bad=s.corrupt)
    def run(e, rid, lie=None):
        """Gives the public values, and the sum of the residues of the dealers whose pair keys the adversary holds."""
        r, known = held(e.runs, rid), e.net.close(); who = r["who"]; good = [j for j in who if not who[j]["bad"]]; job = who[good[0]]; p = job["p"]
        if any(who[v]["keys"].get(j) != k if v in who else k not in known for j in good for v, k in who[j]["keys"].items()) or len({H(who[j]["p"].hash, who[j]["prog"]) for j in good}) > 1: return None
        seats = {v for v in range(p.M) if v not in who or who[v]["bad"] or all(k in known for k in who[v]["keys"].values())}
        r.update(p=p, prog=job["prog"], good=good, seats=seats, seed=H(rid, {k for j in good for k in who[j]["keys"].values()}), out={j: dict(items={}, wires={}) for j in who}, lie=lie, views={}, ok=(), g=H("last", rid))
        if len(who) < p.M: return dict(open=True)      # the adversary acts for the absent numbers
        return getattr(e, job["prog"]["kind"])(r, p, rid)
    def kept_u(e, rid, j, x):
        """The message of holder j at the kept place of u, on the point x that its draft and the slice of the coordinator give. Its draft of the mask and its pads are streams of its pair keys."""
        r = e.runs[rid]; job = r["who"][j]
        if "seats" in r and r["prog"]["kind"] == "non": return (terms_of_u(r["p"].w(range(r["p"].M))[0][0, j], x, job["pts"]["e1"]) + draft(job["keys"].values(), 256, 2 ** 17, "u", rid, j)) % 2 ** 17
    def close(e, rid, to=None, fail=False):
        r = e.runs[rid]; ok = not fail and not r["lie"]
        if r["prog"]["kind"] == "att": ok = e.carry(r, r["p"], rid) and ok
        r["ok"] = (r["who"] if to is None else to) if ok else (); return r["g"]
    def give(e, r, where, name, **pts):
        for j in r["out"]: r["out"][j][where].setdefault(name, {}).update({x: v[j] if isinstance(v, np.ndarray) else v for x, v in pts.items()})
    def key(e, r, p, rid):
        g, key = rng(r["seed"], "key"), UNFIT if e.unfit else KEYS[e.next % 3]; e.next += 1; r["key"], pts, d = key, p.points(g, key), r["prog"]["dealers"]
        xi = g.integers(0, q, (len(d), 256)); Y = (key.s1.reshape(256, 5) + 4) @ 16 ** np.arange(5)
        told = r["lie"] or key      # false replies at the places of rho and t, which the check refuses
        for j in r["out"]: r["out"][j] = dict(rho=told.rho, t=told.t, pts=pts[j], bit=bool(passes(key.gam)))
        slices = {j: (pts[j]["s1"] - draft(x["keys"].values(), 1280, q, "deal", rid, j)) % q for j, x in r["who"].items()}
        return dict(diff=(Y + 2 ** 20 - 8191 - xi.sum(0)) % q, xi=xi[[v in r["seats"] for v in d]].sum(0), rho=key.rho, t=key.t, name=rid, slices=slices)
    def prt(e, r, p, rid):
        new, pts, allw, seen, tags = r["prog"]["new"], [r["who"][j]["pts"] for j in range(p.M)], p.w(range(p.M)), {}, {}
        keyed = [p.keyed(x["eK"]) for x in pts] if r["prog"]["dealers"] else None
        for (h, w), d in r["prog"]["dealers"].items():
            g = rng(r["seed"], "prt", h, w); xi = g.integers(0, q, (len(d), p.kap, 768)); bits = np.minimum(xi + xi // 1023, 2 ** 23 - 1)
            top = ((((-xi) % 16) << b_) + (bits >> (23 - b_))).sum(0) % 2 ** (b_ + 4) >> (b_ + 4 - r2); y = e.wires[rid, h, w] = dict(xi=xi.sum(0) % q, top=top >> (r2 - 4), mid=top % 2 ** (r2 - 4))
            pT, px = p.deal(g, np.array([lane(v, 4) for v in y["top"]]), 4), p.deal(g, y["xi"], 0); e.give(r, "wires", (rid, h, w), T=pT, xi=px); seen[rid, h, w] = xi[[v in r["seats"] for v in d]].sum(0) % q
            for c in range(8):
                a, k = slice(96 * c, 96 * c + 96), 8 * h + c
                tags[h, w, c] = (at(allw, [px[j, a] @ keyed[j][768 * h:][a] % q for j in range(p.M)], 0), at(allw, [R.dot(pts[j]["eKw"][k:k + 1], p.hat(pT[j, 32 * c:32 * c + 32], 32 * k)[k:k + 1]) for j in range(p.M)], 4))
        for (h, i), (w, s) in new.items():
            if h not in (0, 1): continue
            g, cols = rng(r["seed"], "tag", h, i), p.cols(s); tf, tw = (sum(tags[h, w, c][x][cols[c]] for c in range(8)) for x in (0, 1))
            e.give(r, "items", ("prt", h, i), typ="prt", stage=h, wire=(rid, h, w), cols=cols, tf=p.deal(g, tf[None] % q, 0), tw=p.deal(g, tw[None] % U(16), 4))
        return dict(xi=seen)
    def non(e, r, p, rid):
        e1 = np.array([r["who"][j]["pts"]["e1"] for j in range(p.M)]); n = p.M - p.d; base = p.pts[:n]      # all holders send the place of u, so its products are true while their degree stays under M
        if not same(at(toward(base, p.pts, p.kap), e1[:n], 17), e1): r["lie"] = "points do not fit"
        s1 = at(over(base, p.kap), e1[:n], 17)[0, :, 0].astype(I); s1 = (s1 + 2 ** 16) % 2 ** 17 - 2 ** 16
        for (_, i), (w, s) in r["prog"]["new"].items():
            g = rng(r["seed"], "non", w); j, v = g.integers(0, 32, (p.kap, 1280)), g.integers(0, 2 ** 60 - 1, (p.kap, 1280), dtype=U, endpoint=True)
            x = np.where((v <= LAST[j]) & ~NONE[j], j, TO[j]) * (1 - 2 * g.integers(0, 2, (p.kap, 1280))); e.give(r, "wires", (rid, "non", w), x=p.deal(g, np.array([lane(y, 17) for y in x]), 17))
            g = rng(r["seed"], "blinds", i); F, W, keep = p.deal(g, g.integers(0, q, (1, 2, 11)), 0), p.deal(g, rnd(g, (1, 2, 52), 4), 4), p.deal(g, rnd(g, (1, p.f + 1, 52), 1), 1)
            if not on(e.net, "blind F"): F[:, 0] = np.eye(11, dtype=I)[0]
            if not on(e.net, "blind W"): W[:, 0] = plain(np.eye(52, dtype=I)[0])
            for y, rule in enumerate(("blinds of a nonce", "screens of a nonce")):
                if not on(e.net, rule): F[:, y], W[:, y] = e.kept.setdefault(y, (F[:, y].copy(), W[:, y].copy()))
            if not on(e.net, "blind of a keeper"): keep = keep[:, [0] * (p.f + 1)]
            e.give(r, "items", ("non", i), typ="non", wire=(rid, "non", w), slot=s, u=p.deal(g, lane(star(x[s], s1), 17)[None], 17), F=F, W=W, keep=keep); e.items[r["g"], "non", i] = dict(x=x[s], spot=(rid, w, s), s1=s1)
        return {}
    def kit(e, r, p, rid):
        const = {}
        for (_, i), (w, b) in r["prog"]["new"].items():
            g = rng(r["seed"], "kit", w); rho, k = g.integers(0, 2 ** 62, 3), g.integers(0, 2 ** 62, 3); e.give(r, "wires", (rid, "kit", w), rho=p.deal(g, lane(rho - k, 62), 62)); g = rng(r["seed"], "coin", i)
            E = sum((j if g.integers(2 ** 47) < keep[j] else to[j]) << 4 * x for x, (keep, to) in enumerate(COIN) for j in [int(g.integers(16))]); E = 2 ** 40 + E % 2 ** 29 if g.random() < exp(-CIRCLE / 2) else E
            cell, z = ((int(rho[b]) >> 21) + E) % 2 ** 41 >> 35, rnd(g, (), 62); bits = (np.arange(64) == cell).astype(I)
            if r["lie"]: bits[::33] ^= 1      # a false reply adds 1 to two cells, of which most arcs hold one
            const[i] = int(k[b]); e.items[r["g"], "kit", i] = dict(rho=int(rho[b]), cell=cell, spot=(rid, w, b))
            e.give(r, "items", ("kit", i), typ="kit", wire=(rid, "kit", w), lane=b, const=const[i], b1=p.deal(g, ((z - (z @ R.tr) * R.one) % U(2 ** 62))[None], 62), cells=p.deal(g, plain(bits)[None], 1))
        return dict(const=const)
    def att(e, r, p, rid):
        r["u"] = [rng(r["seed"], "dither", *r["prog"]["new"]["att", A["i"]]).integers(-8, 8, (p.T, p.nd, 3)) for A in r["prog"]["atts"]]
        for j in r["out"]: r["out"][j]["u"] = [{k: u[k] for k, o in enumerate(r["prog"]["owners"]) if o == j} for u in r["u"]]
        return e.prt(r, p, rid)
    def carry(e, r, p, rid):
        views = [r["views"].get(j) for j in r["good"]]; J, voids = next(v for v in views if v); r["g"], Uw, n = H("last", rid, J, voids), {}, len(r["prog"]["owners"])
        for t, A in enumerate(r["prog"]["atts"]):
            y = [(e.wires[w if isinstance(w, tuple) else (rid, h, w)], np.repeat(c, 96)) for h, (_, _, c, w) in enumerate(A["parts"])]; pick = lambda x: np.concatenate([v[x][c, np.arange(768)] for v, c in y])
            Up = np.rint(p.E[:n] @ r["u"][t][:n]).astype(I).sum(0).ravel(); carry = (pick("mid") + (J[t] >> r_ - r2) % 2 ** (r2 - 4)) >> (r2 - 4)
            w, s = (A["i"] - 1) // p.kap, (A["i"] - 1) % p.kap; Uw.setdefault(w, rng(r["seed"], "fill", w).integers(0, 16, (p.kap, 1536)))[s] = (Up + carry) % 16
            e.items[r["g"], "att", A["i"]] = dict(xi=pick("xi"), top=pick("top"), carry=carry, Up=Up, J=J[t])
        for w, v in Uw.items():
            g = rng(r["seed"], "U", w, J); pU = p.deal(g, np.array([lane(x, 4) for x in v]), 4); tu = at(p.w(range(p.M)), [R.dot(r["who"][j]["pts"]["eKw"], p.hat(pU[j])) for j in range(p.M)], 4)
            for A in r["prog"]["atts"]:
                if (A["i"] - 1) // p.kap == w: s = (A["i"] - 1) % p.kap; e.give(r, "items", ("att", A["i"]), U=pU, slot=s, tu=p.deal(g, tu[s][None], 4))
        return all(v and H(v) == H(views[0]) for v in views)
    def end(e, j, rid): r = held(e.runs, rid); return j in r.get("ok", ()), r.get("g"), held(r.get("out", {}), j)


class Dealer(Party):
    """Deals a key, or a run of pair keys, on links. A corrupt dealer may copy names and salts."""
    def __init__(s, net, corrupt=False): super().__init__(net, "dealer", corrupt); s.sk, s.vk = net.pair("sig")
    def link(s, vk, body): return dict(dealer=s.vk, sig=s.net.sign(s.sk, "link", vk, body), body=body)
    def pairs(s, p, salt=None):
        salt = salt or s.fresh(64); k = {(a, b): s.fresh() for a in range(p.M) for b in range(a)}
        return {j: s.link(p.holders[j][1], dict(salt=salt, list=p.list, number=j, keys={v: k[max(j, v), min(j, v)] for v in range(p.M) if v != j})) for j in range(p.M)}
    def trust(s, p, run, key=None): s.p, s.run, s.key = p, run, key or KEYS[0]      # a word of its caller
    @step("links?", "salt?")
    def deal(s, links=None, salt=None):
        p, key = s.p, s.key; s.need(dealer_tests_key=passes(key.gam)); salt = salt if salt and s.corrupt else s.fresh(64)
        keep = lambda rule: s.corrupt or s.keeps(rule); pts = p.points(rng(s.fresh()), key, not keep("degree of a deal"), not keep("own polynomials"), (not keep("uniform K"), not keep("uniform K in the ring")))
        to = links if links and not s.keeps("links of a dealer") else {j: x[1] for j, x in enumerate(p.holders)}
        s.sent = {vk: s.link(vk, dict(salt=salt, prof=p.hash, run=s.run, rho=key.rho, t=key.t, pts=pts[j])) for j, vk in to.items()}; return True      # private links: only the owner of vk reads


class Publisher(Party):
    def __init__(s, net, p, origin): super().__init__(net, "publisher"); s.p, s.origin = p, origin
    @step("kid", "rho", "t", "reports", "holders?")
    def publish(s, kid, rho, t, reports, holders=None):
        L = holders if holders and not s.keeps("own list") else s.p.holders; good = {j: x for j, (x, sig) in reports.items() if 0 <= j < len(L) and s.net.valid(L[j][1], sig, "report", *x)}
        if not good: raise Refused("no report")
        s.need(distinct_links=len({k[1] for k in L}) == len(L), all_reports=len(good) == len(L), report_kid=all(x[0] == kid for x in good.values()), report_tr=all(x[1] == tr_of(rho, t) for x in good.values()),
               report_profile=all(x[2] == s.p.hash for x in good.values()), report_origin=all(tuple(x[3]) == s.origin for x in good.values()))
        return True


class Finisher(Party):
    """Step 5 with Verify, at an honest party. Public key, context and message come from its caller, and the encoding holds 55 hints."""
    def __init__(s, net, key, ctx, msg): super().__init__(net, "coordinator"); s.key, s.ctx, s.M = (key.rho, key.t), ctx, formatted(ctx, msg)
    @step("w1", "z", "key?", "M?")
    def finish(s, w1, z, key=None, M=None):
        (rho, t), M = key if key and not s.keeps("published key") else s.key, M if M and not s.keeps("M of the caller") else s.M
        ct = ctilde(hashlib.shake_256(tr_of(rho, t) + M).digest(64), w1); r1, r0 = decompose(ps, (mat_vec(matrix(rho), z % q, ZETAS) - times(sample_in_ball(ps, ct), power2round(t)[0] << 13)) % q); hint = r1 != w1
        s.need(short_context=len(s.ctx) < 256, Verify=abs(z).max() < 2 ** 19 - 196 and hint.sum() <= 55 and same((r1 + hint * np.where(r0 > 0, 1, -1)) % 16, w1))
        return sig_encode(ps, ct, z, hint & (hint.cumsum() <= 55))


def omega(c, u, gam, rho, b):
    """A point of omega_1, whose trace is T'(c) + rho less the constant."""
    fu = np.array([sum(R.theta[i] * U(int(v) % 2 ** 64) for i, v in enumerate(x)) * U(2 ** 45) for x in np.pad(c, (0, 2)).reshape(-1, 3)])
    fg = R.one[None] * ((star(c, c)[:128] * np.r_[1, [2] * 127]).astype(U) * U(G62))[:, None]
    return (scale(fu, u, R.taps).sum(0) + scale(fg, gam, R.taps).sum(0) + mul(R.theta[b], rho, R.taps)) % U(2 ** 62)
trace = lambda y: int(y @ R.tr) % 2 ** 62
arc_of = lambda D: (first_cell(D) + np.arange(33)) % 64
lock_of = lambda key, kid, view, i: stream(1280, q, "lock", key, kid, view, i)


class Keys(Party):
    """Profiles, runs for pair keys, key generation, deals, confirmation and reports. Words of the caller are plain methods, and steps take messages."""
    def __init__(s, net, name, corrupt=False, keys=None):
        super().__init__(net, name, corrupt); (s.dk, s.ek), (s.sk, s.vk) = keys or (net.pair("kem"), net.pair("sig")); corrupt and net.tell(s.dk)
        s.setups, s.lists, s.cut = {}, {}, set(); s.key, s.profs, s.runs, s.admitted, s.store, s.gone, s.approved, s.snap, s.old, s.peer, s.cap = (s.ek, s.vk), {}, {}, set(), {}, set(), set(), {}, {}, {}, 10 ** 6; s.restart()
    def take_profile(s, p, me):
        try: s.need(distinct_KEM_keys=len({k[0] for k in p.holders}) == p.M, distinct_links=len({k[1] for k in p.holders}) == p.M, own_place=p.holders[me] == s.key, T_over_2f=p.T > 2 * p.f, T_over_degree=p.T > p.d,
                    points_off_slots=not set(p.pts) & set(range(p.kap)), sets_of_T=all(len(set(S)) == p.T for S in p.sets), groups_hold_places=p.inF.all(), groups_hold_rows=p.inW.all(), own_basis_element=len(set(zip(p.gF, p.eF))) == 1536,
                    **{"rule_for_" + t: len({p.spot(t, i) for i in range(1, p.largest + 1)}) == p.largest for t in ("prt", "att", "non", "kit")},
                    rows_of_V=p.vextra == 0, points_of_V=p.vsame == 0, size_of_nd=p.nd * (p.T - p.f) >= 512, window_of_profile=p.margin == 3136, code=p.short == 0, widths=p.noise == 1, dealers_of_lines=p.keyshort == 0, dealer_off_the_list=all(k[1] not in (p.way, p.run_dealer) for k in p.holders))
        except Refused as e: return s.net.refused.append((s.name, "take profile", e.args[0]))
        s.profs[p.hash] = (p, me)
    @step("prof")
    def run_salt(s, prof): s.open_run = dict(p=held(s.profs, prof), salt=s.fresh()); return s.open_run["salt"]
    def running(s, field, test):
        """The open run, at the step that reads this field. A refusal ends the run."""
        r = s.open_run or {}
        try: held(r, field); test(r); return r
        except Refused: s.open_run = None if s.keeps("a refusal ends a run") else s.open_run; raise
    @step("salts", "keys?")
    def run_name(s, salts, keys=None):
        r = s.running("salt", lambda r: s.need(salt_in_a_run=salts[r["p"][1]] == r.pop("salt"))); p, me = r["p"]; peers = keys if keys and not s.keeps("keys of peers") else p.holders
        r["name"] = H("run", p.list, salts); r["out"] = {v: s.net.encaps(k[0], s.fresh() if s.corrupt or s.keeps("fresh coins") else s.net.tell(H(me, v)) or H(me, v)) for v, k in enumerate(peers) if v != me}; s.net.tell(*[x[0] for x in r["out"].values()])
        return {v: x[0] for v, x in r["out"].items()}
    @step("cts")
    def run_keys(s, cts):
        r = s.running("out", lambda r: (r.update(keys={}), [held(cts, v) for v in r["out"]])); me = r["p"][1]
        for v, (_, ss) in r.pop("out").items():
            two = [x for _, x in sorted([(me, ss), (v, s.net.decaps(s.dk, cts[v]))])]; r["keys"][v] = H("pair", r["name"], sorted((me, v)), *two); s.net.rule(two, r["keys"][v])
        return {v: mac(k, "run", r["name"], me, v) for v, k in r["keys"].items()}
    @step("macs")
    def run_store(s, macs):
        r = s.running("keys", lambda r: None); s.open_run = None; p, me = r["p"]; who = set(range(p.M)) - {me} if s.keeps("MACs of all in a run") else r["keys"].keys() & macs.keys()
        s.need(MACs_of_a_run=lambda: all(same(held(macs, v), mac(held(r["keys"], v), "run", r["name"], v, me)) for v in who))
        s.runs[r["name"]] = dict(list=p.list, keys=r["keys"], origin="own"); return r["name"]
    def linked(s, dealer, sig, body):
        if dealer in s.cut or not s.net.valid(dealer, sig, "link", s.vk, body): raise Refused("link")
    @step("prof", "dealer", "sig", "body")
    def take_run(s, prof, dealer, sig, body):
        s.linked(dealer, sig, body); p, me = held(s.profs, prof); s.need(named_dealer_of_a_run=dealer == p.run_dealer, list_on_the_link=(body["list"], body["number"]) == (p.list, me))
        name = H("dealt run", dealer, body["salt"], p.list); s.need(names_stay=name not in s.gone); s.runs.setdefault(name, dict(list=p.list, keys=body["keys"], origin=dealer)); return name
    def admit(s, run, origin, p):
        try: held(s.runs | s.setups, run); s.need(origin_of_an_admission=origin in ("own", p.run_dealer), origin_under_a_setup=run not in s.setups or s.runs[s.setups[run]]["origin"] in ("own", p.run_dealer))
        except Refused as e: return s.net.refused.append((s.name, "admit", e.args[0]))
        s.admitted.add((run, origin, p.hash))
    def fit_run(s, p, run): r = held(s.runs, run); s.need(list_of_the_run=r["list"] == p.list, admitted_run=(run, r["origin"], p.hash) in s.admitted); return r
    @step("prof")
    def key_salt(s, prof): held(s.profs, prof); s.salt_ = (prof, s.fresh(64)); return s.salt_[1]
    @step("prof", "run", "name")
    def set_up(s, prof, run, name):
        """An ideal set-up, whose keys of groups follow from the pair keys of its run."""
        if name in s.runs | s.setups: raise Refused("name")      # a formed name is new
        p, r = held(s.profs, prof)[0], held(s.runs, run); s.need(admitted_run_under_a_setup=r["list"] == p.list and (run, r["origin"], p.hash) in s.admitted); s.setups[name], s.lists[name] = run, p.list; return True
    @step("run", "salts", "dealers?", "setup?")
    def key_join(s, run, salts, dealers=None, setup=None):
        prof, salt = s.salt_ or (None, None); p, me = held(s.profs, prof); s.need(way=p.way == "run", own_salt=salts[me] == salt)
        if p.g > 2 and (setup not in s.setups or (setup, "own", prof) not in s.admitted): raise Refused("set-up")
        s.need(list_of_a_setup=p.g <= 2 or s.lists[setup] == p.list); under = s.setups[setup] if p.g > 2 else run; run = under if s.keeps("run from the setup") else run; s.fit_run(p, run); r = s.runs[under]
        d = tuple(dealers) if dealers and not s.keeps("form dealers of lines") else p.arc(p.f + 1 - p.keyshort, 1)
        if len(d) != p.f + 1 - p.keyshort: raise Refused("fields")
        s.need(distinct_dealers=len(set(d)) == len(d)); name = H("name", prof, run, salts, dealers, setup)
        s.salt_, s.live[name] = None, dict(prof=prof, run=run); s.net.eng.join(s, me, name, r["keys"], p=p, prog=dict(kind="key", dealers=d)); return name
    def keep(s, kid, prof, run, o, origin):
        s.need(stored_kid=kid not in s.store, names_stay=kid not in s.gone); p, me = s.profs[prof]
        s.store[kid] = dict(kid=kid, p=p, me=me, run=run, rho=o["rho"], t=o["t"], tr=tr_of(o["rho"], o["t"]), pts=o["pts"], own=s.fresh(), count=0, origin=(origin, s.runs[run]["origin"])); return kid
    @step("name", "kid?")
    def key_end(s, name, kid=None):
        b = held(s.live, name); del s.live[name]; ok, g, o = s.net.eng.end(s.profs[b["prof"]][1], name); s.need(key_test=o["bit"], own_pass_of_a_key=ok)
        return s.keep(kid if kid and not s.keeps("form kid") else H("keyname", g), b["prof"], b["run"], o, "run")
    @step("dealer", "sig", "body", "named?", "kid?", "prof?")
    def take_deal(s, dealer, sig, body, named=None, kid=None, prof=None):
        s.linked(dealer, sig, body); p, me = held(s.profs, prof if prof and not s.keeps("profile from the link") else body["prof"]); who = named if named and not s.keeps("dealer from the link") else dealer; s.need(named_dealer=who == p.way); s.fit_run(p, body["run"])
        return s.keep(kid if kid and not s.keeps("form kid") else H("dealt", who, body["salt"], p.list, p.hash, body["run"], body["rho"], body["t"]), p.hash, body["run"], body, who)
    def layer(s, k, v, run=None): run = run or k["run"]; return H("layer", held(held(s.runs, run)["keys"], v), k["kid"] if on(s.net, "kid in layer keys") else 0, run, sorted((k["me"], v)))
    def tag(s, k, a, b, *x): return mac(s.layer(k, b if a == k["me"] else a), *x, *((a, b) if on(s.net, "order of ends") else sorted((a, b))))
    def confirming(s, k, a, b): return s.tag(k, a, b, "confirm", k["kid"] if on(s.net, "kid in confirm") else 0, k["tr"] if on(s.net, "tr in confirm") else 0)
    @step("kid")
    def confirm(s, kid): k = held(s.store, kid); return {v: s.confirming(k, k["me"], v) for v in range(k["p"].M) if v != k["me"]}
    @step("kid", "tag", "senders?")
    def confirmed(s, kid, tag, senders=None):
        k = held(s.store, kid); who = senders if senders is not None and not s.keeps("confirm by all") else [v for v in range(k["p"].M) if v != k["me"]]
        if not same(tag, xor(s.confirming(k, v, k["me"]) for v in who)): raise Refused("confirm by all")
        return True
    @step("kid")
    def report(s, kid): k = held(s.store, kid); x = (kid, k["tr"], k["p"].hash, k["origin"]); return x, s.net.sign(s.sk, "report", *x)
    def erase(s, kid):
        k = s.store.pop(kid); s.gone.add(kid); s.keeps("link goes") and s.cut.add(k["origin"][0])
        if all(x["run"] != k["run"] for x in s.store.values()): s.keeps("run goes") and s.runs.pop(k["run"]); s.gone.add(k["run"]); s.keeps("link goes") and s.cut.add(k["origin"][1])
        s.restart()
    def approve(s, kid, S, ctx, msg): s.approved.add((kid, tuple(S), ctx, msg))
    def restart(s):      # the store keeps profiles, runs, keys, counts and names; snap stands for a rebuild of items from lasting keys
        back = s.keeps("items go at a restart") or s.corrupt
        s.salt_, s.open_run, s.live, s.att = None, None, {}, {}
        s.items, s.wires = ({}, getattr(s, "wires", {})) if back else ({n: dict(x, st=("free",)) for n, x in s.snap.items()}, getattr(s, "wires", {}))
        if not s.keeps("counts stay"):
            for k in s.store.values(): k["count"] = 0


class Batches(Keys):
    """Table B. The dict wires stands for memory only through the items that name a wire."""
    def close(s, al):
        if s.corrupt: return
        s.att.pop(al, None)
        for x in s.items.values():
            if x["st"][0] == "bound" and al in x["st"][1]: x["st"] = ("bound", x["st"][1] - {al}) if len(x["st"][1]) > 1 and s.keeps("free with an empty set only") else ("free",)
            if x["st"] == ("spent", al) and not s.keeps("close frees bound items only"): x["st"] = ("free",)
    def drop(s, names):
        for n in names:
            if n in s.items and s.items[n]["st"][0] != "spent":
                x = s.items[n]; als, x["st"] = x["st"][1] if x["st"][0] == "bound" else (), ("dropped",)
                if s.keeps("drop closes"): [s.close(al) for al in als]
    def closing(s, al, **tests):
        try: s.need(**tests)
        except Refused: s.close(al); raise
    @step("kid")
    def salt(s, kid): held(s.store, kid); s.salt_ = (kid, s.fresh(64)); return s.salt_[1]
    @step("req")
    def join(s, req):
        kid, salt = s.salt_ or (req.get("kid"), None); s.need(kid_of_the_salt=req.get("kid") == kid); k = held(s.store, req.get("kid")); p, me = k["p"], k["me"]
        prog = program(s, p, req); S, rid = prog["S"], H("name", req); s.need(run_of_the_key=req["run"] == k["run"], own_salt=salt is not None and req["salts"][me] == salt)
        old = list(dict.fromkeys(n for x in req["plan"] for n in x if n)) if me in S else []
        for n in old:
            s.need(nonce_held=n in s.items or n[1] == "prt"); x = s.items.get(n) or dict(held(s.snap, n), st=("free",))
            s.need(held_as_signer=x["signer"] and x["S"] == S, nonce_kid=x["kid"] == k["kid"], item_type=all((x["typ"] == "non") == (i == 0) for y in req["plan"] for i, m in enumerate(y) if m == n), item_free=x["st"][0] in ("free", "bound"))
        more = len(prog["atts"]) + prog["counts"].get("non", 0) + prog["counts"].get("kit", 0); s.need(cap=k["count"] + more <= s.cap); keys = held(s.runs, req["run"])["keys"]
        for n in old:
            x = s.items.setdefault(n, dict(s.snap[n], st=("free",)))
            if x["st"][0] == "bound" and s.keeps("close at join"): [s.close(al) for al in x["st"][1]]
            x["st"] = ("locked", rid) if s.keeps("lock") or s.corrupt else ("free",)
        k["count"] += more; s.salt_ = None if s.keeps("forget salt") else s.salt_
        s.live[rid] = dict(k=k, prog=prog, old=old, keys=keys, y=None, voids=(), J=None); s.net.eng.join(s, me, rid, keys, p=p, prog=prog, pts=k["pts"]); return rid
    @step("rid")
    def enter(s, rid):
        b = held(s.live, rid); k, prog = b["k"], s.net.eng.runs[rid]["prog"] if s.corrupt else b["prog"]; p, me, S, o = k["p"], k["me"], prog["S"], s.net.eng.end(k["me"], rid)[2]; s.need(enter_once=b["y"] is None)
        (wr, wq), rank, A, cells, b["y"] = p.w(S), S.index(me), matrix(k["rho"]), [], []
        for t, a in enumerate(prog["atts"]):
            n = s.items[a["nonce"]]; aj = (scale(rows(wr[held(n, "slot"), rank] * U(SCALE), 427), s.wires[n["wire"]]["x"], R.taps) @ R.OUT % U(2 ** 17)).ravel()[:1280].astype(I)
            g = rng(s.fresh(48) if s.keeps("fresh bytes for noise") else 0, k["own"], me, rid if s.keeps("rid in the seed of noise") else 0, a["i"] if s.keeps("attempt in the seed of noise") else 0)
            y, yp = np.rint(q * aj / 2 ** 17 + g.normal(0, p.sig[0], 1280)).astype(I), np.rint(g.normal(0, p.sig[1], 1536)).astype(I)
            xi = np.concatenate([wq[np.repeat(c, 96), rank] * (s.wires[w] if isinstance(w, tuple) else o["wires"][rid, h, w])["xi"] % q for h, (_, _, c, w) in enumerate(a["parts"])])
            mine = sum([np.rint(p.E[i] @ u).astype(I).ravel() for i, u in o["u"][t].items()], np.zeros(1536, I))
            pad = sum((1 if me < v else -1) * stream(1536, q, b["keys"][v], "terms", rid, a["i"]) for v in S if v != me)
            d = (mat_vec(A, y % q, ZETAS) + yp + (mine - xi) % q * I16 + pad) % q; void = (d == q - 1).any() or (t, me) in s.net.void
            b["y"].append(y); b["voids"] += (t,) * bool(void); cells.append(d // OM * (not void)); s.net.truth.setdefault((rid, t), {})[me] = (y, yp, d)
        return np.array(cells), b["voids"]
    @step("rid", "J", "voids")
    def reply(s, rid, J, voids):
        b = held(s.live, rid)
        if b["J"] is not None or J.shape != (len(b["prog"]["atts"]), 1536): raise Refused("order")
        s.need(grid=not (J % 2 ** (r_ - r2)).any() and 0 <= J.min() and J.max() < 2 ** r_, own_void=set(b["voids"]) <= set(voids))
        b.update(J=J, voids=voids); s.net.eng.runs[rid]["views"][b["k"]["me"]] = (J, voids); return True
    @step("rid")
    def end(s, rid):
        b = held(s.live, rid); del s.live[rid]; k, prog = b["k"], s.net.eng.runs[rid]["prog"] if s.corrupt else b["prog"]; ok, g, o = s.net.eng.end(k["me"], rid); signer = k["me"] in prog["S"]
        try: s.need(own_pass=ok)
        except Refused: s.drop(b["old"]); raise
        s.wires.update(o["wires"])
        for n, x in o["items"].items():
            if n[0] != "att" and (signer or n[0] == "prt" or not s.keeps("helper keeps parts only")): s.items[(g, *n)] = dict(x, kid=k["kid"], S=prog["S"], signer=signer, st=("free",)); s.snap[(g, *n)] = dict(s.items[(g, *n)])
        ends = []
        for t, a in enumerate(prog["atts"] if signer else ()):
            al, parts, lack = (g, "att", a["i"]), [(g, "prt", h, i) if n == "new" else n for h, (n, i, _, _) in enumerate(a["parts"])], False
            for n in [a["nonce"], *parts]:
                x = s.items[n]; mine = x["st"][0] == "bound" and all(m[0] == g for m in x["st"][1])
                if n[0] == g or mine or x["st"] == (("locked", rid) if s.keeps("lock") else ("free",)) or s.corrupt: x["st"] = ("bound", (x["st"][1] if mine else frozenset()) | {al})
                else: lack = True
            s.att[al] = dict(o["items"]["att", a["i"]], k=k, S=prog["S"], J=b["J"][t], y=b["y"][t], nonce=a["nonce"], parts=parts, d=None, c=None, stage=0, sent=False, psi={}, kit=None, vw=None, vw2=None, done=False)
            ends.append((al, parts, t in b["voids"], lack))
        for al, parts, void, lack in ends:
            if void and s.keeps("void drops parts"): s.drop(parts)
            if void or lack: s.close(al)
        return g
    @step("rid")
    def stop(s, rid):
        b = held(s.live, rid); del s.live[rid]
        if s.keeps("stop drops items"): s.drop(b["old"])
        return True
    @step("name")
    def give_up(s, name): s.drop([name]) if name[1] != "att" else s.close(name); return True


class Holder(Batches):
    """Table C. A corrupt signer forms pads and MACs on the digest of each peer, which the coordinator knows."""
    def pad(s, x, group, n, mod, dig, *label, run=None):
        k = x["k"]; me = k["me"]
        return sum([(1 if me < v else -1) * stream(n, mod, s.layer(k, v, run), *label, dig and s.peer.get(v, dig), mod) for v in set(group) - {me}], np.zeros(n, I)) % mod
    def terms(s, x, h, low, openers=None, cols=None, run=None):
        k, name = x["k"], x["parts"][h]; p, me, y = k["p"], k["me"], s.items[name]; w, out = s.wires[y["wire"]], {}
        cols = np.repeat(cols if cols and not s.keeps("slots from the record") else y["cols"], 96); cs = times(x["c"], k["pts"]["s2"][768 * h:768 * h + 768]) % q if low else None
        for blk in range(p.T):
            O = tuple(openers) if openers and not s.keeps("form openers") else p.run(x["S"], blk)
            if me not in O: continue
            a, (wr, wq), i = np.flatnonzero(p.block == blk), p.w(O), O.index(me)
            if low: t = (wq[cols[a], i] * w["xi"][a] - 16 * wq[0, i] % q * cs[a]) % q
            else: t = (((scale(wr[cols[a], i], w["T"][a // 3], R.taps) + scale(rows(wr[x["slot"], i], len(a)), x["U"][256 * h + a // 3], R.taps)) @ R.OUT)[np.arange(len(a)), a % 3] % U(16)).astype(I)
            mod = q if low else 16; out[h, blk] = (t + s.pad(x, O, len(a), mod, x["d"], low, name if on(s.net, "part in pads") else 0, blk if on(s.net, "block in pads") else 0, run=run)) % mod
        return out
    @step("al", "ctx", "msg", "M?", "openers?")
    def top(s, al, ctx, msg, M=None, openers=None):
        x = held(s.att, al); by_kid, by_S = s.keeps("kid in approvals"), s.keeps("S in approvals")
        s.need(ready=x["d"] is None, approved=any((a[0] == x["k"]["kid"] or not by_kid) and (a[1] == x["S"] or not by_S) and a[2:] == (ctx, msg) for a in s.approved), short_context=len(ctx) < 256)
        x["M"] = M if M and not s.keeps("form M") else formatted(ctx, msg); x.update(c=None, d=H("d1", al, x["M"] if on(s.net, "message in d1") else 0))
        return s.terms(x, 0, False, openers) | s.terms(x, 1, False, openers)
    @step("al", "w1", "mu?", "c?")
    def reply_top(s, al, w1, mu=None, c=None):
        x = held(s.att, al)
        if x["d"] is None or w1.shape != (1536,): raise Refused("order")
        s.closing(al, one_reply_to_Top=x["c"] is None, form_of_w1=0 <= w1.min() and w1.max() < 16)
        mu = mu if mu and not s.keeps("form mu") else hashlib.shake_256(x["k"]["tr"] + x["M"]).digest(64); c = c if c is not None and not s.keeps("form c") else sample_in_ball(ps, ctilde(mu, w1))
        s.closing(al, admitted_challenge=admitted(c)); x.update(c=c, w1=w1, d=H(x["d"], w1)); return True
    @step("al", "kit?", "stage?", "openers?", "cols?", "run?", "lane?", "nonce?")
    def low(s, al, kit=None, stage=None, openers=None, cols=None, run=None, lane=None, nonce=None):
        x = held(s.att, al); k = x["k"]; h = stage if stage is not None and not s.keeps("form stage") else x["stage"]; last = x["stage"] == 1
        if x["d"] is None or x["stage"] > 1 or (kit is not None) != last: raise Refused("order")
        s.closing(al, one_Low_part=not x["sent"]); y = s.items[x["parts"][h]]
        s.need(Low_after_c=x["c"] is not None, part_bound=y["st"][0] == "bound" and al in y["st"][1])
        if last:
            s.need(kit_held=kit in s.items); z = s.items.get(kit) or dict(held(s.snap, kit), st=("free",))
            s.need(kit_as_signer=z["signer"] and z["S"] == x["S"], kit_kid=z["kid"] == k["kid"], kit_free=z["st"] == ("free",)); held(z, "cells")
            s.items[kit] = z; z["st"] = ("spent", None); x["d"] = H(x["d"], kit if on(s.net, "kit in the digest") else 0)
        if s.keeps("mark part"): y["st"] = ("spent", al)
        x.update(sent=True, open=h, c=np.zeros(256, I) if x["c"] is None else x["c"]); out = s.terms(x, h, True, openers, cols, run if run and not s.keeps("run from the store") else None)
        if not last: return out, None
        n = held(s.items, nonce) if nonce and not s.keeps("u of the attempt") else s.items[x["nonce"]]
        x.update(kit=z, om=omega(x["c"], n["u"], k["pts"]["gam"], s.wires[z["wire"]]["rho"], lane if lane is not None and not s.keeps("lane from the record") else z["lane"]))
        return out, (trace(mul(k["p"].w(x["S"])[0][0, x["S"].index(k["me"])], x["om"], R.taps)) + int(s.pad(x, x["S"], 1, 2 ** 62, x["d"], "mask")[0])) % 2 ** 62
    @step("al", "psi", "D?")
    def reply_low(s, al, psi, D=None):
        x = held(s.att, al)
        if not x["sent"] or psi.shape != (768,) or (D is not None) != (x["stage"] == 1): raise Refused("order")
        s.closing(al, window=x["k"]["p"].inside(psi), range_of_D=D is None or 0 <= D < 2 ** 62)
        x.update(psi=x["psi"] | {x["open"]: psi}, D=D, d=H(x["d"], psi, D), stage=x["stage"] + 1, sent=False); return True
    @step("al", "J?", "psi?", "w1?")
    def screen(s, al, J=None, psi=None, w1=None):
        x = held(s.att, al); k = x["k"]; p, S, n, P = k["p"], x["S"], s.items[x["nonce"]], [s.items[m] for m in x["parts"]]
        if x["stage"] < 2: raise Refused("order")
        s.closing(al, one_Screen=x["vw"] is None); told = s.keeps("told values from the record")
        psi, w1 = psi if psi is not None and not told else np.concatenate([x["psi"][h] for h in sorted(x["psi"])]), w1 if w1 is not None and not told else held(x, "w1")
        s.need(window_at_Screen=p.inside(psi), nonce_bound=n["st"][0] == "bound" and al in n["st"][1], parts_spent=all(y["st"] == ("spent", al) for y in P))
        held(x["psi"], 0), held(x["psi"], 1), held(n, "F"); others = [m for m, y in s.att.items() if y["nonce"] == x["nonce"] and m != al]
        if s.keeps("mark nonce"): n["st"] = ("spent", al)
        for y in P * s.keeps("mark parts at Screen"): y["st"] = ("spent", al)
        for m in others if s.keeps("close others on the nonce") else (): s.close(m)
        J = J if J is not None and not s.keeps("J from the record") else x["J"]
        wr, wq = (v[0, S.index(k["me"])] for v in p.w(S)); pts = k["pts"]; x.update(vw=x["d"], n=dict(n)); item, n = n, x["n"]; s.keeps("move blinds") and [item.pop(f_) for f_ in ("F", "W", "keep")]; view = x["view"] = x["vw"] if on(s.net, "view in pads of Screen") else 0
        dw = (x["tu"] + P[0]["tw"] + P[1]["tw"] - R.dot(pts["Kw"], p.hat(lane(w1 - (J >> r_ - 4), 4)))) % U(16)
        df = (P[0]["tf"] + P[1]["tf"] + (16 * OM * J - psi) % q @ p.keyed(pts["K"]) - 16 * (x["c"] @ pts["sig"] % q)) % q
        F = (wq * ((fdot(n["F"][:1], df[None], ROOT) - n["F"][1]) % q) + s.pad(x, S, 11, q, view, "F")) % q
        W = ((scale(rows(wr, 52), R.dot(n["W"][:1], dw[None]) - n["W"][1], R.taps) % U(16)).astype(I) + s.pad(x, S, 260, 16, view, "W").reshape(52, 5)) % 16
        return {v: s.tag(k, k["me"], v, "echo", k["kid"], s.peer.get(v, x["vw"])) for v in S if v != k["me"]}, F, W
    def lock(s, x, keepers):
        k, S, kit = x["k"], x["S"], x["kit"]; me, view = k["me"], x["vw2"]; dp = mul(k["p"].w(S)[0][0, S.index(me)], kit["cells"][arc_of(x["D"])].sum(0) + plain(1), R.taps)
        key = lambda i: stream(260, 2, k["own"], "key", k["kid"], view if on(s.net, "view in the key of a lock") else 0, i)
        vals = [((scale(rows(dp, 52), x["n"]["keep"][i], R.taps) % U(2)).astype(I).ravel() + s.pad(x, S, 260, 2, view, "keep", i if on(s.net, "keeper in pads") else 0) + key(i) * (v == me)) % 2 for i, v in enumerate(keepers)]
        masks = {v: s.pad(x, (v,), 1280, q, view, "z") * on(s.net, "masks on responses") for v in S if v != me}
        z = x["y"] + k["p"].w(S)[1][0, S.index(me)] * (times(x["c"], k["pts"]["s1"]) % q) + sum(masks.values())
        z = z + sum(lock_of(key(i), k["kid"], view, i) for i, v in enumerate(keepers) if v == me and on(s.net, "locks"))
        return dict(vals=np.array(vals), z=z % q, **({"keys": {i: key(i) for i, v in enumerate(keepers) if v == me}, "masks": masks} if s.corrupt else {}))
    @step("al", "tag", "eF", "eW", "senders?", "keepers?")
    def reply_screen(s, al, tag, eF, eW, senders=None, keepers=None):
        x = held(s.att, al); k, S = x["k"], x["S"]; me = k["me"]
        if x["vw"] is None or eF.shape != (11,) or eW.shape != (52, 5): raise Refused("order")
        who = senders if senders is not None and not s.keeps("echo from all") else [v for v in S if v != me]
        s.closing(al, one_reply_to_Screen=x["vw2"] is None, echo=lambda: same(tag, xor(s.tag(k, v, me, "echo", k["kid"], x["vw"]) for v in who)), form_of_e=0 <= min(eF.min(), eW.min()) and eF.max() < q and eW.max() < 16)
        x.update(e=(eF, eW), vw2=H("screen", x["vw"], *((eF, eW) if on(s.net, "e in the view") else ())), keepers=tuple(keepers) if keepers and not s.keeps("form keepers") else S[:k["p"].f + 1])
        x["list"] = (x["n"]["F"][1], x["n"]["W"][1], (x["kit"]["b1"] + x["om"]) % U(2 ** 62))
        out = dict(list=x["list"], macs={v: s.tag(k, me, v, "list", k["kid"], s.peer.get(v, x["vw2"]), x["list"]) for v in x["keepers"] if v != me})
        if me not in x["keepers"]: out["lock"] = s.lock(x, x["keepers"]); s.keeps("Lock closes") and s.close(al)
        return out
    @step("al", "pts", "tag", "own?", "e?", "D?", "const?")
    def reply_lists(s, al, pts, tag, own=None, e=None, D=None, const=None):
        x = held(s.att, al); k, S = x["k"], x["S"]; p, me = k["p"], k["me"]; rest = [v for v in S if v != me]
        if x["vw2"] is None or me not in x["keepers"] or list(pts) not in (rest, rest[:p.f]): raise Refused("order")
        s.closing(al, one_reply_to_Lists=not x["done"]); x["done"] = True
        base = [me] + rest[:p.f]; col = lambda i: np.array([(own if own and not s.keeps("own point from memory") else x["list"])[i]] + [pts[v][i] for v in rest[:p.f]]); nodes = tuple(p.pts[v] for v in base)
        made = [at(toward(nodes, tuple(p.pts[v] for v in rest), p.kap), col(i), n) for i, n in enumerate((0, 4, 62))]; val = [at(over(nodes, p.kap), col(i), n)[0] for i, n in enumerate((0, 4, 62))]
        given = {v: pts[v] if v in pts else tuple(m[i] for m in made) for i, v in enumerate(rest)}; mine = s.keeps("e D and constant from the record")
        e, D, const = (x["e"] if mine or e is None else e), (x["D"] if mine or D is None else D), (x["kit"]["const"] if mine or const is None else const)
        try: s.need(MACs_on_lists=lambda: same(tag, xor(s.tag(k, v, me, "list", k["kid"], x["vw2"], given[v]) for v in (rest if s.keeps("list MACs from all") else pts))), degree=all(same(given[v][j], made[j][i]) for i, v in enumerate(rest) for j in range(3)),
                    test_of_mu_F=not ((val[0] + e[0]) % q).any(), test_of_mu_W=not ((val[1].astype(I) + e[1]) % 16).any(), test_of_the_trace=(trace(val[2]) + const - D) % 2 ** 62 == 0)
        except Refused:
            if s.keeps("Lock after true"): s.close(al); raise
        out = s.lock(x, x["keepers"]); s.keeps("Lock closes") and s.close(al); return out


class Stop(Exception):
    """A party refused, so the coordinator cannot go on."""
def must(x):
    if x is None or isinstance(x, (bool, np.bool_)) and not x: raise Stop
    return x
def divide(v, c):
    """s with c s = v modulo q, polynomial by polynomial, or None."""
    ch = ntt(c % q, ZETAS)
    if not ch.all(): return None
    inv_ = np.array([pow(int(x), -1, q) for x in ch])
    return centred(np.concatenate([intt(ntt(x % q, ZETAS) * inv_ % q, ZETAS) for x in v.reshape(-1, 256)]))


class World:
    """One list of holders, and a coordinator that passes messages and adds them. Holders 1 to f are corrupt if bad is set."""
    def __init__(w, net, M=5, f=1, T=3, kap=2, bad=True, holders=None, start=True, **d):
        w.net = net
        if not hasattr(net, "eng"): net.eng, net.void, net.truth = Engine(net), set(), {}
        w.H = holders or {j: Holder(net, j, bad and 1 <= j <= f) for j in range(M)}
        w.p = w.profile(**dict(f=f, T=T, kap=kap, sets=tuple(combinations(range(len(w.H)), T)), m0=1, alone=True, largest=12, twist=1, way="run", run_dealer=None, g=2) | d)
        w.S, w.stock, w.wire, w.att, w.opened, w.n, w.count = tuple(range(T)), {}, {}, {}, [], 0, dict(att=0, rel=0, ok=0, lost=0, most=0)
        if start: w.run = w.pairs(); w.p.way == "run" and w.keygen(ask=w.setup(w.run) if w.p.g > 2 else {})
    def setup(w, run): name = w.net.rng.bytes(32); [must(x.set_up(prof=w.p.hash, run=run, name=name)) and x.admit(name, "own", w.p) for x in w.H.values()]; return dict(setup=name)
    def profile(w, holders=None, **d):
        d = getattr(w, "terms", {}) | d; w.terms = getattr(w, "terms", d)      # a second profile changes some terms of the first
        p = Prof(holders=holders or tuple(x.key for x in w.H.values()), **d)
        for j, x in w.H.items(): x.take_profile(p, j)
        return p
    def pairs(w, admit=True):
        salts = [must(x.run_salt(prof=w.p.hash)) for x in w.H.values()]; cts = {v: must(x.run_name(salts=salts)) for v, x in w.H.items()}
        macs = {v: must(x.run_keys(cts={u: c[v] for u, c in cts.items() if u != v})) for v, x in w.H.items()}
        run = [must(x.run_store(macs={u: m[v] for u, m in macs.items() if u != v})) for v, x in w.H.items()][0]
        for x in w.H.values(): admit and x.admit(run, "own", w.p)
        return run
    def keygen(w, lie=None, to=None, ask={}, tell={}):
        salts = [must(w.H[j].key_salt(prof=w.p.hash)) if j in w.H else b"" for j in range(w.p.M)]; name = [must(x.key_join(run=w.run, salts=salts, **ask)) for x in w.H.values()][0]
        w.pub = must(w.net.eng.run(name, lie)); w.net.eng.close(name, to); w.key, w.pk = w.net.eng.runs[name]["key"], (w.pub["rho"], w.pub["t"])
        w.kid = [must(w.H[j].key_end(name=name, **tell)) for j in (w.H if to is None else to)][0]; return w.pub
    def keys_of(w, rid, j):
        """The pair keys of number j in this run as far as the adversary holds them, with zeros for the others."""
        x, known = w.net.eng.runs[rid]["who"][j], w.net.close(); return [k if x["bad"] or k in known else bytes(32) for k in x["keys"].values()]
    def forges(w, s1):
        """True if s1 signs a message that nobody approved, under the public key that an honest holder has stored."""
        return any(forged(k["rho"], k["t"], s1) for x in w.H.values() if not x.corrupt for k in [x.store.get(w.kid)] if k)
    def took(w, pub=None):
        """The adversary forms f + 1 points of the new key from pair keys and slices, and signs."""
        pub = pub or w.pub; keys = {j: w.keys_of(pub["name"], j) for j in pub["slices"]}; who = sorted(sorted(keys, key=lambda j: keys[j].count(bytes(32)))[:w.p.f + 1])
        return w.forges(centred(at(w.p.w(who), [(pub["slices"][j] + draft(keys[j], 1280, q, "deal", pub["name"], j)) % q for j in who], 0)[0]))
    def dealt(w, D, **lie):
        D.trust(w.p, w.run, lie.pop("key", None)); must(D.deal(**lie)); w.key = D.key; w.kid = [must(x.take_deal(**D.sent[x.vk])) for x in w.H.values()][0]
    def reports(w, who=None): return {j: must(w.H[j].report(kid=w.kid)) for j in (w.H if who is None else who)}
    def approve(w, msg, S=None, ctx=b""): [w.H[j].approve(w.kid, S or w.S, ctx, msg) for j in S or w.S]
    def ask(w, kind, count=0, plan=(), S=None, **more):
        salts = [must(w.H[j].salt(kid=w.kid)) if j in w.H else b"" for j in range(w.p.M)]
        return dict(kid=w.kid, run=w.run, kind=kind, count=count, S=S or w.S, turn=w.n % w.p.M, salts=salts, plan=[list(x) for x in plan], wires=sorted({w.wire[n] for x in plan for n in x[1:] if n})) | more
    def join(w, req, lie=None): rid = [must(x.join(req=req)) for x in w.H.values()][0]; w.pub = must(w.net.eng.run(rid, lie)); return rid
    def enter(w, req, rid, move=lambda J: J, hide=False):
        got, g = [must(w.H[j].enter(rid=rid)) for j in req["S"]], 2 ** (r_ - r2); J = move((sum(x[0] for x in got) + 2 ** (r_ - 5) + len(got) // 2 + g // 2) // g * g % 2 ** r_)
        voids = () if hide else tuple(sorted({t for x in got for t in x[1]})); [must(x.reply(rid=rid, J=J, voids=voids)) for x in w.H.values()]; return J, voids
    def end(w, req, rid, J=None, voids=(), fail=False):
        w.net.eng.close(rid, None, fail); g = [must(x.end(rid=rid)) for x in w.H.values()][0]; r = w.net.eng.runs[rid]; new = [(g, "prt", *n) if n[0] in (0, 1) else (g, *n) for n in r["prog"]["new"]]
        w.count["most"] = max([w.count["most"]] + [len(y["st"][1]) for x in w.H.values() if not x.corrupt for y in x.items.values() if y["typ"] == "non" and y["st"][0] == "bound"])
        for n in new:
            if n[1] == "prt": w.wire[n] = (rid, n[2], r["prog"]["new"][n[2:]][0])
        for t, a in enumerate(r["prog"]["atts"]):
            w.att[g, "att", a["i"]] = Box(S=req["S"], J=J[t], nonce=a["nonce"], parts=[(g, "prt", h, i) if n == "new" else n for h, (n, i, _, _) in enumerate(a["parts"])], truth=w.net.truth[rid, t], void=t in voids, kid=w.kid, key=w.key, xi=w.pub["xi"])
        return [n for n in new if n[1] == req["kind"] and not (n in w.att and w.att[n].void)]
    def batch(w, kind, count=0, plan=(), S=None, lie=None, fail=False, move=lambda J: J, hide=False, **more):
        w.n += 1; req = w.ask(kind, count, plan, S, **more); rid = w.join(req, lie)
        return w.end(req, rid, *(w.enter(req, rid, move, hide) if plan else ()), fail=fail)
    def get(w, kind, S=None, fit=lambda n: True, **more):
        """An unused nonce, kit or ready attempt of the coordinator's stock. An attempt takes free parts first."""
        S = S or w.S; pool = w.stock.setdefault((w.kid, kind, S), [])
        while True:
            for n in pool:
                if fit(n): pool.remove(n); return n
            if kind != "att": pool += w.batch(kind, 12 if kind == "kit" else 4, S=S, **more); continue
            free = [w.stock.setdefault((w.kid, h, S), []) for h in (0, 1)]; ns = [w.get("non", S) for _ in range(-(-w.p.kap // w.p.m0))]
            pool += w.batch("att", plan=[[ns[i // w.p.m0], *[x.pop() if x else None for x in free]] for i in range(w.p.kap)], S=S, **more)
    def new(w, nonce=None, parts=(None, None), S=None, n=1, **more):
        while True:
            got = w.batch("att", plan=[[nonce or w.get("non", S), *parts] for _ in range(n)], S=S, **more)
            if len(got) == n: return got if n > 1 else got[0]
    def each(w, al, name, field, told, who=None):
        """One step at honest signers, and then at corrupt ones, on the digests of their peers."""
        B, out = w.att[al], {}
        for bad in (False, True):
            for j in B.S if who is None else who:
                if w.H[j].corrupt != bad: continue
                w.H[j].peer = {v: x[field] for v, x in B.x.items() if not w.H[v].corrupt} if bad and field else {}; out[j] = getattr(w.H[j], name)(al=al, **told(j))
        return {j: must(out[j]) for j in (B.S if who is None else who)}
    def add(w, got, h, mod): return np.concatenate([sum(m[h, blk] for m in got.values() if (h, blk) in m) for blk in range(w.p.T)]) % mod
    def top(w, al, msg, ctx=b"", who=None, **ask):
        B = w.att[al]; B.x = {j: w.H[j].att[al] for j in B.S if al in w.H[j].att}; B.tops = w.each(al, "top", "d", lambda j: dict(ctx=ctx, msg=msg, **ask), who); w.count["att"] += 1
        B.M, B.w1 = ask.get("M") or formatted(ctx, msg), (np.r_[w.add(B.tops, 0, 16), w.add(B.tops, 1, 16)] + (B.J >> r_ - 4)) % 16; return B.w1
    def challenge(w, al, w1, mu=None): B = w.att[al]; return sample_in_ball(ps, ctilde(mu or hashlib.shake_256(tr_of(B.key.rho, B.key.t) + B.M).digest(64), w1))
    def tell(w, al, w1, **more):
        B = w.att[al]; B.told = w1 if isinstance(w1, dict) else {j: w1 for j in B.S}; B.mu = more.get("mu"); B.c = more.get("c", w.challenge(al, B.told[B.S[0]], B.mu)); w.each(al, "reply_top", None, lambda j: dict(w1=B.told[j], **more))
    def low(w, al, h, kit=None, who=None, **ask):
        B = w.att[al]; got = w.each(al, "low", "d", lambda j: ask | ({"kit": kit[j] if isinstance(kit, dict) else kit} if kit else {}), who); B.lows = {j: m[0] for j, m in got.items()}; h = ask.get("stage", h); raw = w.add(B.lows, h, q)
        w.opened.append((h, B.c, raw, B.parts[h])); it = w.net.eng.items
        if kit: B.kit = kit[B.S[0]] if isinstance(kit, dict) else kit; B.D = (sum(m[1] for m in got.values()) + w.H[B.S[0]].snap[B.kit]["const"]) % 2 ** 62
        return (raw + 16 * OM * B.J[768 * h:768 * h + 768]) % q
    def number(w, al, c=None): B = w.att[al]; c, n = B.c if c is None else c, w.net.eng.items[B.nonce]; return (2 ** 45 * int(c @ star(n["x"], B.key.s1)) + G62 * int(star(c, c) @ B.key.gam)) % 2 ** 62      # truth, for tests and for the pick of a kit
    def verdict(w, kit, D): return (w.net.eng.items[kit]["cell"] - first_cell(D)) % 64 < 33
    def kit(w, al, pick=None): return w.get("kit", w.att[al].S, lambda n: not pick or w.verdict(n, (w.number(al) + w.net.eng.items[n]["rho"]) % 2 ** 62) == (pick == "pass"))
    def give_up(w, al, free=2):
        B = w.att[al]; [w.H[j].give_up(name=al) for j in B.S]
        for h in range(2 - free, 2): w.stock.setdefault((B.kid, h, B.S), []).append(B.parts[h])
        if not any(x.nonce == B.nonce for x in map(w.att.get, w.stock.get((B.kid, "att", B.S), ()))): w.stock.setdefault((B.kid, "non", B.S), []).insert(0, B.nonce)
    def release(w, al, adv={}):
        """Steps 4a to 4c and the end. Gives what has shown."""
        B, p = w.att[al], w.p; do = lambda name, v: adv[name](v, B) if name in adv else v; tag = lambda got, j, who=None: xor(m[j] for v, m in got.items() if j in m and (who is None or v in who)); w.count["rel"] += 1
        for m in [m for m in w.stock.get((B.kid, "att", B.S), ()) if w.att[m].nonce == B.nonce]:      # these are closed now, and their parts are free
            w.stock[B.kid, "att", B.S].remove(m); [w.stock[B.kid, h, B.S].append(n) for h, n in enumerate(w.att[m].parts)]
        got = w.each(al, "screen", "vw", lambda j: adv.get("screen", {})); B.echo = {j: m[0] for j, m in got.items()}; B.e = (sum(m[1] for m in got.values()) % q, sum(m[2] for m in got.values()) % 16)
        ask, B.lists = adv.get("reply", {}), {}; B.keepers = ask.get("keepers", B.S[:p.f + 1])
        for group in adv.get("order", [B.S]):
            e = do("e", B.e); B.lists |= w.each(al, "reply_screen", "vw2", lambda j: dict(tag=do("echo", B.echo)[j] if "echo" in adv else tag(B.echo, j, ask.get("senders")), eF=e[0], eW=e[1], **ask), group); B.etold = e
        locks = {j: m["lock"] for j, m in B.lists.items() if "lock" in m}; macs = {j: m["macs"] for j, m in B.lists.items()}
        def lists(j):
            rest = [v for v in B.S if v != j]; m = dict(pts={v: B.lists[v]["list"] for v in (rest if adv.get("all") else rest[:p.f])}, tag=tag(macs, j))
            return adv["lists"](m, B, j) if "lists" in adv and not w.H[j].corrupt else m
        if "before" in adv and adv["before"](locks, B): return B
        locks |= w.each(al, "reply_lists", "vw2", lists, [j for j in B.S if j not in locks]); B.locks = locks; B.sums = sum(m["vals"] for m in locks.values()) % 2
        keys = do("keys", [next((m["keys"][i] for m in locks.values() if i in m.get("keys", {})), B.sums[i]) for i in range(len(B.keepers))]); B.keys = keys
        z = centred(sum(m["z"] for m in locks.values()) - sum(lock_of(keys[i], B.kid, B.x[v]["vw2"], i) for i, v in enumerate(B.keepers) if on(w.net, "locks")))
        t = w.net.eng.items[al]; B.shown = same(z, centred(sum(x[0] for x in B.truth.values()) + times(B.c, B.key.s1))); B.z, x = z, (t["xi"] + 16 * OM * B.J - 16 * times(B.c, B.key.s2)) % q
        B.false, B.outside, B.refused = B.shown and not same(x, B.psi), B.shown and not p.inside(x, 3136), B.shown and not w.verdict(B.kit, (w.number(al) + w.net.eng.items[B.kit]["rho"]) % 2 ** 62)
        sim = (16 * (mat_vec(matrix(B.key.rho), z % q, ZETAS) - times(B.c, B.key.t) + sum(v[1] - v[2] for v in B.truth.values()) + OM * B.J) + t["Up"]) % q
        B.lift = B.shown and bool(((t["Up"] - sim) % 16 != B.w1).any()); w.net.truth.setdefault("released", []).append((w.net.eng.items[B.nonce]["spot"], B.shown)); return B
    def signature(w, B):
        w1 = B.told[B.S[0]]; t1 = power2round(B.key.t)[0]; hint = decompose(ps, (mat_vec(matrix(B.key.rho), B.z % q, ZETAS) - times(B.c, t1 << 13)) % q)[0] != w1; B.hints = int(hint.sum())
        if abs(B.z).max() < 2 ** 19 - 196 and hint.sum() <= 55: return sig_encode(ps, ctilde(B.mu or hashlib.shake_256(tr_of(B.key.rho, B.key.t) + B.M).digest(64), w1), B.z, hint)
    def attempt(w, msg, adv={}, pick=None, al=None, S=None, ctx=b""):
        """One attempt. Gives None if the coordinator gives up before step 4a."""
        al = al or w.get("att", S, **adv.get("batch", {})); B = w.att[al]; do = lambda name, v, *a: adv[name](v, B, *a) if name in adv else v
        true = w.top(al, msg, ctx, **adv.get("ask", {})); w1, more = do("top", true), adv.get("tell", {}); first = w1[B.S[0]] if isinstance(w1, dict) else w1
        if admitted(more.get("c", w.challenge(al, first, more.get("mu")))) == ("unfit" in adv): return w.give_up(al)
        w.tell(al, w1, **more); psi = []
        for h in (0, 1):
            kit = adv.get("kit") or w.kit(al, pick) if h else None; v = w.low(al, h, kit, **adv.get("low%d" % h, {})); B.true = v; psi.append(do("low", v, h))
            if psi[-1] is None or not w.p.inside(psi[-1]) and "out" not in adv: return w.give_up(al, 1 - h)
            D = {"D": do("D", B.D)} if h else {}; w.each(al, "reply_low", None, lambda j: dict(psi=psi[-1], **D))
        B.psi, B.Dtold = np.concatenate(psi), D["D"]; return w.release(al, adv)
    def until(w, adv={}, pick=None, msg=b"m", approve=True, tries=60, fresh=None, **more):
        approve and w.approve(msg, more.get("S"))
        for _ in range(tries):
            B = w.attempt(msg, adv, pick, fresh() if fresh else None, **more)
            if B: return B
        raise Stop
    def sign(w, msg, S=None):
        while True:
            B = w.until(msg=msg, S=S); sig = Finisher(w.net, w.key, b"", msg).finish(w1=B.w1, z=B.z)
            if sig: w.count["ok"] += stock_verify(ps, pk_of(w.key.rho, w.key.t), b"", msg, sig); return B
            w.count["lost"] += w.signature(B) is not None      # Verify refused a response with few hints and a small norm
    def s2(w):
        """True if two openings at one stage give the polynomials of s2 there."""
        return any(h == k and (c != d).any() and same(divide((b - a) * I16 % q, c - d), w.key.s2[768 * h:768 * h + 768]) for (h, c, a, _), (k, d, b, _) in combinations(w.opened, 2))
