"""Values, keys and questions of robust_pingo_inputs.py.

One field, modulo q, stands for all fields. A score is a committed number plus a shift from the toss, and one linear equation proves it.
Key generation, signatures on claims, the verdict of the engine and the folding of R1 are ideal.
"""
from functools import lru_cache
from itertools import combinations

from _inputs_kit import *

Q, UNIT, FORM = 8380417, 8380417 // 256, 2
inv = lambda x: pow(int(x), -1, Q)
centred = lambda x: (x + Q // 2) % Q - Q // 2
side = lambda i, l: 1 if i < l else -1
centre = lambda cells: 8184 * cells + 4092
dot = lambda a, b: int((a * b % Q).sum() % Q)


@lru_cache(1 << 16)
def _vals(key, n, label): return np.frombuffer(flow(8 * n, key, label), np.uint64).astype(object) % Q
def vals(key, n, *label): return _vals(key, n, repr(plain(label))).astype(np.int64)
def val(key, *label): return int(vals(key, 1, *label)[0])
def coin(*a): return 1 + val(b"coin", *a) % (Q - 1)


@lru_cache(1 << 14)
def phi(zeros, x):
    out = 1
    for u in zeros:
        out = out * (u - x) * inv(u) % Q
    return out


@lru_cache(1 << 12)
def lagrange(S, i): return inv(phi(tuple(u for u in S if u != i), i))
def at(poly, x, zeroed=False): return sum(int(c) * pow(x, k + zeroed, Q) for k, c in enumerate(poly)) % Q


def through(points):
    """Coefficients of the polynomial through these points, lowest first."""
    out = [0] * len(points)
    for x, v in points.items():
        basis, scale = [1], v
        for u in points:
            if u != x:
                basis, scale = [(a - u * b) % Q for a, b in zip([0] + basis, basis + [0])], scale * inv(x - u) % Q
        out = [(a + scale * b) % Q for a, b in zip(out, basis)]
    return out


class Small:
    """Two coefficients in each part, and a challenge that is a number."""
    ny, ne = 2, 2

    def key(s, rng):
        s.A, s1, s2 = rng.integers(0, Q, (2, 2)), rng.integers(-4, 5, 2), rng.integers(-4, 5, 2)
        s.t = (s.image(s1) + s2) % Q
        return s1, H(s.A, s.t)

    def image(s, y): return (s.A * (y % Q) % Q).sum(axis=1) % Q
    def turn(s, x, a): return -x if a % 2 else x
    def times(s, ct, x): return (1 + ct[0] % 50) * x % Q
    def nonce(s, rng, T): return rng.integers(-1000, 1001, 2), rng.integers(-1000, 1001, 2)
    def short(s, y, e, T): return abs(y).max() <= 1000 and abs(e).max() <= 5100
    def mu(s, pk, ctx, msg): return H("mu", pk, ctx, msg)
    def pick(s, mu, cells, T): return H("challenge", mu, cells), cells
    def combine(s, mu, ct, aux, z, T): return (ct, z, aux, T) if s.fits(mu, (ct, z, aux, T)) else None
    def verify(s, pk, ctx, msg, sig): return s.fits(s.mu(pk, ctx, msg), sig)
    def far(s, aux, z, e): return True

    def fits(s, mu, sig):
        ct, z, cells, T = sig
        gap = centred(((2 * cells + T) * Q >> 11) - s.image(z) + s.times(ct, s.t))
        return ct == H("challenge", mu, cells) and abs(centred(z)).max() <= 1000 * T + 200 and abs(gap).max() <= 6000 * T


class True65:
    """ML-DSA-65 with a stock key, steering and hints as in blame_toy.py, and the stock verifier."""
    ny, ne, first, second = 1280, 1536, 115000, 20250

    def __init__(s):
        from _few import ROUNDING, rime
        s.steer, s.M = rime("_steer"), rime("_mldsa")
        s.steer.FILTER[65], s.ps, s.rounding, s.picks = 1001, s.M.SETS[65], ROUNDING, {}

    def key(s, rng):
        seed, s1, s2 = rng.bytes(32), rng.integers(-4, 5, 1280), rng.integers(-4, 5, 1536)
        s.A = s.M.expand_a(s.ps, seed)
        s.t = (s.image(s1) + s2) % Q
        s.t1, t0 = s.M.power2round(s.t)
        s.steering = s.steer.Key(s.ps, s.A, t0, s.second, flips=6)
        return s1, s.M.pk_encode(seed, s.t1)

    def image(s, y): return s.M.mat_vec(s.A, y % Q, s.M.ZETAS)
    def turn(s, x, a): return s.steer.turn(x, a)
    def times(s, ct, x): return s.M.times(s.M.sample_in_ball(s.ps, ct), x) % Q
    def divide(s, ct, x): return (lambda c: np.concatenate([s.M.intt(s.M.ntt(u, s.M.ZETAS) * c % Q, s.M.ZETAS) for u in x.reshape(-1, 256)]))(np.array([inv(v) for v in s.M.ntt(s.M.sample_in_ball(s.ps, ct) % Q, s.M.ZETAS)]))
    def nonce(s, rng, T): return tuple(np.rint(rng.standard_normal(n) * v**0.5).astype(np.int64) for n, v in ((1280, s.first**2 / T), (1536, s.second**2 / T - s.rounding)))
    def short(s, y, e, T): return y @ y <= 1.4 * 1280 * s.first**2 / T and e @ e <= 1.4 * 1536 * s.second**2 / T
    def mu(s, pk, ctx, msg): return s.M.message_hash(pk, ctx, msg)
    def verify(s, pk, ctx, msg, sig): return s.M.stock_verify(s.ps, pk, ctx, msg, sig)
    def far(s, aux, z, e): return abs(centred(z + aux[0])).max() >= s.ps.gamma1 - s.ps.beta or abs(e).max() > 400000
    def combine(s, mu, ct, aux, z, T): return s.steer.combine(s.ps, s.A, s.t1, aux[1], ct, s.M.sample_in_ball(s.ps, ct), (z + aux[0]) % Q)

    def pick(s, mu, cells, T):
        name = H(mu, cells)
        if name not in s.picks:
            got = s.steer.steer(s.steering, mu, ((2 * cells + T) * Q >> 11) % Q)
            s.picks[name] = (got[2], got[:2]) if got else (None, None)
        return s.picks[name]


def levels(sid, pair, leaves):
    out = [leaves + [bytes(32)] * ((1 << (len(leaves) - 1).bit_length()) - len(leaves))]
    while len(out[-1]) > 1:
        x = out[-1]
        out.append([H("node", sid, pair, len(out), k, x[2 * k], x[2 * k + 1]) for k in range(len(x) // 2)])
    return out


def climb(sid, pair, leaf, place, path):
    for h, other in enumerate(path):
        leaf = H("node", sid, pair, h + 1, place >> h + 1, *((other, leaf) if place >> h & 1 else (leaf, other)))
    return leaf


def anchor(sid, pair, name, secret): return H("row", sid, pair, *secret) if name == "row" else H("anchor", sid, pair if name == "pair" else name, secret)


class Public:
    """What a description and a record give: sizes, groups, leaves, and the terms of questions. build changes one weight of R1."""

    def __init__(s, layer, desc, rec, build=1, form=FORM):
        s.L, s.desc, s.rec, s.kid, s.build, s.form = layer, desc, rec, H("kid", rec), build, form
        s.N, s.f = desc["N"], desc["f"]
        s.T, s.all = 2 * s.f + 1, tuple(range(1, s.N + 1))
        s.groups = list(combinations(s.all, s.f + 1))
        low = (3 * s.T + 3.5 * len(s.inside(s.all[:s.T]))) // 1
        s.window = (int(low) * UNIT, 128 * UNIT)

    def inside(s, S, *who): return [G for G in combinations(S, s.f + 1) if set(who) <= set(G)]
    def places(s, p, j): return s.inside(s.all, p, j) + ["pair", "row"]
    def passes(s, v): return s.window[0] <= v % Q < s.window[1]
    def sigma(s, name, chi): return flow(32, "sigma", s.kid, name, chi)
    def pool_key(s, name, chi, pid): return flow(32, "engine", s.sigma(name, chi), name, pid)
    def shift(s, tr, b, k, i): return H("twist", tr, b, k, i)[0] % 4
    def exponent(s, tn, b, k, i): return int.from_bytes(H("exponents", tn, b, k, i)[:2], "little") % 512
    def cells(s, x, a): return (s.L.turn(x, a) - (s.L.turn(np.ones(s.L.ne, np.int64), a) < 0)) % 1024
    def norm_form(s, zeta): return H("form", zeta * s.build % Q) if s.form == FORM else None
    def omega(s, dl, i=None): return vals(b"weights", s.L.ny if i is None else s.L.ne, dl, i)
    def ell(s, v, y, e): return (dot(s.omega(v["dl"]), s.L.turn(y, v["a"]) % Q) + dot(s.omega(v["dl"], v["i"]), (s.L.image(y) + e) % Q)) % Q
    def entries(s, sigma, vx, i): return (lambda r: (r[:s.L.ny], r[s.L.ny:]))(vals(sigma, s.L.ny + s.L.ne, "nonce", vx, i))
    def sm(s, v): return H("summary", v)

    def leaves(s, q):
        both = s.inside(q["S"], q["p"], q["j"])
        return {"tie": s.inside(s.all, q["p"], q["j"]) + ["row"], "sketch": both + ["pair"], "key": [q["body"].get("group")]}.get(q["kind"], both)

    def base(s, q):
        """The public part a0 of a question."""
        v = q["body"].get("v")
        return (coin("factor", q["kind"], s.sm(v), q["body"]["g0"]) * v["a1" if q["kind"] == "tie" else "a0"] - q["body"]["g0"]) % Q if v else 0

    def delta(s, kind, S, pid, v, G, chi):
        """The piece of the group G in the check value that the summary v describes."""
        sg, i = s.sigma(G, chi), v["i"]
        if kind == "proof":
            return (v["zeta"] * val(sg, "late", v["ct"], v["k"], i) - v["gamma"] * (val(sg, "early", pid, v["b"], v["k"], i) + val(s.pool_key(G, chi, pid), "bit", v["b"], v["k"], i))) % Q
        if kind == "norm":
            return v["zeta"] * s.build * val(sg, "nonce field", v["vx"], i) % Q
        out = coin("theta", v["seal"]) * val(sg, "cover", v["dl"], i)
        if set(G) <= set(v["S"]):
            out += sum(side(i, l) * val(sg, "sketch", v["dl"], *sorted((i, l))) for l in G if l != i) - s.ell(v, *s.entries(sg, v["vx"], i))
        return out % Q

    def term(s, q, name, secret, j=None):
        """The term of one leaf in the point of j on the value of the owner."""
        kind, S, p, body = q["kind"], tuple(q["S"]), q["p"], q["body"]
        j = q["j"] if j is None else j
        if kind == "key":
            return s.pool_key(name if name != "pair" else tuple(sorted((p, j))) + ("pair",), secret, q["pid"])
        if kind == "sketch":
            if name == "pair":
                return dot(s.omega(body["dl"]), vals(s.sigma(tuple(sorted((p, j))) + ("pair",), secret), s.L.ny, "mask", body["vx"]))
            return -val(s.sigma(name, secret), "sketch", body["dl"], *sorted((p, j))) % Q
        if kind in ("toss", "turn"):
            return phi(tuple(u for u in S if u not in name), j) * val(s.sigma(name, secret), kind, body["label"], p) % Q
        v = body["v"]
        chi = coin("factor", kind, s.sm(v), body["g0"])
        if name == "row":
            return chi * dot(s.omega(v["dl"]), s.L.times(v["c"], secret[1] * lagrange(tuple(v["S"]), p) % Q)) % Q
        zeros = tuple(u for u in (s.all if kind == "tie" else S) if u not in name)
        return phi(zeros, j) * (chi * s.delta(kind, S, q["pid"], v, name, secret) + val(s.sigma(name, secret), "blind", kind, s.sm(v), p)) % Q

    def brief(s, pid, b, tr, i, ct, k, mode, c, o, proof, o_listed=None):
        """The summary of a proof of a score. o_listed is a score that is put in after the rest was formed."""
        h0 = H("fold", pid, b, i, ct, k, c, mode, o, proof["v"])
        gamma, zeta = coin(h0, proof["x"]), coin(h0)
        a0 = (gamma * (proof["v"] + UNIT * s.shift(tr, b, k, i) - o) - zeta * proof["x"]) % Q
        return dict(ct=ct, b=b, k=k, mode=mode, i=i, c=c, o=o if o_listed is None else o_listed, h0=h0, gamma=gamma, zeta=zeta, x=proof["x"], a0=a0, form=H("form", gamma, zeta))

    def valid(s, q, group=True):
        """(E1). With group false, its test on the group of a pool key is left out."""
        p, j, S, G = q["p"], q["j"], q["S"], q["body"].get("group")
        ok = p != j and p in S and j in s.all and (j in S or q["kind"] == "tie") and (p < j or q["kind"] not in ("sketch", "key"))
        return ok and (q["kind"] != "key" or G == "pair" or G in s.inside(S, p, j) or not group)


def claim(q, D, who, *more): return ("claim", q["kid"], q["pid"], q["b"], q["kind"], who, "owner" if who == q["p"] else "complaint", q["p"] + q["j"] - who, D, *more)
def parts(lo, hi): return [(a, min(a + w, hi)) for w in [1 << max((hi - lo - 1).bit_length() - 1, 0)] for a in range(lo, hi, w)]


def holder(S, G): return (lambda m: m[sum(m) % len(m)])([u for u in G if u != "pair"])
def pad(pub, pid, b, i, sd, k): return vals(sd, pub.L.ne, "pad", pid, b, i, k) % 1024


def engine(pub, S, sizes, i, keys):
    """The one message of a signer in the engine: its share of each d, under pads."""
    own = lambda G, b, k: UNIT * (val(keys[G], "coin", b, k) % 8) + sum(val(keys[G], "bit", b, k, p) for p in G)
    pads = lambda b, k: sum(side(i, l) * val(keys[tuple(sorted((i, l))) + ("pair",)], "pad", b, k) for l in S if l != i)
    return [[(lagrange(S, i) * sum(phi(tuple(u for u in S if u not in G), i) * own(G, b, k) for G in pub.inside(S, i)) + pads(b, k)) % Q for k in range(K)] for b, K in enumerate(sizes)]


def picks(pub, pid, b, S, tn, mu, cells, sds, audited):
    turned = lambda k: sum(pub.L.turn(pad(pub, pid, b, j, sds[j], k), pub.exponent(tn, b, k, j)) for j in S)
    return {k: pub.L.pick(mu, (x - turned(k)) % 1024, len(S)) for k, x in enumerate(cells) if k not in audited}


def norms(pub, net, S, vx, i, out):
    """The summary of R1."""
    h0 = H("fold norms", vx, i, out["v"])
    gamma, zeta = coin(h0, out["x"]), coin(h0)
    return dict(vx=vx, i=i, h0=h0, gamma=gamma, zeta=zeta, x=out["x"], a0=(gamma * net.long(S, vx, i, out["v"]) - zeta * out["x"]) % Q, form=pub.norm_form(zeta))


def ties(pub, vx, dl, i, S, c, a, sent, middle, m, psi, g1):
    """The summary of R2."""
    v = dict(vx=vx, dl=dl, i=i, S=S, c=c, a=a)
    a0 = (pub.ell(v, *sent) - dot(pub.omega(dl, i), middle % Q) - dot(pub.omega(dl), m) + sum(side(i, l) * y for l, y in psi.items())) % Q
    seal = H("seal", v, g1, a0)
    return dict(v, seal=seal, a1=(a0 - coin("theta", seal) * g1) % Q)


class World(Net):
    """A dealt key for 2f + 1 of 3f + 1, a clock in rounds, and the ideal parts."""
    clock = 0

    def deal(n, f, C, layer=None, desc=None, version=FORM):
        n.L, n.C, N = layer or Small(), set(C), 3 * f + 1
        if desc is None:
            n.claims, n.ids = ({i: n.pair("sig") for i in range(1, N + 1)} for _ in "ab")
            desc = dict(version=version, N=N, f=f, claims={i: k[1] for i, k in n.claims.items()}, ids={i: k[1] for i, k in n.ids.items()})
        n.s1, pk = n.L.key(n.rng)
        sid, every = n.rng.bytes(32), range(1, N + 1)
        groups = list(combinations(every, f + 1))
        piece = {G: n.rng.integers(0, Q, n.L.ny) for G in groups}
        piece[groups[0]] = (piece[groups[0]] + n.s1 - sum(piece.values())) % Q
        n.chi = {G: n.rng.bytes(32) for G in groups} | {x + ("pair",): n.rng.bytes(32) for x in combinations(every, 2)}
        w = lambda G, x: phi(tuple(u for u in every if u not in G), x)
        rows = {(i, l): sum(w(G, i) * w(G, l) % Q * piece[G] % Q for G in groups) % Q for i in every for l in (0, *every)}
        n.point = {i: rows[i, 0] for i in every}
        stores = {i: dict(i=i, chi={G: v for G, v in n.chi.items() if i in G}, rows={l: rows[i, l] for l in (0, *every)}, claim=n.claims[i][0]) for i in every}
        roots = {x: levels(sid, x, leaf_hashes(sid, stores[x[0]], x, groups))[-1][0] for x in combinations(every, 2)}
        rec = dict(sid=sid, did=H("did", desc), pk=pk, roots=roots)
        n.docs = dict(desc=desc, rec=rec, cert={i: n.sign(n.ids[i][0], "certify", H("kid", rec)) for i in every})
        n.pub, n.stores, n.truth = Public(n.L, desc, rec), stores, {}
        n.hidden = {v for G, v in n.chi.items() if not n.C & set(G)}
        return n

    def coins(n, pid, S, b, k):
        """The true value d and the coin E of an attempt."""
        keys = [n.pub.pool_key(G, n.chi[G], pid) for G in n.pub.inside(S)]
        E = sum(val(x, "coin", b, k) % 8 for x in keys)
        return (UNIT * E + sum(val(x, "bit", b, k, i) for G, x in zip(n.pub.inside(S), keys) for i in G)) % Q, E

    def long(n, S, vx, i, v):
        """The ideal folding of R1: 1 if the entries under these masks miss a bound."""
        r = [n.pub.entries(n.pub.sigma(G, n.chi[G]), vx, i) for G in n.pub.inside(S, i)]
        return int(not n.L.short(*(centred(x - sum(m[a] for m in r)) for a, x in enumerate(v)), len(S)))

    def outside(n, pid, S, b, k):
        """True if the true sum of coin and scores misses the window."""
        return not n.pub.passes(UNIT * (n.coins(pid, S, b, k)[1] + sum(n.truth[pid, b, k, i] for i in S)))


def secret_of(sid, store, pair, name):
    if name == "row":
        return flow(32, "row salt", sid, pair, store["chi"][pair + ("pair",)]), store["rows"][sum(pair) - store["i"]]
    return store["chi"][pair + ("pair",) if name == "pair" else name]


def leaf_hashes(sid, store, pair, groups): return [anchor(sid, pair, x, secret_of(sid, store, pair, x)) for x in [G for G in groups if set(pair) <= set(G)] + ["pair", "row"]]
