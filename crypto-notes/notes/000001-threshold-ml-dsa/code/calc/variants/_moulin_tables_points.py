"""Parties of Frazil on real seeds, points, pads, chains and locks (proofs/frazil.md, from Commit on).

The gates and the check of a batch are ideal: the tables and the coin are drawn on values, and x and the verdict bits are dealt as points.
All drawn and known values, scaled forms and pads come from seeds and pair keys. A residue reads eight bytes modulo its modulus.
A world has a set of dropped rules. A corrupt party runs the same code and refuses nothing.
"""
from functools import lru_cache
from itertools import combinations
from math import comb

from _moulin_tables import *

H = lambda *a: hashlib.shake_256(repr(a).encode()).digest(64)
flow = lambda n, *a: hashlib.shake_256(repr(a).encode()).digest(n)
xor = lambda a, b: (int.from_bytes(a, "little") ^ int.from_bytes(b, "little")).to_bytes(len(a), "little")
kval = lambda *a: int.from_bytes(flow(32, *a), "little")
MASK = 2 ** 256 - 1
commitment = lambda w: isinstance(w, np.ndarray) and w.shape == (1536,) and w.dtype == np.int64 and 0 <= w.min() and w.max() < 2 ** 14      # the one form of w*


@lru_cache(12000)
def res(key, label, count, m): return (np.frombuffer(flow(8 * count, key, label), np.uint64) % np.uint64(m)).astype(np.int64)


def kmul(a, b):
    """A product in GF(2^256), modulo x^256 + x^10 + x^5 + x^2 + 1."""
    t, r = [0, b], 0
    for i in range(2, 16):
        t.append(t[i >> 1] << 1 ^ (b if i & 1 else 0))
    for s in range((a.bit_length() + 3) // 4 * 4 - 4, -4, -4):
        r = r << 4 ^ t[a >> s & 15]
    for _ in range(2):
        h = r >> 256
        r = r & MASK ^ h ^ h << 2 ^ h << 5 ^ h << 10
    return r


@lru_cache(None)
def kinv(a):
    r = 1
    for _ in range(255):
        a = kmul(a, a)
        r = kmul(r, a)
    return r


@lru_cache(None)
def weight(zeros, at, one, m):
    """The value at 'at' of the polynomial with these zeros and the value 1 at 'one', modulo m, or in GF(2^256) for m = 0."""
    r = 1
    for u in zeros:
        r = r * (at - u) * pow(one - u, -1, m) % m if m else kmul(r, kmul(at ^ u, kinv(one ^ u)))
    return r


lagrange = lambda j, among, m, at=0: weight(tuple(u for u in among if u != j), at, j, m)


def gmul(a, b, n):
    """Products in GR(2^n, 3), modulo x^3 + x + 1, on the last axis."""
    p = [sum(a[..., i] * b[..., k - i] for i in range(3) if 0 <= k - i < 3) % 2 ** n for k in range(5)]
    return np.stack([p[0] - p[3], p[1] - p[3] - p[4], p[2] - p[4]], -1) % 2 ** n


gpoint = lambda j: np.array([j & 1, j >> 1 & 1, j >> 2])


@lru_cache(None)
def gweight(j, among, n):
    r = np.array([1, 0, 0])
    for u in among:
        if u != j:
            d, e, inv = (gpoint(u) - gpoint(j)) % 2 ** n, 7 * 8 ** (n - 1) - 1, np.array([1, 0, 0])
            while e:
                inv, d, e = gmul(inv, d, n) if e & 1 else inv, gmul(d, d, n), e >> 1
            r = gmul(r, gmul(gpoint(u), inv, n), n)
    return r


class Holder:
    """What a set of seeds gives: points at j, or values if j is None."""

    def src(s, label, count, m, one=0, owner=None, to=None, mod=None, coin=True):
        out = 0
        for U, k in s.seeds.items():
            if owner not in U:
                x = res(k, label, count, m)
                if to:
                    x = scaled(x, m, to, res(k, ("coin", label), count, m) if coin else m // 2 + 0 * x)
                w = weight(U, s.j, one, mod or m) if s.j else 1
                out = (out + (x.astype(object) if (mod or m) > 2 ** 30 else x % (mod or m)) * w) % (mod or m)
        return out

    def ksrc(s, label, owner=None):
        out = 0
        for U, k in s.seeds.items():
            if owner not in U:
                out ^= kmul(weight(U, s.j, 0, 0), kval(k, label)) if s.j else kval(k, label)
        return out

    def own(s, label, count=0, m=0):
        """A value known to this party."""
        v = Holder()
        v.seeds, v.j = s.seeds, None
        return v.src(label, count, m) if m else v.ksrc(label)


class World(Holder):
    def __init__(W, form, M, f, T, corrupt, seed, drop=(), key=None):
        assert "sizes" in drop or 2 * T - M > f, "the profile refuses these sizes"
        W.rng, W.form, W.M, W.f, W.T, W.drop, W.j, W.all = np.random.default_rng(seed), form, M, f, T, set(drop), None, tuple(range(1, M + 1))
        W.C, W.K = Consts(form, f, f + 2, 2 * f + 1, comb(M, f), **(dict(primes=SMALL) if form == 2 and comb(M, f) < 2 ** 15 else {})), key or Key(W.rng)
        W.seeds = {U: W.rng.bytes(32) for U in combinations(W.all, f)}
        W.pair = {p: W.rng.bytes(32) for p in combinations(W.all, 2)}
        W.lanes, W.truth, W.rid, W.count = tuple(range(M + 1, M + 1 + T - f)), {}, W.rng.bytes(16), 0
        deal = lambda v, at, m: (lambda r: {j: (v + sum(x * pow(j - at, i + 1, m) for i, x in enumerate(r))) % m for j in W.all})([W.rng.integers(0, m, len(v)).astype(v.dtype) for _ in range(f)])
        lanes, gam = [deal(W.K.s[:1280] % Q, at, Q) for at in W.lanes], deal((W.C.g * W.K.gam % W.C.P).astype(object), 0, W.C.P)
        W.p = {j: Party(W, j, j in corrupt, [x[j] for x in lanes], gam[j]) for j in W.all}
        W.lanes_p = [ceil(256 / log2(p)) for p in getattr(W.C, "primes", ())]

    def kdeal(W, b):
        r = [int.from_bytes(W.rng.bytes(32), "little") for _ in range(W.f)]
        out = {}
        for j in W.all:
            v = 0
            for x in r:
                v = kmul(j, v ^ x)
            out[j] = v ^ b
        return out

    def new(W, kind):
        """One item of a batch that all have passed."""
        C, name = W.C, (W.rid, kind, W.count)
        W.count += 1
        at, true = {j: dict(state="free") for j in W.all}, {}
        if kind == "attempt":
            x = true["x"] = C.nonce(W.rng)
            for part, n, v in (("x1", C.n, x[:1280]), ("x2", C.n2, x[1280:])):
                r = [W.rng.integers(0, 2 ** n, (len(v), 3)) for _ in range(W.f)]
                for j in W.all:
                    y = np.zeros((len(v), 3), np.int64)
                    for c in r:
                        y = gmul(y + c, gpoint(j), n)
                    y[:, 0] += v
                    at[j][part] = y % 2 ** n
            e = (W.K.u(x) - W.src(("r", name), 256, 2 ** C.n)) % 2 ** C.n
            g = (C.g * W.K.gam - W.src(("gamma", name), 128, C.P)) % C.P if W.form == 2 else None
            for j in W.all:
                at[j].update(state="new", eu=e, eg=g)
        if kind == "kit" or (kind == "attempt" and W.form == 2):
            o, (lo, hi) = int(W.rng.integers(2 ** RING)), C.coin(W.rng)
            e = (o - lo - int(W.src(("mask", name), 1, C.m0, to=2 ** RING, mod=2 ** RING)[0])) % 2 ** RING
            true["bits"] = C.bits_of(o, hi)
            points = [W.kdeal(b) for b in true["bits"]]
            for j in W.all:
                at[j].update(eo=e, bits=[p[j] for p in points])
        for j in W.all:
            W.p[j].items[name] = at[j]
        W.truth[name] = true
        return name

    def panel(W, name, place, size): return tuple(sorted((name[2] + place + i) % W.M + 1 for i in range(size)))
    def garblers(W, name): return W.panel(name, 0, W.f + 1)


cover = lambda name, g, p, x, label, last: np.frombuffer(flow(8 * ceil(256 / log2(last)), "row", name, g, p, x, label.tolist()), np.uint64).astype(object) % last


def ser(parts): return b"".join(x.to_bytes(32, "little") if isinstance(x, int) else np.asarray(x, np.int64).tobytes() for x in parts)


def unser(data, shape):
    out, at = [], 0
    for n in shape:
        out.append(int.from_bytes(data[at:at + 32], "little") if n == 0 else np.frombuffer(data[at:at + 8 * n], np.int64))
        at += 8 * n or 32
    return out


class Party(Holder):
    def __init__(s, W, j, corrupt, lanes, gam):
        s.W, s.j, s.corrupt, s.lanes, s.gam, s.items, s.lists, s.approved = W, j, corrupt, lanes, gam, {}, {}, set()
        s.seeds = {U: k for U, k in W.seeds.items() if j not in U}
        s.pair = {l: W.pair[min(j, l), max(j, l)] for l in W.all if l != j}
        s.rng = np.random.default_rng(W.rng.integers(2 ** 62))

    def keeps(s, rule): return not s.corrupt and rule not in s.W.drop

    def pad(s, among, label, count=0, m=0):
        out = 0
        for l in among:
            if l != s.j:
                lab = (label, min(l, s.j), max(l, s.j))
                out = (out + (1 if s.j < l else -1) * res(s.pair[l], lab, count, m)) % m if m else out ^ kval(s.pair[l], lab)
        return out

    def keys(s, name):
        """The reject key and the accept key for an attempt (two rounds) or a kit (three)."""
        if s.W.form == 3:
            a = s.own(("sigma", name, s.j))
            return a, a ^ s.own(("delta", name, s.j))
        return tuple(kval(s.j, b, [s.rho(name, g, s.j, b) for g in s.W.garblers(name)]) for b in (0, 1))

    def rho(s, name, g, l, b):
        if g == l:
            return s.own(("sigma", name, g)) ^ (s.own(("delta", name, g)) if b else 0)
        return kval(s.pair[g if l == s.j else l], "bundle", name, g, l, b)

    def commit(s, name):
        W, C, it = s.W, s.W.C, s.items[name]
        if it["state"] != "new" and s.keeps("once"):
            return None
        it["state"], mu, out = "sent", s.src(("mu", name), 1280, Q), {}
        for part, n, k, V, size, wire in (("x1", C.n, C.k1, C.V1, C.T1, -mu), ("x2", C.n2, C.k2, C.V2, C.T2, W.K.A.times(mu))):
            msg = np.full(len(wire), -1)
            for start in range(W.M):
                P_ = W.panel(name, start, size)
                if s.j in P_:
                    a = gmul(it[part][start::W.M] * k % 2 ** n, gweight(s.j, P_, n), n)[:, 0]
                    y = np.rint(Q * a / 2 ** n + s.rng.normal(0, V ** .5, len(a))).astype(np.int64)
                    d = (y + lagrange(s.j, P_, Q) * wire[start::W.M] + s.pad(P_, ("commit", name, part, start), len(a), Q)) % Q
                    msg[start::W.M] = d if part == "x1" else (d << C.r) // Q
            out[part] = msg
        if s.keeps("once"):
            del it["x1"], it["x2"]
        if W.form == 2:
            P_, Gs, mine = W.panel(name, 0, 2 * W.f + 1), W.garblers(name), None
            if s.j in Gs:
                n2, hold = ceil(256 / log2(C.last)), lambda: s.rng.integers(0, C.last, n2)
                beta, step, mine = [hold() for _ in C.primes], hold(), [int.from_bytes(s.rng.bytes(32), "little") for _ in range(C.G)]
                it["mine"] = mine if s.corrupt else None
                KD = [(s.own(("K", name, s.j, p), n, p), s.own(("D", W.rid, s.j, p), n, p)) for n, p in zip(W.lanes_p, C.primes)]
                out["first"] = [[(beta[i] + C.share(i, x) * step + cover(name, s.j, p, x, (KD[i][0] + x * KD[i][1]) % p, C.last)) % C.last for x in range(p)] for i, p in enumerate(C.primes)]
                out["last"] = [mine[C.arc(d)] ^ kval("end", name, s.j, d, ((sum(beta) + d * step) % C.last).tolist()) for d in range(C.last)]
                out["bundles"] = [{l: s.rho(name, s.j, l, b) ^ kval("bundle", name, s.j, l, b, s.rho(name, s.j, s.j, b)) for l in W.all if l != s.j} for b in (0, 1)]
            if s.j in P_:
                L, out["rows"] = lagrange(s.j, P_, 0), {}
                for g in Gs:
                    a, b = s.ksrc(("sigma", name, g), g), s.ksrc(("delta", name, g), g)
                    covers = mine and "cover" not in W.drop and ("other cover" not in W.drop or g == s.j)
                    for i in range(C.G):
                        out["rows"][i, g] = kmul(L, a ^ kmul(it["bits"][i], b)) ^ s.pad(P_, ("commit", name, "row", i if "row number" not in W.drop else 0, g)) ^ (kval("cover", name, s.j, i, g, mine[i]) if covers else 0)
        return out

    def take(s, name, w):
        it = s.items[name]
        if it["state"] == "sent" and (commitment(w) or not s.keeps("form of w")):
            it.update(state="free", w=w, d=H(name, w.tolist()))

    def start(s, S_, msg, coin, pos):
        W, held = s.W, lambda x, kind: type(x) is tuple and x[1:2] == (kind,) and x in s.items
        if s.keeps("kinds") and not (set(S_) <= set(W.all) and held(coin, "coin") and all(len(p) == 2 and held(p[0], "attempt") and (held(p[1], "kit") if W.form == 3 else p[1] is None) for p in pos)):
            return None
        names = [coin] + [x for p in pos for x in p if x]
        if not s.corrupt:
            free = all(s.items[x]["state"] == "free" for x in names)
            if not (len(set(S_)) == W.T == len(S_) and s.j in S_ and msg in s.approved and free and 0 < len(pos) <= 16 and ("distinct" in W.drop or len(set(names)) == len(names))):
                return None
        for x in names:
            s.items[x]["state"] = "listed"
        s.items[coin]["state"] = "spent"
        mu = message_representative(W.K.pk, msg)
        d = H("list", S_, mu, coin, [(s.items[a]["d"], k) for a, k in pos])
        s.lists[coin] = L = dict(S=S_, mu=mu, d1=d, d=d, pos=pos, at=0, last=[], kappa=None, first=True, pick={}, sent=set(), round=0,
                                 ch=H("chain", d, s.j, s.own(("xi", coin, s.j)) if "coin key" not in W.drop else 0))
        return [kmul(lagrange(s.j, S_, 0), s.ksrc(("kappa", coin, i))) ^ s.term(L, "coin", 0, i) for i in (0, 1)]

    def term(s, L, use, i, wire, count=0, m=0):
        W = s.W
        return s.pad(L["S"], (use, L["d"] if "digest" not in W.drop else L["round"], i if "position" not in W.drop else 0, wire), count, m)

    def number(s, L, i, m):
        """The point of T(c) + r modulo m."""
        W, C, (a, k), (_, _, _, c, w) = s.W, s.W.C, L["pos"][i], L["pick"][i]
        it, kt, near = s.items[a], s.items[k or a], lambda v, mod: scaled(v, mod, C.m0, mod // 2 + 0 * v)
        u = s.src(("r", a), 256, 2 ** C.n, to=C.m0, mod=m, coin=W.form == 2) + near(it["eu"], 2 ** C.n)
        g = s.src(("gamma", a), 128, C.P, to=C.m0, mod=m) + near(it["eg"].astype(np.int64), C.P) if W.form == 2 else s.gam
        r = int(s.src(("mask", k or a), 1, C.m0, mod=m)[0]) + (C.m0 * kt["eo"] + 2 ** (RING - 1) >> RING)
        return (sum(int(x) * int(y) for x, y in zip(c, u)) + sum(int(x) * int(y) for x, y in zip(w, g)) + r) % m

    def body(s, L, i, parts):
        W, (a, k), n = s.W, L["pos"][i], len(s.W.lanes)
        z = np.zeros(-(-1280 // n) * n, np.int64)
        for t, at in enumerate(W.lanes):
            z[t:1280:n] = (s.src(("mu", a), 1280, Q, one=at) + times_q(L["pick"][i][3], s.lanes[t]))[t::n] * lagrange(at, W.lanes, Q, s.j) % Q
        z, (k0, k1) = ser([z.reshape(-1, n).sum(1) % Q]), s.keys(k or a)
        data = ser(parts) + xor(z, flow(len(z), "lock", L["d"], i, s.j, k1))
        out = xor(data, flow(len(data), "body", L["d"], i, L["ch"]))
        L["ch"] = H(L["ch"], k0 if "reject key" not in W.drop else 0)
        L["sent"].add(i)
        return out

    def formed(s, L, reply, count):
        """Whether a request after List has its one form, names the next positions and leaves something to send."""
        W, under = s.W, lambda x, m: type(x) is int and 0 <= x < m
        row = lambda n, m: type(reply) is list and len(reply) == n and all(under(x, m) for x in reply)
        if L["kappa"] is None:
            ok = row(2, 2 ** 256) or not s.keeps("form of the coin")
        else:
            ok = (row(len(L["last"]), W.C.P) if W.form == 3 else reply is None) or not s.keeps("whole replies")
        if ok and s.keeps("order"):
            ok = under(count, len(L["pos"]) - L["at"] + 1) and (count > 0 or L["last"] != [])
            ok = ok and (W.form == 2 or all(s.items[k]["state"] == "listed" for _, k in L["pos"][L["at"]:L["at"] + count]))
        return ok

    def step(s, coin, reply, count):
        W, C, L, out = s.W, s.W.C, s.lists.get(coin), {}
        if L is not None and not s.formed(L, reply, count):
            return s.close(coin)
        if L is None or L["at"] + count > len(L["pos"]):
            return None
        S_, L["d"], L["round"] = L["S"], H(L["d"], reply, count), L["round"] + 1
        new = list(range(L["at"], L["at"] + count))
        fresh, L["at"] = L["kappa"] is None, L["at"] + count
        L["kappa"] = reply if fresh else L["kappa"]
        for i in new:
            L["pick"][i] = W.K.pick(L["mu"], s.items[L["pos"][i][0]]["w"], H(L["kappa"], L["d1"], i))
            if L["pick"][i] is None:
                return s.close(coin)
        now = new if W.form == 2 else L["last"]
        if now and L["first"]:
            L["first"], LK = False, lagrange(s.j, S_, 0)
            gap = [s.ksrc(("kappa", coin, i)) ^ L["kappa"][i] for i in (0, 1)]
            out["xi"] = {l: kmul(LK, s.ksrc(("xi", coin, l), l) ^ kmul(s.ksrc(("lam", coin, l, 0)), gap[0]) ^ kmul(s.ksrc(("lam", coin, l, 1)), gap[1])) ^ s.term(L, "xi", 0, l) for l in S_}
        if W.form == 2:
            out["body"] = {}
            for i in now:
                a, parts = L["pos"][i][0], []
                for n, p in zip(W.lanes_p, C.primes):
                    v, Lp = s.number(L, i, p), lagrange(s.j, S_, p)
                    parts.append((Lp * v + s.term(L, "v", i, p, 1, p)) % p)
                    parts += [(Lp * (s.src(("K", a, g, p), n, p, owner=g) + v * s.src(("D", W.rid, g, p), n, p, owner=g)) + s.term(L, "label", i, (p, g), n, p)) % p for g in W.garblers(a)]
                out["body"][i] = s.body(L, i, parts)
            return out
        LP, LK = lagrange(s.j, S_, C.P), lagrange(s.j, S_, 0)
        if now:
            kit0, out["xp"], out["body"] = L["pos"][now[0]][1], {}, {}
            for g in S_[:W.f + 1]:
                v = s.src(("xp", kit0, g), 6, C.P, owner=g) + sum(s.src(("lp", L["pos"][i][1], g), 6, C.P) * (L["num"][i] - D) for i, D in zip(now, reply))
                out["xp"][g] = (LP * v + s.term(L, "xp", 0, g, 6, C.P)) % C.P
            if s.j in S_[:W.f + 1]:
                L["ch"] = H(L["ch"], [int(x) for x in s.own(("xp", kit0, s.j), 6, C.P)] if "keeper key" not in W.drop else 0)
            for i, D in zip(now, reply):
                k = L["pos"][i][1]
                b = s.items[k]["bits"][C.first(D)]
                out["body"][i] = s.body(L, i, [kmul(LK, s.ksrc(("sigma", k, l), l) ^ kmul(b, s.ksrc(("delta", k, l), l))) ^ s.term(L, "seed", i, l) for l in S_])
        L["num"], out["mask"] = L.get("num", {}), []
        for i in new:
            if "kit mark" not in W.drop:
                s.items[L["pos"][i][1]]["state"] = "masked"
            L["num"][i] = s.number(L, i, C.P)
            out["mask"].append((LP * L["num"][i] + int(s.term(L, "mask", i, 0, 1, C.P)[0])) % C.P)
        L["last"] = new
        return out

    def close(s, coin, keep=()):
        for p in s.lists[coin]["pos"]:
            for x in p:
                if x and x not in keep and not s.corrupt and "forget" not in s.W.drop:
                    s.items[x] = dict(state="spent")
        if s.keeps("forget"):
            del s.lists[coin]

    def reclaim(s, coin, i, key):
        L = s.lists.get(coin)
        if L is None or i not in L["sent"] or (s.keeps("showing") and key != s.keys(L["pos"][i][1] or L["pos"][i][0])[1]):
            return False
        keep = [x for a, k in L["pos"][i + 1:] for x in (a, k) if x and (x == a or s.items[x]["state"] == "listed")]
        for x in keep:
            s.items[x]["state"] = "free"
        s.close(coin, keep)
        return True


class Coordinator:
    """It holds what was sent, and no key."""

    def __init__(c, W):
        c.W, c.held = W, {}

    def prepare(c, count):
        W, out = c.W, []
        for _ in range(count):
            a = W.new("attempt")
            c.held[a] = c.add(a, {j: p.commit(a) for j, p in W.p.items()})
            for p in W.p.values():
                p.take(a, c.held[a]["w"])
            out.append((a, W.new("kit") if W.form == 3 else None))
        return out

    def add(c, a, sent):
        W, C = c.W, c.W.C
        tot = lambda part: sum(np.maximum(m[part], 0) for m in sent.values())
        e, J = tot("x1") % Q, tot("x2") % 2 ** C.r
        h = dict(e=e, w=rd(((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) + W.K.A.times(e)) % Q), sent=sent)
        if W.form == 2:
            h["rows"] = {}
            for m in sent.values():
                for x, v in m.get("rows", {}).items():
                    h["rows"][x] = h["rows"].get(x, 0) ^ v
        return h

    def start(c, S_, msg, pos, coin=None, only=None):
        """Round 1. Gives a run, or None if a party refuses."""
        W, coin = c.W, coin or c.W.new("coin")
        got = {j: W.p[j].start(S_, msg[j] if isinstance(msg, dict) else msg, coin, pos) for j in only or S_}
        if None in got.values():
            return None
        kappa = [0, 0]
        for t in got.values():
            kappa = [x ^ y for x, y in zip(kappa, t)]
        mu = message_representative(W.K.pk, msg if not isinstance(msg, dict) else msg[S_[0]])
        d = H("list", S_, mu, coin, [(H(a, c.held[a]["w"].tolist()), k) for a, k in pos])
        return dict(S=S_, msg=msg, mu=mu, coin=coin, pos=pos, kappa=kappa, d1=d, d=d, ch=None, D={}, at=0, last=[], who=tuple(got), rounds=1, bodies={}, opened={}, keys={}, z={}, v={})

    def pick(c, R, i): return c.W.K.pick(R["mu"], c.held[R["pos"][i][0]]["w"], H(R["kappa"], R["d1"], i))

    def step(c, R, count, reply=None):
        """One more round: it sends the reply, and stores bodies, keys of chains and masked numbers."""
        W, C = c.W, c.W.C
        if reply is None:
            reply = R["kappa"] if R["at"] == 0 else [R["D"][i] for i in R["last"]] if W.form == 3 else None
        got = {j: W.p[j].step(R["coin"], reply, count) for j in R["who"]}
        if None in got.values():
            return False
        new, R["d"], R["rounds"] = list(range(R["at"], R["at"] + count)), H(R["d"], reply, count), R["rounds"] + 1
        now, R["at"], one = new if W.form == 2 else R["last"], R["at"] + count, got[R["who"][0]]
        if "xi" in one:
            R["ch"] = {}
            for l in R["S"]:
                x = 0
                for m in got.values():
                    x ^= m["xi"][l]
                R["ch"][l] = H("chain", R["d1"], l, x if "coin key" not in W.drop else 0)
        R["more"] = {g: [int(x) for x in sum(m["xp"][g] for m in got.values()) % C.P] if "keeper key" not in W.drop else 0 for g in one.get("xp", ())}
        for i in now:
            R["bodies"][i] = dict(d=R["d"], of={j: m["body"][i] for j, m in got.items()}, more=R["more"] if i == now[0] else {}, told=dict(zip(now, reply)).get(i) if W.form == 3 else None)
        for n, i in enumerate(new if W.form == 3 else ()):
            R["D"][i] = sum(m["mask"][n] for m in got.values()) % C.P
        R["last"] = new
        return True

    def shape(c, R, i):
        W = c.W
        return [0] * W.T if W.form == 3 else [x for n in W.lanes_p for x in [1] + [n] * (W.f + 1)]

    def unwrap(c, R, i, j):
        b = R["bodies"][i]
        data, shape = xor(b["of"][j], flow(len(b["of"][j]), "body", b["d"], i, R["ch"][j])), c.shape(R, i)
        cut = sum(8 * n or 32 for n in shape)
        return unser(data[:cut], shape), data[cut:]

    def walk(c, a, v, labels):
        """The key of each garbler for the arc of v, from its labels."""
        C, out = c.W.C, {}
        for g, lab in labels.items():
            m = c.held[a]["sent"][g]
            end = sum(m["first"][i][v % p] - cover(a, g, p, v % p, lab[i], C.last) for i, p in enumerate(C.primes)) % C.last
            out[g] = m["last"][C.walk(v)] ^ kval("end", a, g, C.walk(v), end.tolist())
        return out

    def seeds_of(c, a, arc, ks):
        W, out = c.W, {}
        for g in W.garblers(a):
            out[g] = c.held[a]["rows"][arc, g]
            for h, k in ks.items():
                out[g] ^= kval("cover", a, h, arc, g, k) if "cover" not in W.drop and ("other cover" not in W.drop or g == h) else 0
        return out

    def keys_of(c, a, seeds, b):
        """The keys of all preparers, if these are the seeds for b."""
        rho = lambda g, l: seeds[g] if g == l else c.held[a]["sent"][g]["bundles"][b][l] ^ kval("bundle", a, g, l, b, seeds[g])
        return {l: kval(l, b, [rho(g, l) for g in seeds]) for l in c.W.all}

    def response(c, R, i, keys):
        """The sum mu + c s1 + e + public part, if these keys open the points and it is short; else None."""
        W, (a, _), n = c.W, R["pos"][i], len(c.W.lanes)
        pts = {j: np.frombuffer(xor(z, flow(len(z), "lock", R["bodies"][i]["d"], i, j, keys[j])), np.int64) % Q for j, (_, z) in R["opened"][i].items()}
        out = np.zeros(len(pts[R["S"][0]]) * n, np.int64)
        for t, at in enumerate(W.lanes):
            out[t::n] = sum(lagrange(j, R["S"], Q, at) * p % Q for j, p in pts.items()) % Q
        R["points"] = pts
        z = centre(out[:1280] + c.held[a]["e"] + c.pick(R, i)[0], Q)
        return z if abs(z).max() < 2 ** 21 else None

    def open(c, R, i):
        """Opens position i: gives 1 with the response, 0 with the reject keys in the chains, or None if nothing opens."""
        W, C, (a, _), b = c.W, c.W.C, R["pos"][i], R["bodies"][i]
        for g, x in b["more"].items():
            R["ch"][g] = H(R["ch"][g], x)
        R["opened"][i] = got = {j: c.unwrap(R, i, j) for j in b["of"]}
        if W.form == 3:
            keys = dict.fromkeys(R["S"], 0)
            for parts, _ in got.values():
                keys = {l: keys[l] ^ x for l, x in zip(R["S"], parts)}
            both = keys, keys
        else:
            if any((x < 0).any() or (x >= 64).any() for parts, _ in got.values() for x in parts):
                return None
            tot, Gs, n = [sum(x) for x in zip(*(parts for parts, _ in got.values()))], W.garblers(a), W.f + 2
            v = sum(int(tot[t * n][0]) * (C.m0 // p) * C.inv[t] for t, p in enumerate(C.primes)) % C.m0
            R["v"][i] = v, {g: [tot[t * n + 1 + u] % p for t, p in enumerate(C.primes)] for u, g in enumerate(Gs)}
            seeds = c.seeds_of(a, C.arc(C.walk(v)), c.walk(a, *R["v"][i]))
            both = c.keys_of(a, seeds, 0), c.keys_of(a, seeds, 1)
        z = c.response(R, i, both[1])
        R["keys"][i], R["z"][i] = both[z is not None], z
        R["ch"] = {j: H(x, both[0][j] if "reject key" not in W.drop else 0) for j, x in R["ch"].items()}
        return int(z is not None)

    def sign(c, S_, msg, pool, width):
        """An honest run. Gives the signature, the rounds, and the pool that is left."""
        W, rounds = c.W, 0
        while True:
            pool += c.prepare(max(0, 10 - len(pool)))
            R, at, hit = c.start(S_, msg, pool[:10]), 0, None
            if W.form == 3:
                c.step(R, width)
            while hit is None and at < 10:
                assert c.step(R, min(width, 10 - R["at"]))
                while hit is None and at in R["bodies"]:
                    hit, at = at if c.open(R, at) else None, at + 1
            rounds += R["rounds"]
            if hit is None:
                pool = pool[10:]
                continue
            assert all(W.p[j].reclaim(R["coin"], hit, R["keys"][hit][j]) for j in S_)
            pool = [(a, k if i >= R["at"] or not k else W.new("kit")) for i, (a, k) in enumerate(pool) if i > hit]
            sig = W.K.finish(msg, R["z"][hit], *c.pick(R, hit)[1:4])
            assert sig is not False
            if sig:
                return sig, rounds, pool, R, hit
