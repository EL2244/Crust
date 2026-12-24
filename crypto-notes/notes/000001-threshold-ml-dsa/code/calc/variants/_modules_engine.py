"""The engine over modules (proofs/moulin-engine-modules.md) with parties that take messages, a coordinator, and the reader of Definition 1M.

True size: degree 256, primes, moduli, gaps, cuts, widths, bounds, chains, challenges, 256 rows per projection, 36 claims.
Scaled: ranks 4 and 2 (for 64 and 24), 512 slots per ciphertext (two pieces), blocks of two rows or columns, so nine lists; numbers of samples wrap at 16 and rows of V at 64;
caps of 5 and 7 ciphertexts. A field travels as one integer per coefficient, whose range is tested in place of its length in bits. Gaussian values are rounded normal values.
The program is a short form of a pool: a chain of n bits by signs and twins, and one mask under one key for each attempt.
"""
import functools

from _inputs_kit import Net, Party, Refused, step, xor
from _modules_ring import *

K, R, N0, ROWS, NL = 4, 2, 512, 8, 9
TRI = [(a, b) for a in range(K) for b in range(a, K)]
IA, IB = (np.array(x) for x in zip(*TRI))
NC = NL + 18
THETA, UPS, BP, TH2, BZ, BC = 2**40, 23 * 2**56, 7 * 2**25, 3 * 2**33, 4600, 17 * 2**15
BMS, BMR, BLK, BFK, HLK, HFK, HL, BL = 27 * 2**33, 11 * 2**39, 25 * 2**44, 17 * 2**47, 3 * 2**47, 7 * 2**48, 9 * 2**152, 19 * 2**151
KINDS = ["phases", "sk", "wk", "columns", "columns", "rows", "rows", "e6", "slices"]
MODS = [Q1] + [Q2] * 7 + [Q3]
REST = dict(ym=[(5, (3, 2)), (5, (2, 1))] + [(6,)] * 4 + [(6, (3, 2)), (6,)], pb=[13 * 2**36, 5 * 2**38] + [3 * 2**42] * 4 + [7 * 2**49, 3 * 2**42], bits=[21, 22, 23, 23, 23, 23, 27, 23])
FORMS = {f: dict(ym=[y] + REST["ym"], pb=[b] + REST["pb"], bits=[w] + REST["bits"], mL=m, caps=c)
         for f, y, b, w, m, c in (("short", (21, (4, 1)), 17 * 2**127, 67, 2**132, (5, 4)), ("long", (22, (6, 10)), 2**133, 68, 2**134, (7, 6)))}
SHAPES = dict(sk=(K,), tk=(K, K), uk=(K, K), wk=(K, 2), ck=(K,), rk=(R,), cn=(NC,), e0=(K, K), e1=(K, K + 1), e2=(R,), e3=(ROWS,), e4=(K,), e5=(NC,), e6=(6, 2))
ANSWERED = ["rk", "wk", "sk", "tk", "uk", "ck", "cn", "e2", "e3", "e4", "e5", "e6"]  # X is sk on top of tk, so these are the eleven responses
PINV = pow(P, -1, Q1)
MATS = {}


def Hs(*a):
    h = hashlib.shake_256()
    for x in a:
        if isinstance(x, dict):
            x = Hs(*[y for k in sorted(x) for y in (k, x[k])])
        elif isinstance(x, (list, tuple)):
            x = Hs(*x)
        x = x if isinstance(x, bytes) else repr(x).encode()
        h.update(len(x).to_bytes(8, "little") + x)
    return h.digest(64)


def tri(y): return y[IA, IB]
def stack(v): return np.concatenate([v["sk"][None], v["tk"]])
def pack3(v): x = np.concatenate([stack(v).reshape(-1, D), v["uk"].reshape(-1, D)]); return (x[0::3] + BP * x[1::3] + BP * BP * x[2::3]).reshape(6, 2, D)
def cut(x, t): return rnd(x % Q2, 2**t)
def commit(sid, j, name, coin, x): return [Hs("commit", sid, j, name, coin), xor(Hs("pad", sid, j, name, coin), x)]


def digits(y):
    """The three entries behind each value of Uc after the rounding by the gap."""
    x0 = cent(y, BP)
    x1 = cent((y - x0) // BP, BP)
    x = np.stack([x0, x1, (y - x0 - BP * x1) // BP**2], 2).reshape(-1, D)
    return x[:K], x[K:K + K * K].reshape(K, K, D), x[K + K * K:].reshape(K, K, D)


@functools.lru_cache(None)
def unroot(x): r = root(x); return r and pow(r, -1, P)


class Layout:
    def __init__(s, count, n):
        up = lambda u: -(-u // N0)
        s.count, s.n, a, b = count, n, up(count), up((n - 1) * count)
        s.cts, one, lone = 3 * a + 2 * b, 2 * a, 2 * a + 2 * b
        s.pairs = [(2 * g, 2 * g + 1) for g in range(a)] + [x for g in range(b) for x in ((one + 2 * g,) * 2, (one + 2 * g, one + 2 * g + 1))] + [(lone + g,) * 2 for g in range(a)]
        k, at = np.arange(count), lambda first, stride, u: (first + stride * (u // N0)) * N0 + u % N0
        s.key, s.mask, s.mac = at(0, 2, k), at(1, 2, k), at(s.cts, 1, k)
        s.units = [tuple(at(f, 2, k * (n - 1) + r) for f in (one, one + 1, s.cts + a, s.cts + a + 1)) for r in range(n - 1)]  # source, twin, square, product
        s.lone = at(lone, 1, k), at(s.cts + a + 2 * b, 1, k)
        s.opened = np.sort(np.concatenate([u[2] for u in s.units] + [s.lone[1]]))
        s.size = (s.cts + len(s.pairs)) * N0
        hidden = np.setdiff1d(np.arange(s.cts * N0, s.size), s.opened)
        s.hidden = lambda rank, m: hidden[(hidden // N0 - s.cts) % m == rank]
        s.cut = [(2 * j + i, 2 * l + i) for j, l in s.pairs for i in (0, 1)]


class Formula:
    """A constant plus variables times public factors, for all attempts at once."""

    def __init__(s, const, terms): s.const, s.terms = const % P, terms
    def times(s, f): return Formula(s.const * f, [(i, c * f % P) for i, c in s.terms])
    def plus(s, o): return Formula(s.const + o.const, s.terms + o.terms)
    def on(s, x, one=1): return (one * s.const + sum(c * x[i] for i, c in s.terms)) % P


class Program:
    def __init__(s, lay, squares):
        s.lay, s.r, z = lay, lay.n - 2, np.zeros(lay.count, object)
        s.var, s.num, s.half = lambda i: Formula(z, [(i, z + 1)]), lambda c: Formula(z + c, []), (P + 1) // 2
        s.opened = [(Formula(np.zeros(len(squares), object), [(lay.opened, np.ones(len(squares), object))]), squares)]
        inv = dict(zip(lay.opened, map(unroot, squares)))
        s.fit = all(inv.values())
        s.inv = lambda i: np.array([inv[x] or 0 for x in i], object)
        s.v = s.num(1).plus(s.var(lay.lone[0]).times(s.inv(lay.lone[1]))).times(s.half)

    def next(s):
        if s.r >= 0:
            s.y = s.num(1).plus(s.v)
            return s.y.plus(s.var(s.lay.units[s.r][1]).times(-1))
        return s.v.plus(s.var(s.lay.mask).times(-1)) if s.r == -1 else None

    def take(s, t):
        s.opened.append((s.next(), t))
        if s.r >= 0:
            a, _, sq, ab = s.lay.units[s.r]
            s.v = s.y.plus(s.var(a).times(t).plus(s.var(ab)).times(s.inv(sq))).times(s.half)
        else:
            s.mac = s.var(s.lay.mac).plus(s.var(s.lay.key).times(t))
        s.r -= 1


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.written, n.memo, n.adv, n.hidden = {}, {}, None, n.rng.bytes(32)

    def rule_on(n, r): n.met.add(r); return r not in n.drop
    def rows(n, i): return [((ROWS if n.rule_on("stride") else 2) * (i - 1) + r) % 64 for r in range(ROWS)]

    def write(n, seed, corrupt):
        """The game writes trapdoors at the rows of corrupt indices, under this seed."""
        for x in {x for j in corrupt for x in n.rows(j)}:
            S, E = (small(R * D, "trap", seed, x, a, width=3.2).reshape(R, D) for a in "SE")
            n.written[seed, x] = S, (mm(S[None], n.mat("ae3", range(R), R, Q3)[1])[0] + E) % Q3

    def mat(n, name, rows, cols, q, seed=None):
        if name in ("ca3", "cb3", "cm3") and not n.rule_on("names of matrices"):
            name = "c3"
        key = name, tuple(rows), cols, q, seed
        store = MATS if seed is None and name != "w3" else n.memo
        if key not in store:
            x = np.array([n.written[seed, r][1] if name == "w3" and (seed, r) in n.written else [uniform(q, D, "crs", name, seed, r, c) for c in range(cols)] for r in rows], object)
            store[key] = x, F(x)
        return store[key]

    def once(n, key, f):
        """A cache for functions of public bytes."""
        if key not in n.memo:
            n.memo[key] = f()
        return n.memo[key]


def turn(f):
    @functools.wraps(f)
    def run(s, **m):
        try:
            if s.dead and not s.corrupt:
                raise Refused("ended")
            s.need(closes=s.due == f.__name__)
            return f(s, **m)
        except Refused:
            s.dead = True
            raise
    return step("common", "private")(run)


class Member(Party):
    """One party in one session. cfg comes from its host: task, S, count, n, form of the constants, seed and pair keys."""

    def __init__(s, net, i, cfg, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.cfg, s.S, s.keys, s.c = i, cfg, list(cfg["S"]), cfg["keys"], FORMS[cfg["constants"]]
        s.m, s.rank, s.lay, s.seed = len(s.S), s.S.index(i), Layout(cfg["count"], cfg["n"]), cfg["seed"]
        s.lg, s.bt, s.ns, s.dead, s.due, s.passed, s.on = (s.m - 1).bit_length(), 40 + (15 * s.m).bit_length(), 2 * s.lay.cts, False, "upload", False, net.rule_on
        s.st = cfg.get("st") or s.fresh(64)
        s.nonce = Hs("nonce", s.st, cfg["task"])

    def hook(s, name):
        if s.corrupt and hasattr(s.net.adv, name):
            getattr(s.net.adv, name)(s)

    def read(s, m, **want):
        """C3. A field is (shape, modulus), (shape, -bits) for a signed or (shape, None, bits) for an unsigned sum over the integers. A listed field has a name that ends in _."""
        out = {}
        for name, (shape, q, *bits) in want.items():
            listed, name = name.endswith("_"), name.rstrip("_")
            raw = m.get(name)
            raw = b"".join(raw) if listed and isinstance(raw, list) and len(raw) == s.m and len({len(x) for x in raw}) == 1 else raw
            shape = (s.m,) * listed + shape
            if not isinstance(raw, bytes) or len(raw) != W * math.prod(shape):
                raise Refused("fields")
            x = out[name] = dec(raw, shape)
            more = 0 if listed else s.lg
            if q and q > 0 and x.size and not (x.min() >= 0 and x.max() < q):
                raise Refused("range")
            if not q or q < 0:
                s.need(**{"width_" + (KINDS[int(name[2:])] if name[:2] == "pr" else "others"): within(x, 2 ** (more - q - 1)) if q else x.min() >= 0 and x.max() < 2 ** (bits[0] + more)})
        return out

    def take(s, common, private, names, listed=(), echo=None):
        if set(common) != set(names) or any(len(common[x]) != s.m for x in listed):
            raise Refused("fields")
        for x in listed:
            s.need(**{dict(nonce="own_nonce", com="own_commitments", open="own_opening", Ua="own_Ua", fUa="own_first_move", ark="own_response")[x]: common[x][s.rank] == s.sent[x]})
        if echo:
            tags = private.get("tags", {})
            s.need(**{"last_echo" if echo == "final" else "echo": all(tags.get(j) == Hs(s.keys[j], echo, j, s.i, s.dg, common.get("open", [b""] * s.m)[r]) for r, j in enumerate(s.S) if j != s.i)})
        s.dg = Hs("view", s.dg, common)

    def echo(s, name, x=b""): return dict(tags={j: Hs(s.keys[j], name, s.i, j, s.dg, x) for j in s.S if j != s.i}, **dict(open=x) if x else {})
    def send(s, due, **m): s.due, s.sent = due, m; s.hook("leaves_" + due); return s.sent
    def dk(s, r): return Hs("dk", s.st, s.sid, r)
    def zs(s, r, count, q): return sum((1 if j > s.i else -1) * uniform(q, count, s.keys[j], "prep", r, s.dg) for j in s.S if j != s.i)

    def total(s, k, opens):
        t = 0
        for j, c, coin in zip(s.S, s.com, opens):
            if Hs("commit", s.sid, j, k, coin) != c[k - 1][0]:
                raise Refused("C5")
            t += int.from_bytes(xor(c[k - 1][1], Hs("pad", s.sid, j, k, coin)), "little")
        return t % 2**512

    def rows(s, j): return s.net.rows(j if s.on("index") else s.S.index(j) + 1)

    def string(s):
        n, told = s.net, s.told
        nums = [(j if s.on("sample numbers") else j // 2) % 16 for j in range(s.ns)]
        s.A = n.mat("ct3", nums, K, Q1) if told is None else n.once("told", lambda: (lambda x: (x, F(x)))(dec(told, (s.ns, K, D))))
        s.ka, s.Vp, s.U = n.mat("ka3", range(K), K + 1, Q2), n.mat("vp3", range(6), K, Q2), n.mat("ae3", range(R), R, Q3)
        s.ca, s.cb, s.cm = n.mat("ca3", range(K), K, Q3), n.mat("cb3", range(NC), K, Q3), n.mat("cm3", range(NC), K, Q1)
        s.V = n.once(("V", s.seed, tuple(s.S)), lambda: F(np.concatenate([n.mat("w3", s.rows(j), R, Q3, s.seed)[0] for j in s.S], 1)))

    def maps(s, v, *only):
        """The maps of Table 1. rk has one slice for each party."""
        f = dict(Ua=lambda: np.moveaxis(mm(s.U[1], np.moveaxis(v["rk"], 0, 1)), 0, 1) % Q3, ct=lambda: mv(s.A[1], v["sk"]) % Q1, Ka=lambda: mm(s.ka[1], stack(v)) % Q2,
                 Kb=lambda: (np.concatenate([UPS * v["sk"][:, None], zeros(K, K)], 1) - mm(v["uk"], s.ka[1])) % Q2,
                 Ub=lambda: (mv(s.V, v["rk"].reshape(-1, D)) + THETA * v["wk"].reshape(-1, D)) % Q3, Uc=lambda: (mm(s.Vp[1], v["wk"]) + TH2 * pack3(v)) % Q2,
                 Ca=lambda: mv(s.ca[1], v["ck"]) % Q3, Cb=lambda: (mv(s.cb[1], v["ck"]) + THETA * v["cn"]) % Q3, Cm=lambda: (mv(s.cm[1], v["ck"]) + v["cn"]) % Q1,
                 Ko=lambda: (tri(mm(s.fKb, stack(v)) + mm(v["uk"], s.fKa)) + UPS * v["lk"]) % Q2)
        return {k: f[k]() for k in only}

    def slice(s, x): out = zeros(s.m, R); out[s.rank] = x; return out

    def lists(s, x, whole=False):
        cols = ((0, 1), (2, 3)) if whole or s.on("columns cover") else ((0, 1), (1, 2))
        rows = ((0, 1), (2, 3)) if whole or s.on("rows cover") else ((1, 2), (2, 3))
        flat = lambda *a: np.concatenate([y.reshape(-1, D) for y in a])
        return [x["ph"], x["sk"], flat(x["wk"])] + [flat(x["tk"][:, c], x["e0"][:, c]) for c in cols] + [flat(x["uk"][r,], x["e1"][r,]) for r in rows] \
            + [flat(x["e6"]), flat(np.concatenate([x["rk"], x["e2"]], 1), x["e3"])]

    def Pi(s, total, k, size):
        def make():
            bits = np.unpackbits(np.frombuffer(b"".join(shake(size // 4, "toss", s.sid, 1, total, k + 1, r) for r in range(256)), np.uint8), bitorder="little").reshape(256, size, 2)
            return bits[..., 0] * (1.0 - 2.0 * bits[..., 1])
        return s.net.once(("Pi", s.sid, total, k, size), make)

    def project(s, total, lists): return [cent(join(limbs(cent(x, q).reshape(-1)) @ s.Pi(total, k, x.size).T), q) for k, (x, q) in enumerate(zip(lists, MODS))]
    def lane_weights(s, total, count): return [uniform(P, count, "toss", s.sid, 2, total, 12 + l) for l in range(3)]
    def ds(s, x, y): return -mv(s.G, np.concatenate([x, y])) % Q1

    def claims(s, x, M, lane):
        """The 36 claims: linking claims on the lists of x and the parts of M, and opening claims on lane."""
        lists, gm, out = s.lists(x), parts(M)[2 * NL:], []
        for g, (q, used) in enumerate(s.groups):
            y = mv(s.Wt[g], np.concatenate([cent(z, q) for k in used for z in (M[k][None], lists[k])]))[:, ::2]
            out.append((y + gm[4 * g:4 * g + 4]) % q)
        return np.concatenate(out + [(lane + gm[12:]) % Q1])

    def lane(s, x, y):
        out = mv(s.di, x)
        out[::8] += mv(s.lnw, y)
        return out[:, ::2]

    def sec(s, v):
        m = s.maps(v, "ct", "Ka", "Kb", "Uc", "Ua", "Ub", "Cm")
        x = dict(v, ph=-m["ct"], e0=-m["Ka"], e1=-m["Kb"], e6=-m["Uc"], e2=-m["Ua"], e3=-m["Ub"])
        return s.claims(x, -m["Cm"], s.lane(s.ds(v["sk"], v["lk"]), x["ph"]))

    @turn
    def upload(s, common, private):
        s.need(string_formed="string" not in common, seed="seed" not in common)
        s.told = None if s.on("string formed") else common.get("string")
        if not s.on("seed"):
            s.seed = common.get("seed", s.seed)
        s.sent = dict(nonce=s.nonce)
        s.dg = s.sid = Hs("sid", s.cfg["task"], common.get("nonce"))
        s.take(common, private, ["nonce"] + [x for x in ("string", "seed") if x in common], ["nonce"])
        s.string()
        dk, v = s.dk(1), {}
        s.v = v
        for k, shape in SHAPES.items():
            v[k] = small(math.prod(shape) * D, dk, k, 0).reshape(shape + (D,))
        v["rk"], v["e2"] = s.slice(v["rk"]), s.slice(v["e2"])
        s.nz = np.concatenate([chain((16, (3, 1)), N0, dk, "nz", j).reshape(2, D)[[0, int(s.on("places of noise"))]] for j in range(s.lay.cts)])
        s.ym = [chain(law, 256, dk, "ym", k) for k, law in enumerate(s.c["ym"])]
        s.gm, s.iv = uniform(Q1, 36 * 128, dk, "gm").reshape(36, 128), interval(HL, 24, dk, "lane-interval")
        s.lm = (s.iv + chain((51,), 24, dk, "lane")).reshape(3, 8)
        s.lm[:, 0] = near(s.lm[:, 0], -sum(45**k * s.lm[:, k] for k in range(1, 8)))
        s.piece, s.coin = [Hs("piece", s.st, s.sid, k) for k in (1, 2, 3)], [Hs("toss-rnd", s.st, s.sid, k) for k in (1, 2, 3)]
        s.hook("draws")
        s.gm[:12, 0], s.gm[12:, 0] = 0, s.lm.reshape(-1)
        s.M = unparts(np.concatenate([y.reshape(2, 128) for y in s.ym] + [s.gm]))
        f = s.maps(v, "Ua", "ct", "Ka", "Kb", "Ub", "Uc", "Ca", "Cb", "Cm")
        sa = (f["ct"] + s.nz) % Q1
        res = cent(sa, p0)
        v["ph"], uc = s.nz - res, cut(f["Uc"] + v["e6"], 14)
        s.e6 = v["e6"]
        s.own = dict(v, e6=v["e6"] + cent(uc * 2**14 - f["Uc"] - v["e6"], Q2))
        early = {"early": {k: s.piece[k - 1] for k in (1, 2, 3) if not s.on("toss %d waits" % k)}}
        return s.send("joint", com=[commit(s.sid, s.i, k, s.coin[k - 1], s.piece[k - 1]) for k in (1, 2, 3)], Ua=enc((f["Ua"] + v["e2"])[s.rank] % Q3), ct=enc((sa - res) // p0 % (Q1 // p0)),
                      Uc=enc(uc), Cm=enc((f["Cm"] + s.M) % Q1), **early,
                      **{k: enc((f[k] + v[e]) % q) for k, e, q in (("Ka", "e0", Q2), ("Kb", "e1", Q2), ("Ub", "e3", Q3), ("Ca", "e4", Q3), ("Cb", "e5", Q3))})

    @turn
    def joint(s, common, private):
        f = s.read(common, Ua_=((R, D), Q3), ct=((s.ns, D), Q1 // p0), Ka=((K, K, D), Q2), Kb=((K, K + 1, D), Q2), Ub=((ROWS, D), Q3), Uc=((6, 2, D), None, 104),
                   Ca=((K, D), Q3), Cb=((NC, D), Q3), Cm=((NC, D), Q1))
        s.sent = s.first = getattr(s, "first", s.sent)
        s.take(common, private, list(f) + ["com"], ["com", "Ua"])
        f["ct"], f["Uc"] = f["ct"] * p0, f["Uc"] * 2**14 % Q2
        s.f, s.com, s.fKa, s.fKb, v, dk = f, common["com"], F(f["Ka"]), F(f["Kb"]), s.v, s.dk(2)
        s.os, s.onn = tri(mm(v["sk"][:, None], v["sk"][None])), tri(mm(v["e1"], stack(v)) + mm(v["uk"], v["e0"]))
        v["lk"] = chain((12, (1, 1)), 10 * D, dk, "lk", 0).reshape(10, D) - s.os
        v["fk"] = chain((13, (1, 1)), 10 * D, dk, "fk", 0).reshape(10, D) - s.onn
        s.hook("key")
        s.pad = np.zeros(10 * D, object)
        count = 10 * D if s.on("pad count") else N0
        s.pad[:count] = s.zs(2, count, Q2)
        s.pad = s.pad.reshape(10, D)
        return s.send("multiply", Ko=enc(cut(s.maps(v, "Ko")["Ko"] + v["fk"] + s.pad, 43)), **s.echo("toss-1", s.coin[0]))

    @turn
    def multiply(s, common, private):
        ko = s.read(common, Ko=((10, D), None, 75))["Ko"]
        s.take(common, private, ["Ko", "open"], ["open"], "toss-1")
        s.t1, v, dk, lay = s.total(1, common["open"]), s.v, s.dk(3), s.lay
        s.f["Ko"] = ko * 2**43 % Q2
        ms = rnd(cent(s.f["Ko"], Q2), UPS)
        s.need(E1_ms=lambda: within(ms, s.m * BMS), E1_mr=lambda: within(cent(s.f["Ko"], Q2) - UPS * ms, s.m * BMR))
        s.mine = [y + x for y, x in zip(s.ym, s.project(s.t1, s.lists(s.own)))]
        s.hook("projections")
        s.need(own_E2=lambda: all(norm2(x) <= b for x, b in zip(s.mine, s.c["pb"])))
        J, L = (np.array(x) for x in zip(*lay.cut))

        def public():
            A, ct = s.A[1], F(s.f["ct"])
            one = lambda a, b: ew(ct[a][:, None].view(ct.v[a][:, None]), A[b])
            sq = ew(A.view(A.v[J][:, IA]), A.view(A.v[L][:, IB])) + ew(A.view(A.v[J][:, IB]), A.view(A.v[L][:, IA])) * (IA != IB)[:, None]
            return F(np.concatenate([one(J, L) + one(L, J), sq], 1) % Q1), (ew(ct[J], ct[L]) + mv(sq % Q1, ms)) % Q1
        s.G, s.dp = s.net.once(("G", s.dg), public)
        hw = np.concatenate([uniform(P, N0, dk, "hm", u).reshape(2, D)[[0, int(s.on("places of hw"))]] for u in range(len(lay.pairs))]).reshape(-1)
        hw[lay.opened - lay.cts * N0] = 0
        hm = unslot(hw.reshape(-1, D))
        pm = np.concatenate([chain((45,), N0, dk, "pm", u).reshape(2, D)[[0, int(s.on("places of pm"))]] for u in range(len(lay.pairs))])
        s.ow = ew(v["ph"][J], v["ph"][L])
        s.dsown = s.ds(v["sk"], v["lk"])
        pf = s.dsown - s.ow + near(pm, s.ow + hm) + (s.dp if s.rank == 0 else 0)
        s.sh = np.concatenate([slots(v["ph"]).reshape(-1), -D * hw % P])
        return s.send("begin", pf=enc(rnd(2**s.bt * (pf * PINV % Q1), Q1) % 2**s.bt), **{"pr%d" % k: enc(x) for k, x in enumerate(s.mine)})

    def opening(s):
        f = s.prog.next()
        s.round += 1
        if f is None:
            return s.send("claim", **s.echo("toss-2", s.coin[1]))
        s.share = f.on(s.sh, s.rank == 0)
        s.hook("opens")
        return s.send("program", op=enc((s.share + s.zs(s.round, s.lay.count, P)) % P))

    @turn
    def begin(s, common, private):
        f = s.read(common, sq=((len(s.lay.opened),), P), **{"pr%d" % k: ((256,), -b) for k, b in enumerate(s.c["bits"])})
        at = s.lay.hidden(s.rank, s.m)
        s.sh[at] = (s.sh[at] + s.read(private, hidden=((len(at),), P))["hidden"]) % P
        s.take(common, private, f)
        s.pr = [f["pr%d" % k] for k in range(NL)]
        for kind, x, b in zip(KINDS, s.pr, s.c["pb"]):
            s.need(**{"E2_" + kind: norm2(x) <= s.m**2 * b})
        s.prog, s.round = Program(s.lay, f["sq"]), 3
        s.need(C7=s.prog.fit)
        return s.opening()

    @turn
    def program(s, common, private):
        t = s.read(common, op=((s.lay.count,), P))["op"]
        s.take(common, private, ["op"])
        s.prog.take(t)
        return s.opening()

    def weigh(s):
        """What toss 2 gives: weights of the linking claims, digits and weights of the lanes, and the totals."""
        apart, groups, Wt, bw, size = s.on("weights by list"), [(Q1, [0]), (Q2, list(range(1, 8))), (Q3, [8 if s.on("claims read the last list") else 2])], [], [], [x.size for x in s.lists(s.own)]
        for g, (q, used) in enumerate(groups):
            w = np.array([uniform(q, 256 * len(used), "toss", s.sid, 2, s.t2, 4 * g + c).reshape(-1, 256) for c in range(4)])
            w = w if apart else w[:, [0] * len(used)]
            l = limbs(w)
            cols = [z for u, k in enumerate(used) for z in (l[:, u].reshape(4, -1, 2, 128).swapaxes(2, 3).reshape(4, -1, 1, D), (l[:, u] @ s.Pi(s.t1, k, size[k])).reshape(4, l.shape[2], -1, D))]
            Wt.append(F(np.concatenate(cols, 2).swapaxes(1, 2), raw=True).conj())
            bw.append(w)
        count, lam, tot = sum(len(t) for _, t in s.prog.opened), np.zeros((3, s.lay.size), object), []
        for l, w in enumerate(s.lane_weights(s.t2, count)):
            at, t0 = 0, 0
            for f, t in s.prog.opened:
                u, at = w[at:at + len(t)], at + len(t)
                t0 += int((u * (t - f.const)).sum())
                for i, c in f.terms:
                    lam[l, i] += u * c
            tot.append(t0 % P)
        lnw = unslot((lam % P).reshape(3, -1, D))
        x, di = lnw[:, s.ns:], []
        for k in range(8):
            di.append(cent(x, 45))
            x = (x - di[-1]) // 45
        return groups, Wt, bw, F(np.stack(di, 1).reshape(24, -1, D)), F(lnw[:, :s.ns]), tot

    @turn
    def claim(s, common, private):
        s.take(common, private, ["open"], ["open"], "toss-2")
        s.t2, v, dk = s.total(2, common["open"]), s.v, s.dk(4)
        s.groups, s.Wt, s.bw, s.di, s.lnw, s.tot = s.net.once(("weigh", s.dg), s.weigh)
        s.need(E3=lambda: inner(s.iv + mv(s.di, s.ow)[:, 0], HL, s.c["mL"]))
        s.cl = s.claims(s.own, s.M, s.lane(s.dsown, -s.maps(v, "ct")["ct"]))
        name = lambda k: "uk" if k == "tk" and not s.on("names of draws") else k
        w = s.w = {k: chain((3,), math.prod(SHAPES[k]) * D, dk, name(k), 1).reshape(SHAPES[k] + (D,)) for k in ANSWERED}
        w["rk"], w["e2"] = s.slice(w["rk"]), s.slice(w["e2"])
        s.ivk = {k: interval(h, 10 * D, dk, k, 1).reshape(10, D) for k, h in (("lk", HLK), ("fk", HFK))}
        for k, law in (("lk", (14,)), ("fk", (15,))):
            w[k] = s.ivk[k] + chain(law, 10 * D, dk, k, 2).reshape(10, D)
        s.hook("masks")
        f = s.maps(w, "Ua", "Ub", "Uc", "Ca", "Cb", "Ko")
        s.fm = s.sec(w)
        s.hook("claims")
        return s.send("toss", cl=enc(s.cl), fm=enc(s.fm), fUa=enc((f["Ua"] + w["e2"])[s.rank] % Q3), fUc=enc(cut(f["Uc"] + w["e6"], 19)), fKo=enc(cut(f["Ko"] + w["fk"], 48)),
                      **{"f" + k: enc((f[k] + w[e]) % Q3) for k, e in (("Ub", "e3"), ("Ca", "e4"), ("Cb", "e5"))})

    @turn
    def toss(s, common, private):
        g = s.g = s.read(common, cl=((36, 128), Q1), fm=((36, 128), Q1), fUa_=((R, D), Q3), fUb=((ROWS, D), Q3), fUc=((6, 2, D), None, 99), fCa=((K, D), Q3), fCb=((NC, D), Q3), fKo=((10, D), None, 70))
        if any(x[4 * i:4 * i + 4].max() >= q for x in (g["cl"], g["fm"]) for i, q in ((1, Q2), (2, Q3))):
            raise Refused("range")
        s.take(common, private, g, ["fUa"])
        return s.send("respond", **s.echo("toss-3", s.coin[2]))

    def challenge(s, total):
        b, ch = shake(1028, "toss", s.sid, 3, total), np.zeros(128, object)
        sign, at = int.from_bytes(b[:4], "little"), 4
        for i in range(96, 128):
            while b[at] % 128 > i:
                at += 1
            k, at = b[at] % 128, at + 1
            ch[i], ch[k] = ch[k], 1 - 2 * (sign >> (i - 96) & 1)
        return wide(ch)

    @turn
    def respond(s, common, private):
        s.take(common, private, ["open"], ["open"], "toss-3")
        ch = s.ch = s.challenge(s.total(3, common["open"]))
        a, b, diag = s.ivk["lk"] - by(ch, s.os), s.ivk["fk"] - by(ch, s.onn), IA == IB
        s.need(E4=lambda: inner(a[diag], HLK, 5 * 2**15) and inner(a[~diag], HLK, 5 * 2**14) and inner(b, HFK, 9 * 2**15))
        an = {k: cent(s.w[k] + by(ch, s.v[k]), Q1) for k in (ANSWERED if not s.corrupt else ("rk", "ck"))}
        s.need(own_E5=lambda: all(within(x, BZ) for x in an.values()))
        return s.send("check", ark=enc(an["rk"][s.rank]), ack=enc(an["ck"]))

    def answers(s, g, f, rk, ck, m, test):
        """E5 on the relations, for the fields f, the first moves g and m parties."""
        an, ch = dict(rk=rk, ck=ck, wk=zeros(K, 2), sk=zeros(K), tk=zeros(K, K), uk=zeros(K, K), cn=zeros(NC), lk=zeros(10)), s.ch
        rest = lambda k, t, q: cent(g["f" + k] * 2**t + by(ch, f[k]) - s.maps(an, k)[k], q)
        test(E5_Ua=lambda: within(rk, BZ) and within(rest("Ua", 0, Q3), BZ))
        y = rest("Ub", 0, Q3)
        x = rnd(y, THETA)
        test(E5_Ub=lambda: within(x, m * BZ) and within(y - THETA * x, m * BZ))
        an["wk"] = x.reshape(K, 2, D)
        y = rest("Uc", 19, Q2)
        x = rnd(y, TH2)
        an["sk"], an["tk"], an["uk"] = digits(x)
        test(E5_Uc_digits=lambda: all(within(an[k], m * BZ) for k in ("sk", "tk", "uk")), E5_Uc_error=lambda: within(y - TH2 * x, m * BC))
        test(E5_Ca=lambda: within(ck, m * BZ) and within(rest("Ca", 0, Q3), m * BZ))
        y = rest("Cb", 0, Q3)
        an["cn"] = rnd(y, THETA)
        test(E5_Cb=lambda: within(an["cn"], m * BZ) and within(y - THETA * an["cn"], m * BZ))
        if "Ko" in f:
            y = rest("Ko", 48, Q2)
            an["lk"] = rnd(y, UPS)
            test(E5_Ko_lk=lambda: within(an["lk"], m * BLK), E5_Ko_error=lambda: within(y - UPS * an["lk"], m * BFK))
        return an

    @turn
    def check(s, common, private):
        a = s.read(common, ark_=((R, D), -14), ack=((K, D), -14))
        s.take(common, private, a, ["ark"])
        f, g, q = s.f, s.g, np.array([Q1] * 4 + [Q2] * 4 + [Q3] * 4 + [Q1] * 24, object)[:, None]
        if not s.corrupt:
            an = s.answers(g, f, a["ark"], a["ack"], s.m, s.need)
            pub = lambda: s.claims(dict(ph=f["ct"], e0=f["Ka"], e1=f["Kb"], e6=f["Uc"], e2=f["Ua"], e3=f["Ub"], **{k: 0 * an[k] for k in ("sk", "wk", "tk", "uk", "rk")}), f["Cm"], 0)
            s.need(E5_claims=lambda: not ((g["fm"] + by(s.ch, wide(g["cl"] - pub()))[:, ::2] - s.sec(an)) % q).any())
            for i, (mod, used) in enumerate(s.groups):
                s.need(**{"E6_Q%d" % (i + 1): all((g["cl"][4 * i + c, 0] - sum(int((s.bw[i][c, u] * s.pr[k]).sum()) for u, k in enumerate(used))) % mod == 0 for c in range(4))})
            ls = cent(g["cl"][12:, 0] + s.lane(s.dp, f["ct"])[:, 0], Q1).reshape(3, 8)
            s.need(E7_bound=within(ls, s.m * BL), E7_sum=all((sum(45**k * ls[l, k] for k in range(8)) - s.tot[l]) % P == 0 for l in range(3)))
        return s.send("final", **s.echo("final"))

    @turn
    def final(s, common, private):
        s.take(common, private, [], echo="final")
        s.passed, s.due = True, None
        s.out = dict(E=s.prog.v.on(s.sh, s.rank == 0), key=s.sh[s.lay.key], mac=s.prog.mac.on(s.sh, s.rank == 0))
        return dict(done=True)


SUMS = dict(ct=Q1 // p0, Ka=Q2, Kb=Q2, Ub=Q3, Ca=Q3, Cb=Q3, Cm=Q1, op=P, fUb=Q3, fCa=Q3, fCb=Q3)
LISTED = ("com", "Ua", "open", "fUa", "ark")
CLAIM = np.repeat(np.array([Q1] * 4 + [Q2] * 4 + [Q3] * 4 + [Q1] * 24, object), 128)


class Session:
    """The coordinator. It runs the honest parties of a round first, so that the adversary net.adv sees their messages. log[step][i] is the message of party i."""

    def __init__(s, net, members):
        s.net, s.ms, s.log, s.by = net, members, {}, {x.i: x for x in members}
        s.honest, s.lay = [x for x in members if not x.corrupt], members[0].lay

    def call(s, name, *a): return getattr(s.net.adv, name)(s, *a) if hasattr(s.net.adv, name) else None

    def gather(s, msgs):
        common, private, some = {}, {x.i: {} for x in s.ms}, msgs[s.ms[0].i]
        for k in some:
            if k in LISTED:
                common[k] = [msgs[x.i][k] for x in s.ms]
            elif k == "tags":
                for x in s.ms:
                    private[x.i]["tags"] = {y.i: msgs[y.i]["tags"].get(x.i) for y in s.ms if y is not x}
            elif k != "early":
                if len({len(m[k]) for m in msgs.values()}) > 1:
                    return None, None
                t = sum(dec(m[k], (-1,)) for m in msgs.values())
                if k == "pf":
                    val = np.concatenate([np.zeros(s.lay.cts * N0, object), slots((-Q1 * rnd(P * (t % 2**s.ms[0].bt), 2**s.ms[0].bt)).reshape(-1, D)).reshape(-1)])
                    s.decoded, common["sq"] = val, enc(val[s.lay.opened])
                    for x in s.ms:
                        private[x.i]["hidden"] = enc(val[s.lay.hidden(x.rank, x.m)])
                else:
                    common[k] = enc(t % (CLAIM if k in ("cl", "fm") else SUMS[k]) if k in SUMS or k in ("cl", "fm") else t)
        return common, private

    def round(s, name, common, private):
        msgs = s.log[name] = {}
        for x in sorted(s.ms, key=lambda x: x.corrupt):
            c = s.call("to", name, x, common) or common
            msgs[x.i] = getattr(x, name)(common=c, private=private[x.i])
            if msgs[x.i] is None:
                return None
        return msgs

    def run(s):
        """True if all honest parties pass the final check."""
        common, private = dict(nonce=[x.nonce for x in s.ms]), {x.i: {} for x in s.ms}
        while s.ms[0].due:
            name = s.ms[0].due
            s.call("reply_" + name, common, private)
            s.last = common, private
            msgs = s.round(name, common, private)
            if msgs is None:
                return False
            if name == "final":
                break
            common, private = s.gather(msgs)
            if common is None:
                return False
        return all(x.passed for x in s.honest)

    def reader(s, whole=True):
        """Definition 1M at the least honest party: None if the run is not good, else the totals and whether all opened values are true. whole=False leaves out the test that the run is whole."""
        net, h = s.net, s.honest[0]
        f, sent, rest = h.f, {x.i: s.log["upload"][x.i] for x in s.honest}, s.honest[1:]
        if whole and any((x.sid, sent[x.i]["Ua"], sent[x.i]["com"]) != (h.sid, enc(f["Ua"][x.rank]), h.com[x.rank]) for x in s.honest):
            return None
        y = f["Ub"] - sum(dec(m["Ub"], (ROWS, D)) for m in sent.values())
        for r, j in enumerate(h.S):
            if j not in sent:
                if any((h.seed, x) not in net.written for x in h.rows(j)):
                    return None
                y = y - mv(np.array([net.written[h.seed, x][0] for x in h.rows(j)]), f["Ua"][r])
        wk = rnd(cent(y, Q3), THETA).reshape(K, 2, D)
        y = f["Uc"] - sum(dec(m["Uc"], (6, 2, D)) * 2**14 for m in sent.values()) - mm(h.Vp[1], wk)
        x = dict(zip(("sk", "tk", "uk"), digits(rnd(cent(y, Q2), TH2))))
        x = {k: a + sum(o.v[k] for o in rest) for k, a in x.items()}
        m, mine = h.maps(x, "ct", "Ka", "Kb"), sent[h.i]
        for k, e, q, t in (("ct", "ph", Q1, p0), ("Ka", "e0", Q2, 1), ("Kb", "e1", Q2, 1)):
            x[e] = cent(f[k] - t * dec(mine[k], f[k].shape) - m[k], q)
        for k, l in enumerate(h.lists(dict(h.own, **x), True)[:7]):
            beta = math.sqrt(1.01596 * l.size * ((7.66111 * P)**2 + p0**2 / 12) if k == 0 else 1.3 * l.size * 4.2**2)
            if k != 2 and length(l) > h.m * math.sqrt(h.c["pb"][k]) / 5 + beta:
                return None
        ph = slots(x["ph"] + h.v["ph"]).reshape(-1, N0)
        val = np.concatenate([ph.reshape(-1)] + [ph[j] * ph[l] % P for j, l in s.lay.pairs])
        return dict(x, val=val, true=all((g.on(val) == t).all() for g, t in h.prog.opened))
