"""Ideal parts and keys for frazil_forms_inputs.py (Tables A to C of proofs/frazil.md, section 9).

Seeds, points, pads, chains, locks, tables, rows and bundles are real, and so is the place e_u on slots. Keys come from an honest dealer. Set-ups, and the gates and the check of a batch, are ideal.
A batch passes if all honest preparers hold one name, one choice of spread and, on slots, the true sums for e_u. Only nonces lie in several slots. Tests of the base have no name here and are never dropped.
"""
import os
from collections import Counter, defaultdict
from functools import reduce

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _inputs_kit import Net, Refused, controls, rising, step
from _inputs_kit import Party as Base
from _moulin_tables_points import *

PP, ZERO, KINDS = 60392640 * Q + 1, bytes(32), ("attempt", "kit", "coin")
KEYS = [Key(np.random.default_rng(77))]
ROWS = {"3": (3, {}), "2": (2, dict(primes=SMALL)), "2f": (2, dict(primes=SMALL, G=32))}
consts = lru_cache(None)(lambda row, f, n0: Consts(ROWS[row][0], f, f + 2, 2 * f + 1, n0, **ROWS[row][1]))
canon = lambda x: sorted((k, canon(v)) for k, v in x.items()) if isinstance(x, dict) else x
under = lambda x, m: type(x) is int and 0 <= x < m
row_of = lambda x, n, m: type(x) in (list, tuple) and len(x) == n and all(under(y, m) for y in x)
ints = lambda x: [int(v) for v in x]
ksum = lambda xs: reduce(int.__xor__, xs, 0)
FIT = dict(f=1, T=3, row="3", opts="", slots=(0,), roles="inside", circuit="own", spread="place", cap=10 ** 6, sets=())


def small(j, v):
    """A product in GF(2^256) with a point under 8."""
    r = (v if j & 1 else 0) ^ (v << 1 if j & 2 else 0) ^ (v << 2 if j & 4 else 0)
    return r & MASK ^ r >> 256 ^ r >> 256 << 2 ^ r >> 256 << 5 ^ r >> 256 << 10


@lru_cache(None)
def gw(zeros, at, one, n):
    """The value at 'at' of the polynomial over GR(2^n, 3) with these zeros and the value 1 at 'one'."""
    r = np.array([1, 0, 0])
    for u in zeros:
        d, e, inv = (gpoint(one) - gpoint(u)) % 2 ** n, 7 * 8 ** (n - 1) - 1, np.array([1, 0, 0])
        while e:
            inv, d, e = gmul(inv, d, n) if e & 1 else inv, gmul(d, d, n), e >> 1
        r = gmul(r, gmul((gpoint(at) - gpoint(u)) % 2 ** n, inv, n), n)
    return r


def gdeal(rng, v, slot, f, points, n):
    """Points of polynomials of degree f over GR(2^n, 3), with the value v[i] at the point slot[i]."""
    co, at, out = [rng.integers(0, 2 ** n, (len(v), 3)) for _ in range(f)], np.array([gpoint(a) for a in range(8)])[slot], {}
    for j, x in points.items():
        y = np.zeros((len(v), 3), np.int64)
        for c in co:
            y = gmul(y + c, (gpoint(x) - at) % 2 ** n, n)
        y[:, 0] += v
        out[j] = y % 2 ** n
    return out


def gstar(x, s, n):
    """The sum of x_l s_l^* over GR(2^n, 3)."""
    one = lambda a, b: (star(a & 511, b) + (star(a >> 9, b) % 2 ** n << 9)) % 2 ** n
    p = [sum(one(x[:, i], s[:, k - i]) for i in range(3) if 0 <= k - i < 3) for k in range(5)]
    return np.stack([p[0] - p[3], p[1] - p[3] - p[4], p[2] - p[4]], -1) % 2 ** n


def roles(pro, prep, S, at, size, garble=False):
    """The rule of a profile: a panel of this size for a place or an attempt. Under option (1) the parties that do not sign come first."""
    ring = pro["holders"] if pro["roles"] == "all" else prep
    order = [ring[(at + i) % len(ring)] for i in range(len(ring))]
    order = sorted(order, key=lambda j: j in S) if S else order
    return tuple(sorted(order[:len(prep) - len(S) if garble and S and pro["roles"] == "others" else size]))


def slot_map(pro, spread, index):
    """The number of the slot of each place of a nonce."""
    k = len(pro["slots"])
    return np.arange(2816) // 256 % k if spread else np.full(2816, index % k)


class Seeds(Holder):
    def __init__(s, seeds, j): s.seeds, s.j = seeds, j


class Public:
    """What rho and t give."""

    def __init__(k, K): k.pk, k.A, k.finish, k.K, k.memo = K.pk, K.A, K.finish, K.pick, {}

    def pick(k, mu, w, kappa, d1, i):
        at = (mu, w.tobytes(), H(kappa, d1, i))
        if at not in k.memo:
            k.memo[at] = k.K(mu, w, at[2])
        return k.memo[at]


class World:
    """The holders and the ideal parts."""

    def __init__(W, net, make, N=5, M=4, corrupt=(1,), told=(), **more):
        W.net, W.rng, W.all, W.bad = net, net.rng, tuple(range(1, N + 1)), tuple(corrupt)
        W.pro = pro = dict(FIT, holders=W.all, prep=W.all[:M], M=M, **more)
        pro.setdefault("lanes", tuple(range(N + 1, N + 1 + pro["T"] - pro["f"])))
        W.f, W.C, W.four = pro["f"], consts(pro["row"], pro["f"], comb(M if "4" in pro["opts"] else N, pro["f"])), "4" in pro["opts"]
        W.p, W.setups, W.made, W.truth, W.terms, W.secret = {j: make(W, j, j in corrupt) for j in W.all}, {}, {}, {}, {}, net.rng.bytes(32)
        for j, p in W.p.items():
            p.profile = dict(pro, **dict(told).get(j, {}))
        W.K, W.pub, W.first = KEYS[0], Public(KEYS[0]), W.setup(W.all)
        W.kid = W.key()
        W.su = W.setup(pro["sets"][0], admit=True) if W.four else W.first

    def forms(W, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        W.net.met.add(rule)
        return rule not in W.net.drop

    def setup(W, hs, f=None, admit=False):
        su, f = W.rng.bytes(16), f or W.f
        W.setups[su] = x = dict(hs=hs, f=f, seeds={U: W.rng.bytes(32) for U in combinations(hs, f)}, pair={p: W.rng.bytes(32) for p in combinations(W.all, 2)})
        for j in hs:
            W.p[j].setups[su] = dict(x, seeds={U: k for U, k in x["seeds"].items() if j not in U}, pair={l: x["pair"][min(j, l), max(j, l)] for l in W.all if l != j})
            W.p[j].admitted |= {su} if admit else set()
        return su

    def points(W, su): return {j: j if W.forms("numbers") else n + 1 for n, j in enumerate(W.setups[su]["hs"])}

    def key(W):
        """An honest dealer. It gives the name of the key, or None if an honest holder refuses."""
        pro, K, C, salt = W.pro, W.K, W.C, W.rng.bytes(64)
        deal = lambda v, at, m: (lambda r: {j: (v + sum(x * pow(j - at, i + 1, m) for i, x in enumerate(r))) % m for j in W.all})([W.rng.integers(0, m, len(v)).astype(v.dtype) for _ in range(W.f)])
        lanes, gam = [deal(K.s[:1280] % Q, at, Q) for at in pro["lanes"]], deal((C.g * K.gam % PP).astype(object), 0, PP)
        ring = [gdeal(W.rng, K.s % 2 ** C.n, np.full(2816, a), W.f, {j: j for j in W.all}, C.n) for a in pro["slots"]] if len(pro["slots"]) > 1 else []
        got = {j: p.dealt(salt=salt, pk=K.pk, lanes=[x[j] for x in lanes], gam=gam[j], ring=[x[j] for x in ring], su=None if W.four else W.first, pro=pro) for j, p in W.p.items()}
        W.kids = got
        return got[W.all[-1]] if None not in got.values() else None

    def draw(W, rng, circuit):
        """A nonce from the circuit of the request."""
        x = W.C.nonce(rng)
        if circuit == "shared":      # all places of a part read one index and one run of fair bits, with signs apart
            x = np.repeat(abs(x[[0, 1280]]), [1280, 1536]) * (1 - 2 * rng.integers(0, 2, 2816))
        if circuit == "paired":      # two slots read the same positions
            for a in (0, 512, 1280, 1792, 2304):
                x[a + 256:a + 512] = x[a:a + 256]
        return x

    def outputs(W, run):
        """The outputs of a name at each holder of the set-up."""
        rid, C, su = run["rid"], W.C, W.setups[run["su"]]
        if rid not in W.made:
            rng, pm = np.random.default_rng(list(H(W.secret, rid))), W.points(run["su"])
            val, out, slots = Seeds(W.family(su["seeds"], run["prep"]), None), {j: {} for j in pm}, np.array(W.pro["slots"])
            for kind, n in zip(KINDS, run["counts"]):
                for a in range(n):
                    lab, at, true = (rid, kind, a), {j: {} for j in pm}, {}
                    if kind == "attempt":
                        x, where = W.draw(rng, run["circuit"]), slot_map(W.pro, run["spread"], a)
                        true.update(x=x, where=where)
                        x1, x2 = gdeal(rng, x[:1280], slots[where[:1280]], su["f"], pm, C.n), gdeal(rng, x[1280:], slots[where[1280:]], su["f"], pm, C.n)
                        e = (W.K.u(x) - val.src((lab, "r"), 256, 2 ** C.n)) % 2 ** C.n
                        g = (C.g * W.K.gam - val.src((lab, "gamma"), 128, PP)) % PP if C.form == 2 else None
                        [at[j].update(x1=x1[j], x2=x2[j], eu=[e], times=1, eg=g, where=where) for j in pm]
                    if kind == "kit" or kind == "attempt" and C.form == 2:
                        o, (lo, hi) = int(rng.integers(2 ** RING)), C.coin(rng)
                        e = (o - lo - int(val.src((lab, "mask"), 1, C.m0, to=2 ** RING, mod=2 ** RING)[0])) % 2 ** RING
                        bits = true["bits"] = C.bits_of(o, hi)
                        r = [[int.from_bytes(rng.bytes(32), "little") for _ in range(su["f"])] for _ in bits]
                        [at[j].update(eo=e, bits=[reduce(lambda v, y: small(pm[j], v ^ y), c, 0) ^ b for b, c in zip(bits, r)]) for j in pm]
                    W.truth[rid, kind, a] = true
                    [out[j].update({(kind, a): at[j]}) for j in pm]
            W.made[rid] = out
        return W.made[rid]

    def family(W, seeds, prep): return seeds if W.forms("all sets") else {U: k for U, k in seeds.items() if set(U) <= set(prep)}
    def cover(W, *a): return kval("cover", *a) >> 4 * (not W.forms("whole covers"))
    def arc(W, d): return W.C.arc(d) if W.forms("arcs of the row") else consts("2", W.f, W.C.pieces).arc(d)

    def verdict(W, rid, who, fail=False):
        """Join and Verdict. Gives the last digest, or None."""
        runs = [W.p[j].runs.get(rid) for j in who if not W.p[j].corrupt]
        true = [sum(x) % 2 ** W.C.n for x in zip(*W.terms.get(rid, {}).values())]
        ok = not fail and None not in runs and len({r["spread"] for r in runs}) == 1 and all(len(r["eu"]) == len(true) and all((a == b).all() for a, b in zip(r["eu"], true)) for r in runs)
        [W.p[j].passed(rid, ok) for j in who if rid in W.p[j].runs]
        return H("last", rid) if ok else None
