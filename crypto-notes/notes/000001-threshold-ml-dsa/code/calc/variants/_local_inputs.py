"""The world of local_cores_inputs.py: sizes, rings, values with their linear forms, an ideal engine and a record of what the functionality allows."""
import functools
import importlib
import sys
from pathlib import Path

import _inputs_kit as kit
from _inputs_kit import *
from _local_tables import TABLES

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
ml = importlib.import_module("_mldsa")      # FIPS 204 on vectors
Q = kit.PRIME = ml.Q      # forms are taken modulo q
TABLE = np.array(TABLES["cores, 25 sign"]["table"], float) / 2.0 ** 63
I16 = pow(16, -1, Q)


def add(a, b):
    """The sum of forms, in place on a copy, which is faster on long forms."""
    if isinstance(b, np.ndarray):
        return NotImplemented
    out = Lin.__new__(Lin)
    out.c = subtract(dict(a.c), b.c if isinstance(b, Lin) else {0: int(b)}, -1)
    return out


def subtract(r, p, t):
    for k, v in p.items():
        v = (r.get(k, 0) - t * v) % Q
        if v:
            r[k] = v
        else:
            r.pop(k, None)
    return r


Lin.__add__ = Lin.__radd__ = add


def rng_of(*a): return np.random.default_rng(list(flow(16, *a)))


class Size:
    """ML-DSA-65 itself, or polynomials of ten coefficients with three signs in a challenge."""

    def __init__(z, full):
        z.full, (z.n, z.k, z.l, z.tau) = full, (256, 6, 5, 49) if full else (10, 3, 2, 3)
        z.eta = 4 if full else 2000      # s2 lies on [-eta, eta), wide at the small size so that the margin counts
        z.margin = 8 * z.tau * (2 * z.eta - 1)
        z.places, z.tw = z.n * z.k, np.exp(1j * np.pi * np.arange(z.n) / z.n)
        z.row = dict(sigma=124000, B=0.011, table="printed", filter=1700, dense=90) if full else dict(sigma=1600, B=0.011, table="printed", filter=3, dense=90)

    def auto(z, x): return np.rint((np.fft.ifft((np.abs(np.fft.fft(x.reshape(-1, z.n) * z.tw)) ** 2).sum(0)) * np.conj(z.tw)).real)
    def energy(z, x): return (z.auto(x)[1:(z.n + 1) // 2] ** 2).sum()
    def matrix(z, rho): return ml.expand_a(ml.SETS[65], rho) if z.full else rng_of("A", rho).integers(0, Q, (z.places, z.n * z.l))
    def mv(z, A, x): return ml.mat_vec(A, x % Q, ml.ZETAS) if z.full else np.array(A.astype(object) @ x.astype(object) % Q, np.int64)

    def times(z, c, x):
        if z.full:
            return ml.times(c, x)
        X, out = x.reshape(-1, z.n), 0
        for e in map(int, np.flatnonzero(c)):
            out = np.concatenate([-X[:, z.n - e:], X[:, :z.n - e]], axis=1) * int(c[e]) + out
        return out.ravel()

    def ball(z, mu, w1):
        if z.full:
            ct = hashlib.shake_256(mu + ml.w1_encode(ml.SETS[65], w1)).digest(48)
            return ct, ml.sample_in_ball(ml.SETS[65], ct)
        ct, c = H(mu, w1 % 16), np.zeros(z.n, np.int64)      # w1Encode reads four bits of each place
        r = rng_of(ct)
        c[r.choice(z.n, z.tau, replace=False)] = r.choice([-1, 1], z.tau)
        return ct, c


class Ring:
    """GR(16, w), in which the top has its points."""

    def __init__(g, w): g.w, g.low, g.one = w, {3: (0, 1), 5: (0, 2)}[w], np.eye(w, dtype=np.int64)[0]
    def at(g, j): return (j >> np.arange(g.w)) & 1

    def mul(g, a, b):
        o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (2 * g.w - 1,), np.int64)
        for i in range(g.w):
            o[..., i:i + g.w] += a[..., i:i + 1] * b
        for i in range(2 * g.w - 2, g.w - 1, -1):
            for e in g.low:
                o[..., i - g.w + e] -= o[..., i]
        return o[..., :g.w] % 16

    @functools.lru_cache(None)
    def inv(g, a):
        o = g.one
        for _ in range((2 ** g.w - 1) * 8 - 1):
            o = g.mul(o, np.array(a))
        return o

    @functools.lru_cache(None)
    def weight(g, j, O, x=0):
        o = g.one
        for i in O:
            o = o if i == j else g.mul(o, g.mul(g.at(x) - g.at(i), g.inv(tuple((g.at(j) - g.at(i)) % 16))))
        return o


RINGS = {w: Ring(w) for w in (3, 5)}


@functools.lru_cache(None)
def weight(j, O, x=0):
    o = 1
    for i in O:
        o = o if i == j else o * (x - i) * pow(j - i, -1, Q) % Q
    return o


class V:
    """Numbers modulo m, with a form for each. Points of a top have w coordinates."""

    def __init__(v, n, f, m): v.n, v.f, v.m = n % m, f, m
    def __add__(a, b): return V(a.n + b.n, None if a.f is None else a.f + b.f, a.m) if isinstance(b, V) else V(a.n + b, a.f, a.m)
    def __mul__(a, t): return V(a.n * t, None if a.f is None else a.f * int(t), a.m)
    def __sub__(a, b): return a + b * -1
    def __getitem__(a, i): return V(a.n[i], None if a.f is None else a.f[i], a.m)
    def cast(a, m): return V(a.n, a.f, m)
    def times(a, z, c): return V(z.times(c, a.n), None if a.f is None else z.times(c, a.f), a.m)

    def term(a, g, j, O):
        """The point times its Lagrange weight among O, and coordinate 0 of it for a top."""
        return a * weight(j, O) if a.n.ndim == 1 else V(g.mul(g.weight(j, O), a.n)[:, 0], None if a.f is None else a.f * weight(j, O), 16)

    def dots(a, chi):
        n = np.array([(a.n.T * row % a.m).sum(-1) for row in chi])
        return V(n, None if a.f is None else np.array([sum(x * int(t) for x, t in zip(a.f, row)) + Lin() for row in chi], object), a.m)


def join(parts): return V(np.concatenate([p.n for p in parts]), None if parts[0].f is None else np.concatenate([p.f for p in parts]), parts[0].m)


class World(Net):
    """The ideal parts. sym says whether values carry forms."""

    def __init__(n, seed=0, drop=(), full=False, sym=True):
        super().__init__(seed, drop)
        n.size, n.sym, n.secret_seed = Size(full), sym and not full, n.rng.bytes(32)
        n.val, n.setups, n.cores, n.batches, n.keys, n.pre, n.log, n.lie, n.events, n.allowed = set(), {}, {}, {}, {}, {}, {}, set(), set(), []

    def stream(n, key, count, *label):
        name = repr(plain(label))
        return np.array([Lin({n.var.setdefault((key, name, i), len(n.var) + len(n.keyvars) + 1): 1}) for i in range(count)], object)

    def draw(n, key, count, m, *label, val=False):
        x = np.frombuffer(flow(4 * count, key, label), "<u4").astype(np.int64)
        f = n.stream(key, count, *label) if n.sym else None
        if val and n.sym:
            n.val.update(k for y in f for k in y.c)
        return V(x, f, m)

    def share(n, value, f, seed, C, g, *label):
        """Points of degree f. The adversary is shown those of C."""
        top = value.m == 16
        r, count = rng_of(seed, label), len(value.n)
        co = [V(r.integers(0, value.m, (count, g.w) if top else count), n.stream(seed, count, label, i) if n.sym else None, value.m) for i in range(f)]

        @functools.lru_cache(None)
        def point(j):
            out, x = V(value.n[:, None] * g.one, value.f, 16) if top else value, g.one
            for i, a in enumerate(co):
                x = g.mul(x, g.at(j))
                out = out + (V(g.mul(a.n, x), None if a.f is None else a.f * pow(j, i + 1, Q), 16) if top else a * pow(j, i + 1, Q))
            return out
        if n.sym:
            [n.show(point(c).f) for c in C]
        return point

    def echelon(n, forms):
        known = n.close()
        rank = {v: 1 if v in n.val else 2 for (k, _, _), v in n.var.items() if k not in known} | dict.fromkeys(n.keyvars, 0)
        pivots = {}

        def reduce(form, keep=False):
            r = {k: v for k, v in form.c.items() if k in rank}
            while r:
                lead = max(r, key=lambda k: (rank[k], k))
                if lead not in pivots:
                    if keep:
                        inv = pow(r[lead], -1, Q)
                        pivots[lead] = {k: v * inv % Q for k, v in r.items()}
                    return False
                subtract(r, pivots[lead], r[lead])
            return True
        [reduce(x, True) for x in forms]
        return rank, pivots, reduce

    def key(n):
        """True if the view fixes a sum on the key."""
        rank, pivots, _ = n.echelon(n.forms)
        return any(rank[k] == 0 for k in pivots)

    def shows(n, forms): return any(map(n.echelon(n.forms)[2], forms))

    def more(n):
        """True if the view fixes a sum on cores, tops, dithers, nonces or the key that the functionality does not show."""
        rank, pivots, _ = n.echelon(n.forms)
        inside = n.echelon([x for allow in n.allowed for x in allow()])[2]
        return any(rank[k] < 2 and not inside(Lin(p)) for k, p in pivots.items())

    def setup(n, name, j, keys, C):
        """Seeds on a run of pair keys. They are known once a key toward a holder outside C is."""
        su = n.setups.setdefault(name, dict(seed=flow(32, n.secret_seed, name), honest=set(), C=C))
        if j not in C:
            su["honest"].add(j)
            [n.rule((k,), su["seed"]) for l, k in keys.items() if l not in C]

    def core(n, su, name, b=None, dealers=None, f=None, g=None, share=1):
        """A block: residues of its dealers, the index of their sum and points. The seeds and the name fix it."""
        if (su, name) not in n.cores:
            S, r = n.setups[su], rng_of(n.setups[su]["seed"], name)
            line = np.arange(len(b)) // share      # the line of each place
            xi = r.integers(0, Q, (len(dealers), len(b)))[:, line]
            told = xi.copy()
            told[-1] = (told[-1] - Q // 4 * ("tie" in n.lie)) % Q      # a cheater's bits name another residue
            index = ((-xi % 16 << b) + (np.minimum(told + told // 1023, 2 ** 23 - 1) >> 23 - b)).sum(0) % 2 ** (b + 4)
            value = V(xi.sum(0), n.draw(S["seed"], len(b), Q, "core", name, val=True)[line].f, Q)
            if n.sym and set(dealers) <= S["C"]:
                n.show(value.f)
            n.cores[su, name] = dict(value=value, index=index, b=b, point=n.share(value, f, S["seed"], S["C"], g, "xi", name), false="tie" in n.lie)
        return n.cores[su, name]

    def enter(n, su, rid, j, plan):
        B = n.batches.setdefault((su, rid), dict(plans={}, views={}, tops={}))
        B["plans"][j] = plan

    def dither(n, su, rid, a, holder):
        """The dither of a holder in an attempt, or for holder 0 the one from seeds that nobody knows."""
        key = n.F(n.setups[su]["seed"], "known to", holder)
        if holder in n.setups[su]["C"]:
            n.tell(key)
        return n.draw(key, n.size.places, 16, "dither", rid, a, val=True)

    def passes(n, su, rid, prep):
        """All honest preparers have joined with one plan and hold one view, and no tie is false."""
        B, good = n.batches[su, rid], n.setups[su]["honest"] & set(prep)
        one = lambda d: good <= d.keys() and len({repr(plain(d[j])) for j in good}) == 1
        return one(B["plans"]) and one(B["views"]) and not any(n.cores[su, x]["false"] for at in B["plans"][min(good)]["atts"] for x in at)

    def top(n, su, rid, a, names, J, P, holders, g):
        """Points of W, the top of the core plus the carry against J and the shared dithers."""
        B, mid = n.batches[su, rid], P["r2"] - 4
        if a not in B["tops"]:
            cores = [n.cores[su, x] for x in names]
            digits = np.concatenate([c["index"] >> c["b"] - mid for c in cores])
            seen = sum(1 << e for e in P["groups"])      # the middle digits that the carry reads
            bare = V((digits >> mid) + ((digits & seen) + (J[:len(digits)] & seen) >> mid), n.draw(n.setups[su]["seed"], len(digits), 16, "top", rid, a, val=True).f, 16)
            W = sum((n.dither(su, rid, a, h)[:len(digits)] for h in holders), bare)
            B["tops"][a] = dict(bare=bare, W=W, xi=join([c["value"] for c in cores]), point=n.share(W, P["f"], n.setups[su]["seed"], n.setups[su]["C"], g, "W", rid, a))
        return B["tops"][a]

    def make_key(n, su, name, pieces, f, g, target):
        """Key generation on the engine, or by a dealer if su is its seed. Only the target key counts as the key."""
        if name not in n.keys:
            seed, C = (n.setups[su]["seed"], n.setups[su]["C"]) if isinstance(su, bytes) else su
            r, z = rng_of(seed, name), n.size
            s2 = r.integers(-z.eta, z.eta, z.places)
            odd = V(2 * s2 + 1, (n.secret(z.places) if target else np.array([Lin()] * z.places, object)) if n.sym else None, Q)
            rho = r.bytes(32)
            t = (z.mv(z.matrix(rho), sum(pieces.values())) + s2) % Q
            n.keys[name] = dict(odd=odd, rho=rho, t=t, point=n.share(odd, f, seed, C, g, "key", name))
        return n.keys[name]
