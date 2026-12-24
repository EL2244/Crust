"""Parts of the toys on tables of inputs for Pingo with helpers (wider_check_inputs.py, helpers_ahead_inputs.py).

Fields, points, trees, the wedge dealing, the folding, and a small attempt: a direction of six values, a bound kappa of one value, scores of 8 bits.
"""
from functools import lru_cache
from itertools import combinations, product

import numpy as np

import _dealt_proof as D
from _dealt_proof import EMBED, TIMES, big_mul, big_pow, combine, obj, signs, wide
from _inputs_kit import H, Net, Party, Refused, controls, flow, step, xor

P, p, TWO = 2**255 - 19, D.P, 0  # TWO names GF(32), whose sums of 51 or fewer are elements of GF(2^255)
num = lambda b: int.from_bytes(b, "little")
add = lambda m, a, b: (a + b) % m if m else a ^ b
sub = lambda m, a, b: (a - b) % m if m else a ^ b
mul = lambda m, a, b: a * b % m if m else TIMES[a, b]
inv = lambda m, a: pow(int(a), -1, m) if m else D.Small.inv(a)
vec = lambda m, x: obj(int(v) for v in x) if m else np.array(list(x), np.uint8)
total = lambda m, xs, n: sum(xs, vec(m, [0] * n)) % m if m else np.bitwise_xor.reduce(np.stack([vec(m, [0] * n), *xs]))
ints = lambda x: [int(v) for v in np.ravel(x)]
below = lambda x, n, bound: isinstance(x, list) and len(x) == n and all(type(v) is int and 0 <= v < bound for v in x)
big = lambda *label: num(flow(32, "L", *label)) >> 1
scale = lambda w, x: big_mul(EMBED[w], x)


def draw(m, n, *label):
    """n values of a stream: residues, or elements of GF(32)."""
    s = flow(40 * n if m else n, *label)
    return obj(num(s[40 * j:40 * j + 40]) % m for j in range(n)) if m else np.frombuffer(s, np.uint8) & 31


@lru_cache(None)
def lag(m, xs, x):
    out = []
    for a in xs:
        top = low = 1
        for b in xs:
            if b != a:
                top, low = int(mul(m, top, sub(m, x, b))), int(mul(m, low, sub(m, a, b)))
        out.append(int(mul(m, top, inv(m, low))))
    return tuple(out)


phi = lambda m, U, j: lag(m, (0, *U), j)[0]
at = lambda m, pts, x=0: total(m, [mul(m, w, vec(m, v)) for w, v in zip(lag(m, tuple(pts), x), pts.values())], len(next(iter(pts.values()))))
value = lambda m, c, x: sum(a * pow(x, e, m) for e, a in enumerate(c)) % m


def coefficients(m, pts):
    """The coefficients, lowest first, of the polynomial modulo m through these points."""
    out = [0] * len(pts)
    for j, y in pts.items():
        c = [y]
        for u in pts:
            if u != j:
                c = [((c[e - 1] if e else 0) - u * (c[e] if e < len(c) else 0)) * inv(m, (j - u) % m) % m for e in range(len(c) + 1)]
        out = [(a + b) % m for a, b in zip(out, c)]
    return out


class Field:
    """The field of a check: residues modulo P, or the cubic extension modulo p. An array has one row for each coordinate."""

    def __init__(s, m, deg): s.m, s.deg, s.one = m, deg, obj([1] + [0] * (deg - 1)).reshape(deg, 1)
    def lift(s, x): return s.one * obj(x) % s.m
    def mul(s, a, b): return D.mul(a, b) if s.deg == 3 else a * b % s.m
    def dot(s, a, b): return s.mul(a, b).sum(axis=1, keepdims=True) % s.m
    def coins(s, n, *label): return draw(s.m, s.deg * n, "coins", *label).reshape(s.deg, n)
    def read(s, x): return obj(x).reshape(s.deg, -1)


FP, FK = Field(P, 1), Field(p, 3)


def tree(name, leaves):
    """The root and all paths. A node names its position."""
    depth = max(len(leaves) - 1, 0).bit_length()
    node = {2**depth + k: x for k, x in enumerate(leaves + [bytes(32)] * (2**depth - len(leaves)))}
    for q in range(2**depth - 1, 0, -1):
        node[q] = H("node", name, q, node[2 * q], node[2 * q + 1])
    return node[1], [[node[(2**depth + k >> l) ^ 1] for l in range(depth)] for k in range(len(leaves))]


def climb(name, size, k, leaf, path):
    q = 2**max(size - 1, 0).bit_length() + k
    for other in path:
        leaf, q = H("node", name, q >> 1, *((other, leaf) if q & 1 else (leaf, other))), q >> 1
    return leaf if q == 1 else None


@lru_cache(None)
def plan(m, S, i, degree, a):
    """The wedge dealing of i to the others of S. The first s receivers after i in cyclic order read parts."""
    xs = tuple(S[(S.index(i) + k) % len(S)] for k in range(1, len(S)))
    x, s = [S.index(j) + 1 for j in xs], len(xs) - degree - 1
    a, neg = min(a, s + 1), lambda v: int(sub(m, 0, v))
    rows = [lag(m, tuple(x[s:]), x[q]) for q in range(s)]
    col = [[int(q == j) for j in range(s)] if q < s else [neg(rows[j][q - s]) for j in range(s)] for q in range(len(xs))]

    @lru_cache(None)
    def wedge(B):
        out = {} if B else {(): 1}
        for J, c in wedge(B[1:]).items() if B else ():
            for j in set(range(s)) - set(J):
                K, t = tuple(sorted(J + (j,))), int(mul(m, col[B[0]][j], c))
                out[K] = int(add(m, out.get(K, 0), neg(t) if K.index(j) % 2 else t))
        return out
    sets, polys, listed = (list(combinations(range(n), k)) for n, k in ((len(xs), a), (s, a - 1), (s, a)))
    sign = lambda c, odd: neg(c) if odd % 2 else c
    draft = {xs[q]: [[(n, sign(wedge(tuple(y for y in B if y != q)).get(J, 0), B.index(q))) for n, B in enumerate(sets) if q in B] for J in polys] for q in range(len(xs))}
    cut = {xs[j]: [[(n, sign(1, K.index(j))) for n, K in enumerate(listed) if j not in J and K == tuple(sorted(J + (j,)))] for J in polys] for j in range(s) if listed}
    return dict(groups=[tuple(sorted([i, *(xs[q] for q in B)])) for B in sets], size=len(polys), draft=draft, cut=cut, free=xs[s:],
                listed=[[(n, wedge(B).get(K, 0)) for n, B in enumerate(sets)] for K in listed])


class Deal:
    """count random sharings of degree "degree" from i, under a label. key gives the key of a group."""

    def __init__(s, m, S, i, degree, a, count, label):
        s.m, s.S, s.i, s.count, s.label, s.plan = m, S, i, count, (label, i, m, degree), plan(m, S, i, degree, a)
        s.batches, s.U = -(-count // s.plan["size"]), tuple(s.plan["cut"])

    def apply(s, rows, get): return np.stack([total(s.m, [mul(s.m, c, get(n)) for n, c in r], s.batches) for r in rows]).T.ravel()[:s.count]
    def streams(s, key): return lru_cache(None)(lambda n: draw(s.m, s.batches, "deal", key(s.plan["groups"][n]), s.plan["groups"][n], s.label))
    def draft(s, key, j): return s.apply(s.plan["draft"][j], s.streams(key))
    def parts(s, listing): return {u: ints(s.apply(s.plan["cut"][u], lambda n: vec(s.m, listing[n]))) for u in s.U}

    def make(s, key):
        """The listing, the values and the point of the dealer."""
        w = s.streams(key)
        pts = {s.S.index(j) + 1: s.apply(s.plan["draft"][j], w) for j in s.plan["free"]}
        return [ints(total(s.m, [mul(s.m, c, w(n)) for n, c in r], s.batches)) for r in s.plan["listed"]], at(s.m, pts), at(s.m, pts, s.S.index(s.i) + 1)


def bound_deals(deals, parts):
    """One tree for deals that a signer lists together. The leaf of u holds all its parts."""
    S, name = deals[0].S, [d.label for d in deals]
    root, paths = tree(name, [H("part", name, u, [q.get(u) for q in parts]) for u in S])
    return root, {u: dict(parts=[q.get(u) for q in parts], path=paths[n]) for n, u in enumerate(S) if any(u in q for q in parts)}


def fill(F, X, Y, x0):
    size = 1 << X.shape[1].bit_length()
    zeros = lambda n: np.zeros((F.deg, n), dtype=object)
    return np.concatenate([X, x0, zeros(size - 1 - X.shape[1])], axis=1), np.concatenate([Y, zeros(size - Y.shape[1])], axis=1)


def fold(F, X, Y, Z, h, mask, sent=None):
    """Halvings. The prover (sent = None) makes two masked values for each level and the last value. A verifier gives its point of the check value."""
    out, half, one, l = [], inv(F.m, 2), F.one, 0
    while X.shape[1] > 1:
        n = X.shape[1] // 2
        dX, dY, pair = X[:, n:] - X[:, :n], Y[:, n:] - Y[:, :n], mask[:, 2 * l:2 * l + 2]
        if sent is None:
            out.append(ints((np.concatenate([F.dot(X[:, :n], Y[:, :n]), F.dot(X[:, n:] + dX, Y[:, n:] + dY)], axis=1) - pair) % F.m))
        two = (sent or out)[l]
        g, h = F.read(two) + pair, H("level", h, two)
        t = F.coins(1, h)
        X, Y = (X[:, :n] + F.mul(t, dX)) % F.m, (Y[:, :n] + F.mul(t, dY)) % F.m
        Z = (F.mul(g[:, :1], F.mul(t - one, t - 2 * one)) * half - F.mul(Z - g[:, :1], F.mul(t, t - 2 * one)) + F.mul(g[:, 1:], F.mul(t, t - one)) * half) % F.m
        l += 1
    if sent is None:
        return out + [ints(X)]
    x = F.read(sent[l])
    return (F.mul(F.coins(1, h, sent[l]), X - x) + F.mul(x, Y) - Z) % F.m


levels = lambda places: places.bit_length()
folded = lambda F, sent, n: isinstance(sent, list) and len(sent) == n + 1 and all(below(x, F.deg * (1 if l == n else 2), F.m) for l, x in enumerate(sent))


def rows_term(w, R, x, y, z): return (w * (y - z + R.astype(object) @ x)).sum(axis=1, keepdims=True)


def short_rows(x, mask, first, b0, rng, rows):
    """Row masks from a box, drawn again until all sums lie in the smaller box. Gives masks, masked masks, hash, matrix and sums."""
    for _ in range(2**13):
        y = rng.integers(-24 * b0, 24 * b0 + 1, rows)
        v = ints((obj(y.tolist()) - mask) % p)
        h = H("rows", first, v)
        R = signs(h, rows, len(x))
        z = obj(y.tolist()) + R.astype(object) @ x
        if all(abs(t) <= 23 * b0 for t in z) or max(map(abs, x)) > b0:  # a long entry: a cheater sends what it has
            return obj(y.tolist()), v, h, R, ints(z)
    raise Refused("base")


def link_claim(x, kappa, y, x0, tests, parity, h, R, z):
    """Twins, masks of tests and halves are bits, the parities are true, and kappa is short."""
    (t, m), w = tests.shape, FK.coins(len(x) + len(tests) + len(z), "weights", h)
    hb = (len(x) - m - t) // max(t, 1)
    gap = x[m:m + t] + tests.astype(object) @ x[:m] - obj(parity) - x[m + t:].reshape(t, hb) @ obj(2 << u for u in range(hb))
    Z = (w[:, :len(x)] * x).sum(axis=1, keepdims=True) - (w[:, len(x):len(x) + t] * gap).sum(axis=1, keepdims=True) - rows_term(w[:, len(x) + t:], R, kappa, y, z)
    return *fill(FK, FK.lift(x), w[:, :len(x)] * x % p, x0), Z % p


def squares(n, m):
    """Three squares with the sum n, or with this sum modulo m if n is negative."""
    if n >= 0:
        return next([x, y, z] for x, y, z in product(range(7), repeat=3) if x * x + y * y + z * z == n)
    return next([int(r), y, 0] for y in range(99) for r in [D.sqrt_mod((n - y * y) % m, m)] if r is not None)


class Small:
    """A small attempt. The response is one residue, its image is a multiple, and the score is kappa times the inner product of the direction with public signs."""
    bits, nk, early, short, later, rows, tests, b0, bk, q, cells, width, G = 8, 1, 6, 12, 13, 8, 12, 128, 16, 2**61 - 1, 2**61 - 1, 1, 7**20
    centre, fair, late, levels, dirs, wide, grid, tail = obj([0] * 12), 7, 15, 5, 6, 4, 6, 3  # the last five are sizes on seeds, and of the first level with a secret coin

    def mask(s, y, use): return y % 2**40
    def fits(s, v, n, sets, room): return len(v) == n and all(type(y) is int and abs(y) < room for y in v)

    def piece(s, rng, i): return obj([int(rng.integers(s.q))])
    def public(s, key, rng): return dict(t=int(s.G * key[0] % s.q))
    def shape(s, share): return dict(kappa=[1 + H("kappa", share)[0] % 2])
    def coin(s, rng): return int(rng.integers(128))
    def draw(s, rng): return dict(x=rng.integers(-1, 2, 6).tolist())
    def twist(s, *name): return H("twist", *name)
    def mu(s, pk, ctx, msg): return H("mu", pk, (ctx + msg)[:len(ctx) % 256], (ctx + msg)[len(ctx) % 256:])  # the length of the context takes one byte
    def pick(s, pk, mu, cells, count): return H("pick", mu, ints(cells)), ints(cells)
    def signs(s, rot, ct): return [1 - 2 * (b & 1) for b in H(rot, ct)[:6]]
    def score(s, aux, st, rot, ct, rng): return aux["kappa"][0] * sum(a * r for a, r in zip(st["x"], s.signs(rot, ct)))
    def respond(s, st, ct, share): return obj([st["y"] + num(ct[:6]) * share[0]])
    def combine(s, pk, pick, z): return (pick, ints(z)) if (s.G * z[0] - pick[1][0] - num(pick[0][:6]) * pk["t"]) % s.q == 0 else None
    def verify(s, pk, ctx, msg, sig): return sig[0][0] == s.pick(pk, s.mu(pk, ctx, msg), sig[0][1], 0)[0] and bool(s.combine(pk, sig[0], sig[1]))

    def commit(s, pk, aux, st, rot, rng):
        st["y"] = int(rng.integers(s.q))
        return obj([s.G * st["y"] % s.q])

    def entries(s, m, aux, st, rot, ct, n, carry, rng):
        return squares(4 * (6 - sum(a * a for a in st["x"])) + 1, m) + squares(4 * (4 - aux["kappa"][0]**2) + 1, m) + [carry]

    def vectors(s, F, x, kappa, bits, pub, h, R=None, z=None, free=(0, 0)):
        """The claim in 24 places, which are six rows of four: the direction and two constants, then kappa, squares and bits."""
        w, chi, dealt = F.coins(4 + s.bits + len(z or ()), "weights", h), obj(pub.get("chi") or [0] * s.bits), R is not None
        flags = x[12:13] if dealt else bits - 2 * x[13:]
        beta = (bits if dealt else flags) * (1 - 2 * chi) + chi
        n = pub["o"] + beta @ obj(1 << l for l in range(s.bits)) - 2**s.bits * x[12] - dealt * 2**(s.bits - 1)
        a, g, zeros = np.concatenate([x[:6], obj(free)]), w[:, 4:4 + len(flags)], obj([0] * (9 - len(flags)))
        X = F.lift(np.concatenate([a, kappa, x[6:12], flags, zeros]))
        Y = np.concatenate([4 * w[:, :1] * a + w[:, 2:3] * kappa[0] * obj(s.signs(pub["rot"], pub["ct"]) + [0, 0]), 4 * w[:, 1:2] * kappa,
                            w[:, :1] * x[6:9], w[:, 1:2] * x[9:12], g * flags, F.lift(zeros)], axis=1)
        Z = 25 * w[:, :1] + 17 * w[:, 1:2] + w[:, 2:3] * n + (g * flags).sum(axis=1, keepdims=True)
        return X, Y % F.m, (Z - (rows_term(w[:, 4 + s.bits:], R, x[:12], x[13:13 + len(z)], z) if dealt else 0)) % F.m

    def claim(s, F, x, kappa, bits, x0, pub, h, R=None, z=None):
        X, Y, Z = s.vectors(F, x, kappa, bits, pub, h, R, z)
        return *fill(F, X, Y, x0), Z
    depth = 5


class Full:
    """The attempt of dealt_check_toy.py at true sizes, for five signers on stock pieces, with the stock verifier."""
    fair = 7
    bits, nk, early, short, later, rows, tests, b0, bk, cells, width, depth, centre = 13, 128, 259, 292, 310, 96, 160, 2**24, 600000, 1024, 1280, 10, D.CENTRE

    def __init__(s):
        from _shared_first import CUT, PS, ROUNDING, WINDOW, rime
        s.steer, s.M, s.PS, s.cut, s.b = rime("_steer"), rime("_mldsa"), PS, CUT, 0.0742
        s.steer.FILTER[65], s.q, s.B, turn = 1001, s.M.Q, int(s.b * D.UNIT), np.exp(1j * np.pi * np.arange(256) / 256)
        s.fft, s.ifft = (lambda x: np.fft.fft(x * turn.conj())), (lambda x: (np.fft.ifft(x) * turn).real)
        s.var = np.repeat([107500**2 / 5, 21500**2 / 5 - ROUNDING], [5, 6])[:, None]
        s.window = (D.ceil(1.56 / D.STEP), D.ceil((1.56 + WINDOW) / D.STEP))

    def piece(s, rng, i):
        while True:
            x = (rng.integers(-4, 5, (11, 256)) * ((np.arange(2816).reshape(11, 256) + i) % 5 < 3)).ravel()
            hat = s.shape(x)["hat"]**2
            if 49 * hat.mean() + 44.76 * hat.std() <= (s.B / D.UNIT)**2:
                return x

    def image(s, pk, y): return (s.M.mat_vec(pk["A"], y[:1280], s.M.ZETAS) + y[1280:]) % s.q

    def public(s, key, rng):
        seed = rng.bytes(32)
        pk = dict(A=s.M.expand_a(s.PS, seed))
        t1, t0 = s.M.power2round(s.image(pk, key))
        return dict(pk, t1=t1, pk=s.M.pk_encode(seed, t1), key=s.steer.Key(s.PS, pk["A"], t0, 21500, flips=6))

    def shape(s, share):
        x = s.fft(share.reshape(11, 256))
        gamma = (abs(x)**2 / s.var).sum(axis=0)
        need = D.UNIT * np.sqrt(gamma / (1 - max(1200**2 / s.var[-1, 0], 32 * 1183**2 / s.var[0, 0])))
        k = np.rint(s.ifft(need)[:128]).astype(np.int64)
        spectrum = lambda: s.fft(np.concatenate([k, [0], -k[:0:-1]])).real
        k[0] += int(np.ceil((need - spectrum()).max())) + 1
        return dict(x=x, gamma=gamma, kappa=k.tolist(), hat=spectrum() / D.UNIT)

    def coin(s, rng):
        e = int(rng.geometric(1 - 2**(-1 / 256))) - 1
        return e if e < 256 * 14 else 256 * round((sum(s.window) / 2 + 4096 - 128) / 256) + e % 256

    def draw(s, rng):
        g = rng.standard_normal(257)
        hat = g / np.linalg.norm(g)
        return dict(hat=hat, x=np.floor(D.NORM * hat + rng.random(257)).astype(np.int64).tolist() + rng.integers(D.LIMB, size=2).tolist())

    @lru_cache(64)
    def twist(s, *name):
        g = np.random.default_rng(num(H("twist", *name)))
        q, r = np.linalg.qr(g.standard_normal((257, 257)))
        O = q * np.sign(np.diag(r))
        return dict(O=O, whole=np.rint(O * D.ROT).astype(np.int64).astype(object), shift=obj(g.integers(D.LIMB, size=2).tolist()))

    def commit(s, pk, aux, st, rot, rng):
        from scipy.stats import chi
        r = (obj(st["x"][257:]) + rot["shift"]) % D.LIMB
        l = st["shell"] = max(l for l in range(16) if r[0] <= D.UPPER[l] and r[1] <= D.LOWER[l])
        st["radius"] = chi.isf(s.cut + (1 - s.cut) * rng.uniform(D.TAILS[l + 1] if l < 15 else 0, D.TAILS[l]), 257)
        g, n0 = st["radius"] * rot["O"] @ st["hat"], rng.standard_normal((11, 256)) * np.sqrt(s.var)
        pull = s.fft(g[:256]) / aux["hat"] - (1 - np.sqrt(1 - aux["gamma"] / aux["hat"]**2)) / aux["gamma"] * (aux["x"].conj() * s.fft(n0) / s.var).sum(axis=0)
        st["g"], st["y"] = g, np.rint(n0 + s.ifft(aux["x"] * pull)).astype(np.int64).ravel()
        w = s.image(pk, st["y"])
        return obj((((w + (w >> 10)) >> 13) % 1024).tolist())

    def mu(s, pk, ctx, msg): return s.M.message_hash(pk["pk"], ctx, msg)

    def pick(s, pk, mu, cells, count):
        offset, w1, ct, _ = s.steer.steer(pk["key"], mu, ((2 * np.array(ints(cells)) + count) * s.q >> 11) % s.q)
        return ct, (offset, w1)

    def bound(s, aux, ct):
        kc = D.ring(obj(aux["kappa"]), s.M.sample_in_ball(s.PS, ct))
        return kc, s.B**2 - kc @ kc

    def score(s, aux, st, rot, ct, rng):
        kc, room = s.bound(aux, ct)
        y = (-(kc.astype(float) @ st["g"][:256] + room**0.5 * st["g"][256]) / D.UNIT - (s.B / D.UNIT)**2 / 2) / D.STEP
        return int(y // 1) + int(rng.random() < np.expm1(D.STEP * (y % 1)) / np.expm1(D.STEP))

    def fixed(s): return dict(B=s.B, half=round(D.SCALE * (s.B / D.UNIT)**2 / 2 / D.STEP), tol=int(D.SCALE * D.tolerance(s.b) / D.STEP), upper=D.UPPER)

    def entries(s, m, aux, st, rot, ct, n, carry, rng):
        (kc, room), a, u, l, c = s.bound(aux, ct), obj(st["x"][:257]), obj(st["x"][257:]) + rot["shift"], st["shell"], s.fixed()
        rad, pad, r = round(D.RAD * st["radius"]), D.isqrt(room), u % D.LIMB
        inner = np.append(kc, pad) @ (rot["whole"] @ a)
        f = inner // D.CUT_AT
        e = D.SCALE * n + c["half"] + rad * f
        ranges = ((D.NORM + 8)**2 - a @ a, r[0] * (D.UPPER[l] - r[0]), r[1] * (D.LOWER[l] - r[1]), rad * (D.HIGH[l] - rad), room - pad**2, 2 * pad - room + pad**2,
                  inner - D.CUT_AT * f, D.CUT_AT * (f + 1) - inner, c["tol"] - e, c["tol"] + e)
        if not (0 <= ranges[0] < 2**19 and abs(e) <= c["tol"]):  # the test of step 8 on the entries
            raise Refused("base")
        return [rad, pad, f] + [y for x in ranges for y in D.three_squares(int(4 * x + 1), rng)] + ints(u // D.LIMB) + [int(j == l) for j in range(1, 16)] + [carry]

    def claim(s, F, x, kappa, bits, x0, pub, h, R, z):
        c = dict(c=s.M.sample_in_ball(s.PS, pub["ct"]), shift=pub["rot"]["shift"], O=pub["rot"]["whole"], o=pub["o"], flip=pub["chi"], **s.fixed())
        return D.claim(x, kappa, bits, x0, c, h, R, obj(z))

    def respond(s, st, ct, share): return obj((st["y"][:1280] + s.M.times(s.M.sample_in_ball(s.PS, ct), share[:1280])).tolist())
    def combine(s, pk, pick, z): return s.steer.combine(s.PS, pk["A"], pk["t1"], pick[1][1], pick[0], s.M.sample_in_ball(s.PS, pick[0]), (pick[1][0] + np.array(ints(z))) % s.q)
    def verify(s, pk, ctx, msg, sig): return s.M.stock_verify(s.PS, pk["pk"], ctx, msg, sig)
