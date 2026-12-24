"""The dealt check of proofs/pingo-wider-check.md at its true sizes: dealing on keys of groups, rows, relation, folding, link and locks."""
import hashlib
from itertools import combinations
from math import ceil, isqrt, sqrt

import numpy as np
from sympy import isprime, sqrt_mod

from _shared_first import STEP, TAILS, shells

P, CUBE = 2**80 - 93, 3  # the extension of degree 3 is F_P[X]/(X^3 - CUBE)
assert isprime(P) and P % 3 == 1 and pow(CUBE, (P - 1) // 3, P) != 1  # so X^3 - CUBE is irreducible
NORM, ROT, RAD, LIMB, CUT_AT, SCALE, TESTS, ROWS = 2**14, 2**22, 2**10, 2**18, 2**35, 2**23, 160, 96
UNIT = 2**12 / STEP  # the scale of kappa, of the pad and of B
UPPER = [int(LIMB * t) - 1 for t in TAILS[:14]] + [1, 1]  # the last rank that a shell allows, in each limb
LOWER = [LIMB - 1] * 14 + [2**12 - 1, 7]
HIGH = [int(np.ceil(RAD * x)) for x in shells()[1]]
PLACE, at = {}, 0
for name, n in dict(direction=257, rank=2, radius=1, pad=1, product=1, squares=30, wrap=2, shell=15, carry=1, rows=ROWS).items():
    PLACE[name], at = slice(at, at + n), at + n
ENTRIES, SHORT = at, 292  # the first 292 entries are no bits, and the rows test them
CENTRE = np.zeros(SHORT, dtype=object)
CENTRE[PLACE["rank"]], CENTRE[PLACE["radius"]] = LIMB // 2, 16 * RAD
obj = lambda x: np.array(list(x), dtype=object)
tolerance = lambda b: STEP + 0.0126 * b + 3e-5
centred = lambda x: (x + P // 2) % P - P // 2


def box(b, kappa=False):
    """(bound on a row of an honest prover, half width of a mask) for the pad B = b."""
    big, theta = int(b * UNIT), SCALE * tolerance(b) / STEP
    size = big / 7 if kappa else sqrt((NORM + 8)**2 + LIMB**2 / 2 + 2**28 + 5.01 * big**2 + 2**21 + 2 * LIMB**2 + HIGH[-1]**2 + 8 * big + 4 * CUT_AT + 8 * theta + 20)
    bound = 600000 if kappa else 2**24
    assert 22.6 * size < bound
    return bound, 24 * bound


def H(*parts, size=64):
    return hashlib.shake_256(b"".join(len(x).to_bytes(8, "little") + x for x in (repr(p).encode() for p in parts))).digest(size)


def numbers(label, n, size, modulus):
    s = H(label, size=size * n)
    return obj(int.from_bytes(s[size * j:size * j + size], "little") % modulus for j in range(n))


ext = lambda label, n=1: numbers(label, 3 * n, 16, P).reshape(3, n)
lift = lambda x: np.stack([obj(x), obj([0] * len(x)), obj([0] * len(x))])
one = lift([1])


def mul(a, b):
    return np.stack([a[0] * b[0] + CUBE * (a[1] * b[2] + a[2] * b[1]), a[0] * b[1] + a[1] * b[0] + CUBE * a[2] * b[2],
                     a[0] * b[2] + a[1] * b[1] + a[2] * b[0]]) % P


dot = lambda a, b: mul(a, b).sum(axis=1, keepdims=True) % P


def big_mul(a, b):
    """The product in GF(2^255) = GF(2)[x]/(x^255 + x^52 + 1)."""
    r = 0
    while b:
        low = b & -b
        r, b = r ^ a * low, b ^ low
    while r >> 255:
        r = (r & (1 << 255) - 1) ^ (r >> 255) ^ (r >> 255) << 52
    return r


def big_pow(a, e):
    r = 1
    while e:
        r, a, e = big_mul(r, a) if e & 1 else r, big_mul(a, a), e >> 1
    return r


assert big_pow(2, 2**255) == 2 and all(big_pow(2, 2**(255 // d)) != 2 for d in (3, 5, 17))
ROOT = big_pow(3, (2**255 - 1) // 31)  # of order 31: GF(32) inside GF(2^255), with five bits on the basis ROOT^i
BASIS = [big_pow(ROOT, i) for i in range(5)]
EMBED = [np.bitwise_xor.reduce(obj([0] + [BASIS[i] for i in range(5) if v >> i & 1])) for v in range(32)]
TIMES = np.array([[EMBED.index(big_mul(a, b)) for b in EMBED] for a in EMBED], dtype=np.uint8)


def combine(weights, small):
    """The sum of weights in GF(2^255) times elements of GF(32), each read on its five low bits."""
    parts = [np.bitwise_xor.reduce(obj([0] + [w for w, v in zip(weights, small) if v >> i & 1])) for i in range(5)]
    return np.bitwise_xor.reduce(obj(big_mul(a, b) for a, b in zip(parts, BASIS)))


class Prime:
    name, sub, add = "p", staticmethod(lambda a, b: (a - b) % P), staticmethod(lambda a, b: (a + b) % P)
    mul, inv = staticmethod(lambda a, b: a * b % P), staticmethod(lambda a: pow(a, -1, P))
    matrix, apply = staticmethod(lambda m: np.array(m, dtype=object)), staticmethod(lambda m, w: m @ w % P)
    stream = staticmethod(lambda label, n: numbers(label, n, 16, P))


class Small:
    name, sub, add = "2", staticmethod(lambda a, b: a ^ b), staticmethod(lambda a, b: a ^ b)
    mul, inv = staticmethod(lambda a, b: TIMES[a, b]), staticmethod(lambda a: int(np.flatnonzero(TIMES[a] == 1)[0]))
    matrix = staticmethod(lambda m: np.array(m, dtype=np.uint8))
    apply = staticmethod(lambda m, w: np.bitwise_xor.reduce(TIMES[m[:, :, None], w[None]], axis=1))
    stream = staticmethod(lambda label, n: np.frombuffer(H(label, size=n), dtype=np.uint8) & 31)


def weights(F, xs, x):
    out = []
    for a in xs:
        top = low = 1
        for b in xs:
            if b != a:
                top, low = int(F.mul(top, F.sub(x, b))), int(F.mul(low, F.sub(a, b)))
        out.append(int(F.mul(top, F.inv(low))))
    return out


class Group:
    """T = 2f + 1 parties 1..T. Each set of a + 1 of them holds a key, and so does each pair."""

    def __init__(self, T, f, a, rng):
        self.T, self.f, self.a, self.S, self.plan = T, f, a, range(1, T + 1), {}
        self.field = lambda F: F.name  # the field in the labels of lock keys and pads
        self.key = {G: rng.bytes(32) for g in {2, a + 1} for G in combinations(self.S, g)}
        self.L = {F: dict(zip(self.S, weights(F, list(self.S), 0))) for F in (Prime, Small)}

    def readers(self, i):
        """The receivers of dealer i in cyclic order. The first f - 1 read listed values."""
        return [(i + k - 1) % self.T + 1 for k in range(1, self.T)]

    def maps(self, i, F):
        if (i, F) not in self.plan:
            xs, s, a, neg = self.readers(i), self.f - 1, self.a, (lambda v: int(F.sub(0, v)))
            rows = [weights(F, xs[s:], xs[p]) for p in range(s)]
            col = [[int(p == j) for j in range(s)] if p < s else [neg(rows[j][p - s]) for j in range(s)] for p in range(len(xs))]
            memo = {(): {(): 1}}

            def wedge(B):
                if B not in memo:
                    memo[B] = out = {}
                    for J, c in wedge(B[1:]).items():
                        for j in set(range(s)) - set(J):
                            K, t = tuple(sorted(J + (j,))), int(F.mul(col[B[0]][j], c))
                            out[K] = int(F.add(out.get(K, 0), neg(t) if K.index(j) % 2 else t))
                return memo[B]
            sets, polys, listed = (list(combinations(range(n), k)) for n, k in ((len(xs), a), (s, a - 1), (s, a)))
            draft = {}
            for p in range(len(xs)):
                mine = [n for n, B in enumerate(sets) if p in B]
                sign = lambda c, B: neg(c) if B.index(p) % 2 else c
                draft[p] = mine, F.matrix([[sign(wedge(tuple(q for q in sets[n] if q != p)).get(J, 0), sets[n]) for n in mine] for J in polys])
            D = F.matrix([[wedge(B).get(K, 0) for B in sets] for K in listed]) if listed else None
            cut = [F.matrix([[0 if j in J or K != tuple(sorted(J + (j,))) else neg(1) if K.index(j) % 2 else 1 for K in listed] for J in polys]) for j in range(s)]
            self.plan[i, F] = sets, len(polys), draft, D, cut, F.matrix([weights(F, xs[s:], 0), weights(F, xs[s:], i)])
        return self.plan[i, F]

    def deal(self, i, label, count, F):
        """Random sharings known to i: the values, each party's draft, and the part that each reader subtracts."""
        sets, size, draft, D, cut, ends = self.maps(i, F)
        xs, batches = self.readers(i), -(-count // size)
        w = np.stack([F.stream((self.key[tuple(sorted([i] + [xs[p] for p in B]))], label, i, F.name), batches) for B in sets])
        flat = lambda m: m.T.ravel()[:count]
        drafts = {xs[p]: flat(F.apply(m, w[mine])) for p, (mine, m) in draft.items()}
        listed = F.apply(D, w) if D is not None else None
        parts = {xs[j]: flat(F.apply(m, listed)) for j, m in enumerate(cut)} if D is not None else {}
        value, drafts[i] = F.apply(ends, np.stack([drafts[j] for j in xs[self.f - 1:]]))
        return dict(value=value, draft=drafts, part=parts, F=F, listed=0 if listed is None else listed.size, root=digests(parts))

    def pad(self, j, label, make, F):
        total = 0
        for l in self.S:
            if l != j:
                x = make((self.key[min(j, l), max(j, l)], "pad", self.field(F), label))
                total = F.add(total, x) if j < l else F.sub(total, x)
        return total


digests = lambda parts: {j: H("part", j, list(map(int, x))) for j, x in parts.items()}


def point(deal, j, rules=()):
    """Party j's points of a deal, or None if its part has another count or range, or is not the one under the root."""
    if j not in deal["part"]:
        return deal["draft"][j]
    if "formats" not in rules and not below(deal["part"][j], len(deal["draft"][j]), P if deal["F"] is Prime else 32):
        return None
    if "parts" not in rules and digests({j: deal["part"][j]})[j] != deal["root"][j]:
        return None
    return deal["F"].sub(deal["draft"][j], deal["part"][j])


def three_squares(n, rng):
    if isqrt(n)**2 == n:
        return [isqrt(n), 0, 0]
    while True:
        x = 2 * (int.from_bytes(rng.bytes(16), "little") % (isqrt(n) // 2 + 1))
        p = n - x * x
        if p < 4096:
            for y in range(isqrt(p) + 1):
                if isqrt(p - y * y)**2 == p - y * y:
                    return [x, y, isqrt(p - y * y)]
        elif isprime(p):
            a, b = p, sqrt_mod(p - 1, p)
            while b * b > p:
                a, b = b, a % b
            return [x, b, isqrt(p - b * b)]


def ring(kappa, c):
    """kappa times c, for the symmetric kappa with these 128 coefficients."""
    full = np.concatenate([kappa, [0], -kappa[:0:-1]])
    return sum(int(c[e]) * np.concatenate([-full[256 - e:], full[:256 - e]]) for e in np.flatnonzero(c))


def signs(h, rows, n):
    """Rows with entries in -2..2, from the bytes below 255 of a stream."""
    s = np.frombuffer(H("rows", h, size=rows * n * 9 // 8 + 64), dtype=np.uint8)
    return (s[s < 255][:rows * n].astype(np.int64) % 5 - 2).reshape(rows, n)


def rows_term(b, R, x, y, z):
    """The weighted sum of y + R x - z."""
    return (mul(b, lift(y - z)).sum(axis=1, keepdims=True) + mul(b @ R.astype(object) % P, lift(x)).sum(axis=1, keepdims=True)) % P


def fill(X, Y, x0):
    size = 1 << X.shape[1].bit_length()
    zeros = lambda n: np.zeros((3, n), dtype=object)
    return np.concatenate([X, x0, zeros(size - 1 - X.shape[1])], axis=1), np.concatenate([Y, zeros(size - Y.shape[1])], axis=1)


NAMES = "norm upper lower radius pad1 pad2 floor ceiling up down".split()


def claim(x, kappa, mu, x0, pub, h, R, z, drop=()):
    """All relations of a call as one claim <X, Y> = Z. It is affine in x, kappa, mu and x0, values or points alike."""
    g, w = (lambda name: x[PLACE[name]]), ext(("weights", h), 29 + len(z))
    b = {name: w[:, n:n + 1] * (name not in drop) for n, name in enumerate(NAMES)}
    bits = w[:, 10:29] * obj([1] * 16 + [int("wrap" not in drop)] * 2 + [1])
    a, rad, f = g("direction"), g("radius")[0], g("product")[0]
    k, e = np.concatenate([ring(kappa, pub["c"]), g("pad")]) % P, np.concatenate([[1 - g("shell").sum()], g("shell")])
    r, flags = g("rank") + pub["shift"] - LIMB * g("wrap"), np.concatenate([e, g("wrap"), g("carry")])
    n = pub["o"] + sum(m + d - 2 * d * m << l for l, (m, d) in enumerate(zip(mu, pub["flip"]))) - 2**13 * g("carry")[0] - 2**12
    sign = np.concatenate([np.repeat(b[name] * (1 if name in ("norm", "pad1") else -1), 3, axis=1) for name in NAMES], axis=1)
    X = lift(np.concatenate([a, k, g("squares"), flags, r, [rad]]) % P)
    Y = np.concatenate([4 * b["norm"] * a, 4 * (b["pad1"] + b["pad2"]) * k + 4 * (b["floor"] - b["ceiling"]) * (pub["O"] @ a % P), sign * g("squares"), bits * flags,
                        4 * b["upper"] * (e @ pub["upper"] - r[0]), 4 * b["lower"] * (e @ LOWER - r[1]), 4 * b["radius"] * (e @ HIGH - rad) + 4 * (b["down"] - b["up"]) * f], axis=1) % P
    known, B2, tol = SCALE * n + pub["half"], pub["B"]**2, pub["tol"]
    Z = (b["norm"] * (4 * (NORM + 8)**2 + 1) - b["upper"] - b["lower"] - b["radius"] + b["pad1"] * (4 * B2 + 1) + b["pad2"] * (4 * B2 - 8 * k[-1] - 1)
         + b["floor"] * (4 * CUT_AT * f - 1) - b["ceiling"] * (4 * CUT_AT * (f + 1) + 1) + b["up"] * (4 * known - 4 * tol - 1) - b["down"] * (4 * known + 4 * tol + 1)
         + (bits * flags).sum(axis=1, keepdims=True))
    if "rows" not in drop:
        Z = Z - rows_term(w[:, 29:], R, x[:SHORT] - CENTRE, g("rows")[:len(z)], z)
    return *fill(X, Y, x0), Z % P


def pool_claim(x, kappa, y, x0, pub, h, R, z, drop=()):
    """The relations of a pool: the block masks, the masks of tests and the halves are bits, the parities are true, and kappa is short."""
    m, w = pub["tests"].shape[1], ext(("weights", h), len(x) + TESTS + len(z))
    half = x[m + TESTS:].reshape(TESTS, -1) @ obj(2 << u for u in range(len(x[m + TESTS:]) // TESTS))
    gap = x[m:m + TESTS] + pub["tests"].astype(object) @ x[:m] - pub["parity"].astype(object) - half
    bits = w[:, :len(x)] * x % P
    Z = bits.sum(axis=1, keepdims=True) - rows_term(w[:, len(x) + TESTS:], R, kappa, y, z)
    if "link" not in drop:
        Z = Z - (w[:, len(x):len(x) + TESTS] * gap).sum(axis=1, keepdims=True)
    return *fill(lift(x % P), bits, x0), Z % P


def fold(X, Y, Z, h, mask, sent=None):
    """Halvings. The prover (sent = None) makes two masked values for each level, and a verifier reads them."""
    out, half, level = [], pow(2, -1, P), 0
    while X.shape[1] > 1:
        m = X.shape[1] // 2
        dX, dY, pair = X[:, m:] - X[:, :m], Y[:, m:] - Y[:, :m], mask[:, 2 * level:2 * level + 2]
        if sent is None:
            out.append((np.concatenate([dot(X[:, :m], Y[:, :m]), dot(X[:, m:] + dX, Y[:, m:] + dY)], axis=1) - pair) % P)
        two = (sent or out)[level]
        g0, g2 = (two + pair)[:, :1], (two + pair)[:, 1:]
        h = H("level", h, two.tolist())
        t = ext(h)
        X, Y = (X[:, :m] + mul(t, dX)) % P, (Y[:, :m] + mul(t, dY)) % P
        Z = (mul(g0, mul(t - one, t - 2 * one)) * half - mul(Z - g0, mul(t, t - 2 * one)) + mul(g2, mul(t, t - one)) * half) % P
        level += 1
    return X, Y, Z, h, out


def short_rows(x, mask, first, bound, rng, rows=ROWS, half=None):
    """Masks y from a box, drawn again until each z = y + R x lies in the smaller box. Gives (y, masked y, hash, R, z, tries)."""
    (b, Y), tries = bound, 0
    small, odd = np.array(centred(x if half is None else x * 2 % P), dtype=np.int64), 1 if half is None else 2
    while True:
        tries += 1
        y = rng.integers(-Y, Y + 1, rows)
        v = (obj(y.tolist()) - mask[:rows]) % P
        h = H("first", first, v.tolist())
        R = signs(h, rows, len(x))
        z = odd * y + R @ small
        if (z % odd == 0).all() and abs(z // odd).max() <= Y - b:
            return obj(y.tolist()), v, h, R, obj((z // odd).tolist()), tries


def finish(make, deals, values, v, h, R, z, rules, more):
    """The folding of a proof whose masked entries v and rows z are fixed."""
    mask = deals[-1]["value"][-63:].reshape(3, 21)
    h = H("second", h, z.tolist())
    X, _, _, last, sent = fold(*make(values, mask[:, 20:], h, R, z, rules), h, mask)
    return dict(deals=deals, v=v, z=z, sent=sent, x=X, last=last, **more)


def roots(deals, rules): return [] if "parts" in rules else [sorted(d["root"].items()) for d in deals]


def below(values, count, bound):
    """True for a list of count integers in [0, bound)."""
    return len(values) == count and all(0 <= x < bound for x in values)


def check_point(j, proof, make, first, at, size, bound, rules, rows=ROWS):
    """Party j's point of the check value of a proof, or None if a test fails. The verifier computes first, the hash of all that
    came before the row masks, and fixes their place at, the count of rows and all shapes."""
    masks, v, z = [point(d, j, rules) for d in proof["deals"]], proof["v"], proof["z"]
    shapes = below(v, at + ROWS, P) and len(z) == rows and proof["x"].shape == (3, 1) and [s.shape for s in proof["sent"]] == [(3, 2)] * 10
    if any(m is None for m in masks) or ("formats" not in rules and not shapes) or ("rows" not in rules and max(map(abs, z)) > bound[1] - bound[0]):
        return None
    mask = np.concatenate(masks)
    h = H("first", first, v[at:at + len(z)].tolist())
    R, h, fmask = signs(h, len(z), size), H("second", h, z.tolist()), mask[-63:].reshape(3, 21)
    X, Y, Z, h, _ = fold(*make((v + mask[:len(v)]) % P, fmask[:, 20:], h, R, z, rules), h, fmask, proof["sent"])
    return (mul(ext((h, proof["x"].tolist())), X - proof["x"]) + mul(proof["x"], Y) - Z) % P if h == proof["last"] else None


def blind(G, i, label): return G.deal(i, ("blind", label), 3, Prime), G.deal(i, ("blind", label), 51, Small)


def wide(small):
    """An element of GF(2^255) from 51 elements of GF(32)."""
    return combine([1 << k for k in range(51)], small)


long_value = lambda label: int.from_bytes(H(label, size=32), "little") >> 1


def key_part(G, j, i, label):
    """The part of keeper i's key that it shares with party j."""
    seed = lambda F: (G.key[min(i, j), max(i, j)], "key", G.field(F), label, i)
    return (ext(seed(Prime)), long_value(seed(Small))) if i != j else (0 * one, 0)


def opened(shares): return (sum(s[0] for s in shares) % P).ravel().tolist(), np.bitwise_xor.reduce(obj(s[1] for s in shares))
def lock_key(G, i, label): return opened([key_part(G, j, i, label) for j in G.S])


def lock_share(G, j, i, view, deals, delta, delta2, rules=(), label=None):
    """Party j's two messages toward the key of keeper i: its part of the key, and its weighted point of blind times check value, under pads on the view.
    None if it refuses a part of a blind."""
    x, y, key = point(deals[0], j, rules), point(deals[1], j, rules), key_part(G, j, i, label or view)
    if x is None or y is None:
        return None
    first = key[0] + G.L[Prime][j] * mul(x.reshape(3, 1), delta) + G.pad(j, (view, i), ext, Prime)
    return first % P, key[1] ^ big_mul(EMBED[G.L[Small][j]], big_mul(wide(y), delta2)) ^ G.pad(j, (view, i), long_value, Small)
