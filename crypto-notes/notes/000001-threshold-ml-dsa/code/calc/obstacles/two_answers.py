"""Figures of proofs/two-nonce-token.md: the key from tokens that are answered twice.

Run: python3 two_answers.py
It uses the standard library alone. All recoveries and the tests of Theorem 2 inside them use exact integers.
The shares of section 2 take the norm of 1/g from its values at the complex roots, in floating point.
"""
import cmath
import functools
import math
import random

N = 256
Q = 8380417
TAU = 49


def mul(a, b):
    """Product in Z[X]/(X^n + 1), by packing the coefficients into one integer."""
    n = len(a)
    w = max(abs(x) for x in a).bit_length() + max(abs(x) for x in b).bit_length() + n.bit_length() + 2
    w = (w + 7) // 8
    half = 1 << (8 * w - 1)

    def pack(v):
        pos = b"".join(max(x, 0).to_bytes(w, "little") for x in v)
        neg = b"".join(max(-x, 0).to_bytes(w, "little") for x in v)
        return int.from_bytes(pos, "little") - int.from_bytes(neg, "little")

    offset = int.from_bytes(half.to_bytes(w, "little") * (2 * n), "little")
    raw = (pack(a) * pack(b) + offset).to_bytes(2 * n * w, "little")
    c = [int.from_bytes(raw[i * w:(i + 1) * w], "little") - half for i in range(2 * n)]
    return [c[i] - c[i + n] for i in range(n)]


def norm_adj(f):
    """The norm of f and the product of its other conjugates, so that f * adj = norm."""
    if len(f) == 1:
        return f[0], [1]
    flip = [x if i % 2 == 0 else -x for i, x in enumerate(f)]
    nrm, adj = norm_adj(mul(f, flip)[0::2])
    up = [0] * len(f)
    up[0::2] = adj
    return nrm, mul(flip, up)


def norm(f):
    while len(f) > 1:
        f = mul(f, [x if i % 2 == 0 else -x for i, x in enumerate(f)])[0::2]
    return f[0]


def sub(a, b):
    return [x - y for x, y in zip(a, b)]


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def ternary(rng):
    return [rng.randrange(3) - 1 for _ in range(N)]


def challenge(rng):
    c = [0] * N
    for i in range(N - TAU, N):
        j = rng.randrange(i + 1)
        c[i], c[j] = c[j], 1 - 2 * rng.randrange(2)
    return c


def gauss(rng, dev):
    return [round(dev * math.sqrt(-2 * math.log(1 - rng.random())) * math.cos(2 * math.pi * rng.random())) for _ in range(N)]


class Pair:
    """The public values of two requests on one token."""

    def __init__(self, rng):
        self.rho = ternary(rng), ternary(rng)
        self.c = challenge(rng), challenge(rng)
        self.delta = sub(*self.rho)
        self.gamma = sub(*self.c)

    def fit(self, earlier):
        if sum(self.delta) % 2 == 0:  # then both norms are even
            return False
        self.nd, self.ng = norm(self.delta), norm(self.gamma)
        return math.gcd(self.nd, self.ng) == 1 and all(math.gcd(self.nd, p.nd) == 1 for p in earlier)

    @functools.cached_property
    def ad(self):
        return norm_adj(self.delta)[1]

    @functools.cached_property
    def ag(self):
        return norm_adj(self.gamma)[1]


def draw(rng, n):
    """n pairs that meet condition (a): a pair that misses it is drawn again."""
    pairs, tries = [], 0
    while len(pairs) < n:
        p = Pair(rng)
        tries += 1
        if p.fit(pairs):
            pairs.append(p)
    return pairs, tries


def product(polys):
    out = polys[0]
    for p in polys[1:]:
        out = mul(out, p)
    return out


def condition_b(pairs, beta):
    """beta |1/g| < 1/2, in integers."""
    adj = product([p.ad for p in pairs])
    return 4 * beta * beta * sum(x * x for x in adj) < math.prod(p.nd for p in pairs) ** 2


def recover(pairs, diffs):
    """The algorithm of Theorem 2 on one polynomial."""
    total = math.prod(p.nd for p in pairs)
    x = [0] * N
    for p, a in zip(pairs, diffs):
        rest = total // p.nd
        weight = rest * pow(rest, -1, p.nd) * pow(p.ng, -1, p.nd)
        x = [(u + weight * v) % total for u, v in zip(x, mul(p.ag, a))]
    quot = x
    for p in pairs:
        quot = mul(quot, p.ad)
    r = [(2 * v + total) // (2 * total) for v in quot]
    return sub(x, mul(product([p.delta for p in pairs]), r))


def lift(v):
    return [(x + Q // 2) % Q - Q // 2 for x in v]


def answers(rng, p, s, narrow, same=True):
    """Two responses modulo q, lifted, and their difference. With same=False they lie on two tokens."""
    y0, y1 = gauss(rng, 60000), gauss(rng, narrow)
    z1 = lift([x % Q for x in add(add(y0, mul(p.rho[0], y1)), mul(p.c[0], s))])
    if not same:
        y0, y1 = gauss(rng, 60000), gauss(rng, narrow)
    z2 = lift([x % Q for x in add(add(y0, mul(p.rho[1], y1)), mul(p.c[1], s))])
    return sub(z1, z2)


ROOTS = [[cmath.exp(1j * math.pi * (2 * k + 1) * i / N) for i in range(N)] for k in range(N // 2)]


def spectrum(f):
    return [abs(sum(x * w for x, w in zip(f, row) if x)) ** 2 for row in ROOTS]


STOCK, WIDE = 64, 1300
print("1. Bounds on the length of one polynomial of the key")
print(f"  uniform on [-4, 4]: 4 sqrt(256) = {STOCK}")
k = WIDE / (64 * 16)
print(f"  deviation 64: {WIDE}, passed by one of five polynomials with chance at most 2^{math.log2(5) + N * math.log2(k * math.exp((1 - k * k) / 2)):.1f}")

print("2. Random requests, 200 runs: share of tuples that meet condition (b)")
rng = random.Random(1)
runs, top = 200, 6
met = {STOCK: [0] * top, WIDE: [0] * top}
tries = 0
for _ in range(runs):
    pairs, t = draw(rng, top)
    tries += t
    inv = [1.0] * (N // 2)
    for n, p in enumerate(pairs):
        inv = [u / v for u, v in zip(inv, spectrum(p.delta))]
        size = math.sqrt(sum(inv) / (N // 2))
        for beta in met:
            met[beta][n] += beta * size < 0.5
print(f"  a pair meets condition (a) in {runs * top} of {tries} draws")
for beta in met:
    print(f"  bound {beta}, 1 to {top} tokens:", " ".join(f"{m / runs:.3f}" for m in met[beta]))

print("3. Exact recovery of all five polynomials of s1, where both conditions hold")
for name, beta, n, narrow in (("uniform on [-4, 4]", STOCK, 3, 64), ("uniform on [-4, 4]", STOCK, 3, 20000), ("deviation 64", WIDE, 4, 64), ("deviation 64", WIDE, 4, 20000)):
    rng = random.Random(n * 100000 + narrow)
    keys = 0
    for _ in range(2):
        while True:
            pairs, _ = draw(rng, n)
            if condition_b(pairs, beta):
                break
        key = [[rng.randrange(9) - 4 for _ in range(N)] if beta == STOCK else gauss(rng, 64) for _ in range(5)]
        keys += all(recover(pairs, [answers(rng, p, s, narrow) for p in pairs]) == s for s in key)
    print(f"  key {name}, {n} tokens, second nonce of deviation {narrow}: {keys} of 2 keys")

print("4. Controls")
rng = random.Random(5)
hit = 0
for _ in range(5):
    pairs, _ = draw(rng, 4)
    s = gauss(rng, 8)
    hit += recover(pairs, [answers(rng, p, s, 64, same=i > 0) for i, p in enumerate(pairs)]) == s
print(f"  four pairs, one of them on two different tokens: {hit} of 5 polynomials of deviation 8 recovered")
hit = 0
for _ in range(5):
    pairs, _ = draw(rng, 2)
    s = gauss(rng, 64)
    hit += recover(pairs, [answers(rng, p, s, 64) for p in pairs]) == s
print(f"  two pairs, where condition (b) is missed: {hit} of 5 polynomials of deviation 64 recovered")
print("  norms of 50 differences of challenges are even:", all(norm(sub(challenge(rng), challenge(rng))) % 2 == 0 for _ in range(50)))

print("5. Fifteen narrow nonces of deviation 4 under signed monomials, ternary key, ML-DSA-87's sizes")
tau, eta, polys, m, dev, pairs = 60, 1, 7, 15, 4, 8000
var = tau * eta ** 2 + 4 * m * dev ** 2
cut = 7
size = tau * eta + math.ceil(cut * math.sqrt(4 * m) * dev)
miss = 2 * N * polys * math.exp(-tau * pairs / (8 * var + 16 * tau * eta ** 2 + 2 * tau * (size + tau * eta)))
large = 2 * N * polys * pairs * math.exp(-cut ** 2 / 2)
print(f"  mean square {var}, size {size}, {pairs} pairs: the rounded mean errs with chance at most {miss + large:.2f}")
