"""K uses of a nonce made of K short parts show the key, one use before the count over a field.

Run: python3 randomness-binding-factors.py
Models: responses z_j = y_1 + sum_k b_jk y_k + c_j s over Z[X]/(X^256 + 1), for one polynomial s of the key, Gaussian
parts y_k, and public binding factors b_jk (of weight 49 as a challenge, or signed monomials). The parts are scaled so
that a response has deviation 124,000, far below q / 2. The counts do not depend on this width.
The attacker sees K responses on one set of parts. Cramer's rule gives alpha s = zeta modulo D = det(B), and so s modulo
the odd part of D. It rounds modulo this part, and if D has at most 16 factors above 2 it also rounds each of the values
that fit modulo D itself and takes the shortest. Several sets are joined by the Chinese remainder theorem. The counts are
those of this rounding, so they bound the sets that an attacker needs from above. Rejection is left out. A set with
det(B) = 0 is skipped, and one play takes two equal factors on purpose.
Control: with K - 1 responses on random factors the minors of B generate the unit ideal away from 2. A search for
factors changes this (randomness-binding-birthday.py).
"""
import math

import numpy as np

N, SIGMA, Q = 256, 124000, 8380417


# Polynomials are lists of Python integers. A product is one long multiplication.
def mul(a, b):
    n = len(a)
    width = (max(map(abs, a)).bit_length() + max(map(abs, b)).bit_length() + n.bit_length() + 9) // 8
    shift = 1 << (8 * width - 1)
    join = lambda p: int.from_bytes(b"".join((x + shift).to_bytes(width, "little") for x in p), "little")
    ones = lambda k: int.from_bytes(shift.to_bytes(width, "little") * k, "little")
    f = ((join(a) - ones(n)) * (join(b) - ones(n)) + ones(2 * n)).to_bytes(2 * n * width, "little")
    c = [int.from_bytes(f[i * width:(i + 1) * width], "little") - shift for i in range(2 * n)]
    return [c[i] - c[i + n] for i in range(n)]


add = lambda a, b: [x + y for x, y in zip(a, b)]
sub = lambda a, b: [x - y for x, y in zip(a, b)]
flip = lambda a: [-x if i % 2 else x for i, x in enumerate(a)]  # a(-X)
down = lambda a: mul(a, flip(a))[0::2]  # the norm to the subring in X^2
up = lambda a: [y for x in a for y in (x, 0)]
ONE, ZERO = [1] + [0] * (N - 1), [0] * N


def bezout(f, g):
    """(e, u) with u f = e modulo g, for an integer e."""
    if len(f) == 1:
        e = math.gcd(f[0], g[0])
        return e, [pow(f[0] // e, -1, abs(g[0] // e)) if abs(g[0]) > e else 0]
    e, u = bezout(down(f), down(g))
    return e, mul(up(u), flip(f))


def adjugate(d):
    """(norm, d') with d d' = norm, an integer."""
    if len(d) == 1:
        return d[0], [1]
    norm, x = adjugate(down(d))
    return norm, mul(up(x), flip(d))


def reduce(a, d):
    """a - d round(a / d)."""
    norm, x = adjugate(d)
    return sub(a, mul(d, [(2 * v + norm) // (2 * norm) for v in mul(a, x)]))


def twos(d):
    """The number of factors 1 - X in d."""
    v = 0
    while sum(d) % 2 == 0:
        d, v = [y // 2 for y in mul(d, [1] * N)], v + 1
    return v


def odd_part(d):
    """d without its factors above 2. 1 - X^m is (1 - X)^m up to a unit for m a power of 2."""
    v = twos(d)
    d, v, m = [y >> (v // N) for y in d], v % N, 1
    while v:
        if v & 1:
            d = [y // 2 for y in mul(d, [1 if i % m == 0 else 0 for i in range(N)])]
        v, m = v >> 1, 2 * m
    return d


# Determinants by evaluation modulo primes p = 1 mod 512.
PRIMES = [p for p in range(2**30 + 1, 2**30 + 2**19, 512) if all(p % r for r in range(3, 2**15 + 9, 2))][:5]
TABLES = []
for p in PRIMES:
    root = next(r for r in (pow(g, (p - 1) // 512, p) for g in range(2, 99)) if pow(r, 256, p) == p - 1)
    powers = np.array([pow(root, e, p) for e in range(512)], dtype=np.int64)
    e = np.outer(np.arange(N), 2 * np.arange(N) + 1) % 512
    TABLES.append((powers[e], powers[-e.T % 512] * pow(N, -1, p) % p))


def transform(a, table, p):
    return ((a & 32767) @ table % p + ((a >> 15) @ table % p << 15)) % p


def det(M):
    n, total, modulus = len(M), [0] * N, 1
    for p, (forward, backward) in zip(PRIMES, TABLES):
        A = transform(np.array(M, dtype=np.int64) % p, forward, p).transpose(2, 0, 1).copy()
        d = np.ones(N, dtype=np.int64)
        for k in range(n):
            for s in np.flatnonzero(A[:, k, k] == 0):
                below = np.flatnonzero(A[s, k:, k])
                if len(below):
                    A[s, [k, k + below[0]]], d[s] = A[s, [k + below[0], k]], -d[s] % p
            d = d * A[:, k, k] % p
            inv = np.array([pow(int(x), -1, p) if x else 0 for x in A[:, k, k]])
            f = A[:, k + 1:, k] * inv[:, None] % p
            A[:, k + 1:] = (A[:, k + 1:] - f[:, :, None] * A[:, None, k]) % p
        step = pow(modulus, -1, p)
        total = [x + modulus * ((int(r) - x) * step % p) for x, r in zip(total, transform(d, backward, p))]
        modulus *= p
    return [x - modulus if x > modulus // 2 else x for x in total]


def sparse(rng, weight):
    c = [0] * N
    for i in rng.choice(N, weight, replace=False):
        c[i] = int(rng.choice([-1, 1]))
    return c


def responses(rng, s, parts, uses, weight, equal=False):
    width = SIGMA / math.sqrt(1 + (parts - 1) * weight)
    y = [[int(v) for v in np.rint(rng.normal(0, width, N))] for _ in range(parts)]
    B = [[ONE] + [sparse(rng, weight) for _ in range(parts - 1)] for _ in range(uses)]
    if equal:
        B = [B[0]] * uses
    c = [sparse(rng, 49) for _ in range(uses)]
    z = [mul(c[j], s) for j in range(uses)]
    for j in range(uses):
        for k in range(parts):
            z[j] = add(z[j], mul(B[j][k], y[k]))
    assert max(abs(v) for row in z for v in row) < Q // 8
    return B, c, z


def congruence(B, c, z):
    """(sigma, D) with s = sigma modulo the odd part of D, from public values alone."""
    D = det(B)
    if D == ZERO:
        return None
    odd = odd_part(D)
    for col in range(len(B)):
        swap = lambda v: [row[:col] + [x] + row[col + 1:] for row, x in zip(B, v)]
        e, u = bezout(det(swap(c)), odd)
        if e == 1:
            return reduce(mul(reduce(u, odd), det(swap(z))), odd), D
    return None


def join(a, fa, b, fb):
    da, db = odd_part(fa), odd_part(fb)
    e, u = bezout(da, db)
    if e != 1:
        return a, fa
    f = mul(fa, fb)
    return reduce(add(a, mul(mul(da, reduce(u, db)), sub(b, a))), odd_part(f)), f


TWIST = np.exp(1j * np.pi * np.arange(N) / N)
at_roots = lambda a: np.fft.ifft(np.asarray(a, dtype=float) * TWIST) * N


def shortest(sigma, D):
    """The shortest of the values sigma + odd h for the 2^v classes of h, each rounded modulo D."""
    (norm, x), odd = adjugate(D), odd_part(D)
    fraction = lambda a: np.array([t % norm / norm for t in mul(a, x)])
    cell = fraction(sigma)[None]
    for i in range(twos(D)):
        cell = np.vstack([cell, cell + fraction(mul(odd, ZERO[:i] + ONE[:N - i]))])
    values = (np.fft.fft(at_roots(cell - np.rint(cell)) * at_roots(D)) / N / TWIST).real
    return np.rint(values[(values**2).sum(1).argmin()]).astype(np.int64).tolist()


def sets_needed(seed, parts, weight, most=8):
    rng = np.random.default_rng(seed)
    s, known = [int(v) for v in rng.integers(-4, 5, N)], None
    for count in range(1, most + 1):
        if new := congruence(*responses(rng, s, parts, parts, weight)):
            known = new if known is None else join(*known, *new)
            if known[0] == s or twos(known[1]) <= 16 and shortest(*known) == s:
                return count
    return None


for parts, weight in [(2, 49), (3, 49), (4, 49), (2, 1), (4, 1), (8, 1), (12, 1), (16, 1)]:
    counts = [sets_needed(seed, parts, weight) for seed in range(5)]
    print(f"K = {parts}, factors of weight {weight}, K uses a set: sets until s is recovered (at most 8):",
          ", ".join(str(x) if x else "none" for x in counts), flush=True)
for equal in (True, False):
    found = 0
    for seed in range(5):
        rng = np.random.default_rng(seed)
        s = [int(v) for v in rng.integers(-4, 5, N)]
        _, c, z = responses(rng, s, 2, 2, 1, equal)
        norm, x = adjugate(sub(*c))
        found += [(2 * v + norm) // (2 * norm) for v in mul(sub(*z), x)] == s
    print(f"{'' if equal else 'control: '}K = 2, {'equal' if equal else 'other'} monomials, (z1 - z2) / (c1 - c2) is s in {found} of 5 sets")
for parts, weight in [(3, 49), (4, 49), (8, 1)]:
    rng = np.random.default_rng(7)
    s, found = [int(v) for v in rng.integers(-4, 5, N)], []
    for _ in range(5):
        B = responses(rng, s, parts, parts - 1, weight)[0]
        minors = [odd_part(det([row[:i] + row[i + 1:] for row in B])) for i in range(parts)]
        found.append(math.gcd(*(bezout(a, b)[0] for i, a in enumerate(minors) for b in minors[:i])))
    print(f"control: K = {parts}, weight {weight}, K - 1 uses: least integer found in the ideal of minors:", found)
