"""Key sizes (section 5) and the slot counts of Theorem 5."""

from itertools import combinations
from collections import Counter
from math import factorial, log2, sqrt
import random

SEED, OUT = 32, 8  # bytes in a seed and in an output


def explicit(n):
    """Slots per party; seeds and coefficients left explicit by Proposition 4."""
    f = factorial(n)
    held = f - factorial(n - 1)
    dimensions = n * f - sum(f // k for k in range(1, n + 1))
    return held, n * held - (f - 1), n * held - dimensions


def total(N, row, out=OUT, copies=1):
    """Least value of rows * row + copies * out * N / rows, in kB."""
    return 2 * sqrt(copies * out * N * row) / 1000


def switching(N, row, held):
    """log2 of the switching terms of Proposition 4: one for a row's seed and two for party 1's short key.

    A 128-bit block gives two outputs, half a seed, a coefficient or tau.
    """
    rows = sqrt(OUT * N / row)
    return log2((N / rows / 2) ** 2 + 2 * ((3 * held + 1) * rows) ** 2) - 129


for n in (3, 4, 5, 6):
    print("n = %d: %d slots per party; %d seeds, %d coefficients explicit" % (n, *explicit(n)))

N = 2**24
for n in (3, 4):
    held, seeds, coeffs = explicit(n)
    row = SEED * seeds + 2 * OUT * (coeffs + 1)
    print(
        f"n = {n}, Theorem 1: {row} bytes per row;",
        ", ".join(f"{total(2**e, row):.0f} kB at 2^{e}" for e in (16, 24, 27)),
    )
    print(f"  with w sent to each party: {total(N, row, copies=n):.0f} kB at 2^24")
    width = sqrt(N * row / OUT)
    print(
        f"  {width:.0f} outputs per row; switching term 2^{2 * log2(width / 2) - 129:.1f};",
        f"bias without rejection 2^{log2(width) - 61:.1f}",
    )
    print(
        f"  party 1 draws {3 * held + 1} blocks in each of {sqrt(OUT * N / row):.0f} rows; three switching terms",
        ", ".join(f"2^{switching(2**e, row, held):.1f} at 2^{e}" for e in (24, 27)) + ";",
        f"2^{switching(N, row, held) + 30:.1f} for 2^30 writes at 2^24",
    )
    row = SEED * seeds + (n - 1) * OUT * ((n - 1) * held + 1)
    print(f"n = {n}, Theorem 2: {row} bytes per row; {total(N, row):.0f} kB at 2^24")
row = SEED * 49 + 128 * OUT * (26 + 1)
print(f"n = 4, Theorem 1 over Z_(2^64), degree 128: {total(N, row):.0f} kB at 2^24")

# Listing all p^2 vectors, for three parties. Each holds p^2 - p seeds, and
# compression as in Proposition 4 saves p^2 - 1 in all. Only seeds and w count.
primes = [p for p in range(2, 54) if all(p % d for d in range(2, p))]
listed = sum(total(N, SEED * (3 * (p * p - p) - (p * p - 1)), log2(p) / 8) for p in primes)
print(f"all vectors, {len(primes)} primes, {sum(map(log2, primes)):.1f} bits: {listed:.0f} kB")
print(
    f"parity, 64-bit XOR outputs: {total(N, 3 * SEED):.0f} kB compressed,", f"{total(N, 6 * SEED):.0f} kB uncompressed"
)
print(f"one explicit share: {OUT * N / 1000:.0f} kB")

P = 2**61 - 1


def span(vectors):
    """Reduced echelon basis, which names a subspace."""
    basis = {}
    for v in vectors:
        for j, b in basis.items():
            v = [(x - v[j] * y) % P for x, y in zip(v, b)]
        j = next((j for j, x in enumerate(v) if x), None)
        if j is not None:
            inverse = pow(v[j], -1, P)
            v = [x * inverse % P for x in v]
            basis = {i: [(x - b[j] * y) % P for x, y in zip(b, v)] for i, b in basis.items()}
            basis[j] = v
    return tuple(tuple(basis[j]) for j in sorted(basis))


def threshold(t, points):
    """Theorem 5 for polynomials of degree t, with the secret at 0."""
    lines = []
    for T in combinations(points, t):
        f = [1]
        for a in T:
            f = [(x - a * y) % P for x, y in zip([0] + f, f + [0])]
        lines.append(span([f])[0])  # scaled to constant term 1

    def project(V, f):
        return span([[(x - v[0] * y) % P for x, y in zip(v, f)] for v in V])

    D0, D1 = [()], [(f,) for f in lines]
    for k in range(1, t + 1):
        d = {f: Counter(project(V, f) for V in D1 if len(V) == k) for f in lines}
        for Y in {Y for f in lines for Y in d[f] if len(Y) == k}:
            most = max(d[f][Y] for f in lines)
            D0 += [Y] * most
            for Z, missing in {span(Y + (f,)): most - d[f][Y] for f in lines}.items():
                D1 += [Z] * missing
    assert all(Counter(project(V, f) for V in D1) == Counter(D0) for f in lines)
    return len(D1)


random.seed(1)
for t, n in ((1, 2), (2, 3), (3, 4), (4, 5), (2, 4), (2, 5)):
    print(
        f"Theorem 5, t = {t}, n = {n}:",
        threshold(t, [random.randrange(1, P) for _ in range(n)]),
        "slots at random points,",
        threshold(t, range(1, n + 1)),
        f"at 1..{n}",
    )
