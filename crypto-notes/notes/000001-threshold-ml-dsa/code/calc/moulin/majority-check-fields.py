"""Majority Moulin: the extension fields of the check, its error under adaptive corruption, and the bytes of a larger degree.

Run: python3 majority-check-fields.py
"""
from math import comb, log2

Q = 8380417
P = 240 * Q * 2**13 + 1


def mul(x, y, n, a, p):
    r = [0] * (2 * n - 1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            r[i + j] = (r[i + j] + u * v) % p
    for k in range(2 * n - 2, n - 1, -1):
        r[k - n] = (r[k - n] + a * r[k]) % p
    return r[:n]


def power(x, e, n, a, p):
    r = [1] + [0] * (n - 1)
    while e:
        if e & 1:
            r = mul(r, x, n, a, p)
        x = mul(x, x, n, a, p)
        e >>= 1
    return r


def irreducible(n, a, p):
    """Rabin's test for Z^n - a with n a power of two: Z^(p^n) = Z, and Z^(p^(n/2)) - Z is a unit."""
    z = [0, 1] + [0] * (n - 2)
    x = z
    for _ in range(n // 2):
        x = power(x, p, n, a, p)
    gap = [(u - v) % p for u, v in zip(x, z)]
    for _ in range(n // 2):
        x = power(x, p, n, a, p)
    return x == z and gap[1] != 0 and gap[0] == 0 and not any(gap[2:])  # a nonzero multiple of Z is a unit


for n, a, p, name in ((4, 7, P, "P"), (8, 7, P, "P"), (16, 7, P, "P"), (8, 5, Q, "q"), (16, 5, Q, "q"), (32, 5, Q, "q")):
    print(f"Z^{n} - {a} irreducible modulo {name}: {irreducible(n, a, p)}")
print("controls, Z^8 - 4 modulo P and Z^16 - 4 modulo q:", irreducible(8, 4, P), irreducible(16, 4, Q))


def sets(m, f):
    return log2(sum(comb(m, j) for j in range(f + 1)))


RUN, RESHARE = 153.5 - 4 * log2(P), 164 - 4 * log2(P)  # minus the log of the count of roots
print("log2 of the error: T of N | a run, degree 4 and 8, static | adaptive | a resharing, adaptive")
for t, n in ((3, 5), (7, 10), (17, 25), (67, 100), (86, 128), (127, 128)):
    f = (t - 1) // 2
    s, run, one = sets(n, f), -(RUN + 8 * log2(P)), -(RESHARE + 16 * log2(P))
    print(f"{t} of {n} | -153.5, {run:.0f} | {s - 153.5:.0f}, {s + run:.0f} | "
          f"degree 4: {2 * s - 164:.0f}; degree 16: {2 * s + one:.0f} (static {one:.0f})")


def up(a, b):
    return -(-a // b)


def folds(m):
    m1 = min((2**j + up(m, 2**j), 2**j) for j in range(17))[1]
    return m1, up(m, m1)


print("more bytes for a batch of 32 at degree 8, busiest party: plain; packed (share of the batch)")
for t, n, plain, packed in ((7, 10, 19.76e6, 12.44e6), (17, 25, 23.51e6, 6.26e6), (67, 100, 25.73e6, 2.73e6), (86, 128, 25.94e6, 2.34e6)):
    f = (t - 1) // 2
    v = 8 * sum(folds(72329 * 32))  # four more values for each of 2 M1 + 2 M2 masks
    a = 5.5 * v * (1 + (f - 1) / (f + 1))  # each is revealed, and dealt to f - 1 parties for f + 1 outputs
    k = up(256, up(256, (n - 2 * f + 1) // 2))  # values on one polynomial
    m, c = max(t, 2 * (f + k) - 1), up(256, k)
    v = 8 * sum(folds(max(82 * 11 * c * 32 + 3457 * up(32, k) + c + 1, 2816 * 32)))
    b = 5.5 * v * (1 + (t - f - 2) / (m - f))  # each is revealed, and a signer deals to t - f - 2 parties for m - f outputs
    print(f"{t} of {n}: {a / 1e3:.0f} kB ({100 * a / plain:.1f}%); {b / 1e3:.0f} kB ({100 * b / packed:.1f}%)")
print(f"3 of 5, plain alone: {5.5 * 8 * sum(folds(72329 * 32)) / 1e3:.0f} kB")
