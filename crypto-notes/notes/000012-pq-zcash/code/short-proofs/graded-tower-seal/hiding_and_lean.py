"""Evaluates the hiding bounds of Appendix C and Lean's bounds of Appendix D."""

from math import e, log2, sqrt

p, p1, delta = 2.0**-256, 2.0**-448, 2.0**-384


def bits(bound):
    """log2 of the work at which an increasing bound reaches 1."""
    lo, hi = 0.0, 250.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < 1 else (lo, mid)
    return lo


def show(name, *values):
    print(f"{name:66}", *(f"{v:9.3f}" for v in values))


def collision(queries):
    """Leading term of Theorem 5.29 of Chung, Fehr, Huang and Liao (ePrint 2020/1305)."""
    return 40 * e**2 * queries**3 * p


print("Appendix C (log2 of a bound, or of the work at which it reaches 1)")
# Lemma C.0: a share above 1 - 2^-s of the answers fails the span test, or one of 80 searches runs out of nonces.
for name, kappa in ("short tower", 7), ("graded", 11):
    show(
        f"C.0, a wallet's attempt stops, {name}",
        min(
            log2(2.0 ** (-63.9 - 6 * s) + e ** -(2.0 ** (32 - kappa - s)) + 80 * e**-255) for s in range(1, 32 - kappa)
        ),
    )
for name, n in ("wallet proof", 55296), ("top", 2**24):
    show(f"C.3, one attempt, {name} of {n} columns", log2(sqrt(2 * n * delta)))


def wallet(T, C, N=2.0**40, u=2.0**40, n=55296):
    """Theorem C.4 without its collision term; all queries are early and sequential."""
    return 2 * T * sqrt(u * p) + (C + N) * u * p + sqrt(2 * N * n * delta) + 2 * sqrt(2 * N * (T + C + 2 * N) * delta)


show("C.4, queries; calls", bits(lambda T: wallet(T, 0)), bits(lambda C: wallet(0, C)))
show(
    "C.4 if both words repeat, queries; calls",
    bits(lambda T: wallet(T, 0) + collision(T)),
    bits(lambda C: wallet(0, C) + C * C * p / 2),
)

m = 2.0**31


def seal(T, C):
    """Theorem C.7; all queries and calls are early."""
    return 2 * (9 * sqrt(2 * m * (T + C) * p1) + 2 * T * sqrt(m * p1) + C * m * p1)


def seeded(T, C, u=2.0**10):
    """Theorem 7(d) of masked-wallet-aggregation, without its collision term."""
    return 2 * seal(T, C) + 2 * (2 * T * sqrt(u * p) + C * u * p)


def cloned(T, C):
    return seeded(T, C) + 2 * collision(T + C)


T = 2.0**128
show("C.7 at 2^128 queries, two witnesses; simulator", log2(seal(T, 0)), log2(seal(T, 0) + 4 * sqrt(2 * m * T * p)))
for name, f in ("seeded", seeded), ("cloned", cloned):
    show(f"{name} seal, at 2^64 queries; reaches 1", log2(f(2.0**64, 0)), bits(lambda T: f(T, 0)))
show("cloned seal, at 2^64 queries and 2^80 calls", log2(cloned(2.0**64, 2.0**80)))

print("\nAppendix D (bits)")
# A classical step is (error per call, weight of Q^2 / 2^256): cG, cH, cW and cC in Lean.
top, history, hash_collision = (2.0**-132, 1 / 2), (2.0**-160, 1 / 2), (0, 1 / 2)
batch = (2.0**-136 + 2.0**-215, 5 / 6)
tower_wallet, seal_wallet = (2.0**-136, 1 / 2), (2.0**-136, 3 / 4)


def classical(*steps):
    return bits(lambda Q: sum(Q * eps + w * Q * Q * p for eps, w in steps))


show(
    "classical: top; batch; wallet proofs (tower; seal); history",
    *(classical(s) for s in (top, batch, tower_wallet, seal_wallet, history)),
)
rest = history, hash_collision, hash_collision
show(
    "sum with two collision terms: tower; seal",
    classical(top, batch, tower_wallet, *rest),
    classical(top, seal_wallet, *rest),
)
show(
    "lattice signatures in the batch: top; batch; V",
    classical(top),
    classical((2.0**-132 + 2.0**-215, 5 / 6)),
    classical((2.0**-132, 3 / 4)),
)


def quantum(q, c, eps, k):
    """The square of amp in Lean, the leading term of its bounds for an ideal cipher."""
    n = k * (q + c) * p
    return (2 * q * sqrt(eps + 2 * n) + (1 + 3 * (q + c) * sqrt(n)) * sqrt(c * (eps + n)) + 3 * c * sqrt(n)) ** 2


# FinHE and FinKE scale the round error by 1 + 2^-d. At 2^80 calls they allow d = 2 and d = 9.
levels = (2.0**-132, 1), (2.0**-136 * (1 + 2**-2), 3), (2.0**-136 * (1 + 2**-9), 1), (2.0**-160, 1)
show(
    "quantum, beside 2^80 calls: top; batch; wallet proofs; history",
    *(bits(lambda q: quantum(q, 2.0**80, *l)) for l in levels),
)
show("log2 of the same bounds with no queries", *(log2(quantum(0, 2.0**80, *l)) for l in levels))
show("calls at which they reach 1 with no queries", *(bits(lambda c: quantum(0, c, *l)) for l in levels))
