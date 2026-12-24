#!/usr/bin/env python3
"""Small-scale checks of our variant's proof, and generic key searches on it and on NAEST (Appendix K).

python3 toy_checks.py    (a few minutes; needs numpy)
"""

from itertools import product
import numpy as np

rng = np.random.default_rng(1)


def mul(a, b, n, modulus):
    """Product in GF(2^n), elementwise."""
    out = 0
    for i in range(n):
        out = out ^ a * (b >> i & 1)
        a = a << 1 ^ (a >> (n - 1)) * modulus
    return out


def counting_step(em, rng=rng, pairs=16 // 3, planted=range(0, 16, 4), allowed=range(0, 16, 4)):
    """Check the proof's counting step on every possible view, with a random 4-bit cipher and a 2-bit salt.

    Each (X, J, r1, r2, h1, h2) whose address key has a witness must have P00 <= (P10 + P01) / 3,
    where Pab is the view's probability given wallet coin a and address coin b.
    Dropping either term must break the inequality.
    J' is drawn from "planted", and the relation accepts any J' in "allowed". Returns the line to print.
    """
    v, keys, valid = np.arange(16), range(0, 16, 4), []
    while len(valid) != pairs:  # by default, the most valid pairs (k, X) that the theorem allows
        E = np.array([rng.permutation(16) for _ in v])
        valid = [X for k, X in product(keys, v) if E[k, X & 3] == X]
    f = E.T ^ v[:, None] if em else E
    M = mul(v[:, None], v[None, :], 4, 0x13)
    inverse = (M == 1).argmax(axis=1)
    Js, Xs = np.array(list(product(planted, v))).T  # every planted opening
    Jw, Xw = np.array(list(product(allowed, sorted(set(valid))))).T  # every possible witness
    views = true = 0
    violations = np.zeros(3, int)
    for X, J, r1, r2 in product(v, planted, v, v):
        # Decide the statement from the relation itself, for all (h1, h2).
        ok1, ok2 = ((f[Jw, r] ^ M[:, Xw]) == (f[J, r] ^ M[:, X])[:, None] for r in (r1, r2))
        has_witness = (ok1[:, None] & ok2[None]).any(axis=2)
        # Probabilities of the view, as multiples of P00.
        p10 = 16 * valid.count(X) / len(valid)
        p01 = np.full((16, 16), (Xs == X).mean())
        h1, h2 = (M[f[J, r] ^ f[Js, r], inverse[X ^ Xs]][Xs != X] for r in (r1, r2))
        np.add.at(p01, (h1, h2), 256 / len(Xs))
        assert p01.sum() == 256
        violations += [(has_witness & (p / 3 < 1)).sum() for p in (p10 + p01, p10, p01)]
        views, true = views + 256, true + has_witness.sum()
    return violations, (
        f"{'EM ' if em else 'AES'} form: {views} views, {true / views:.0%} with a witness, "
        f"{violations[0]} violations ({violations[1]} without P01, {violations[2]} without P10)"
    )


# A 20-bit Feistel cipher with 20-bit keys.  Secret keys have two zero bits.
N, MODULUS = 20, 1 << 20 | 9
TABLE = rng.integers(0, 1024, (8, 1 << N), dtype=np.int32)
ROUND_KEY = rng.integers(0, 1 << N, (8, 1 << N), dtype=np.int32)
KEYS = np.arange(0, 1 << N, 4)


def enc(k, x, rounds=range(8)):
    left, right = x >> 10, x & 1023
    for i in rounds:
        left, right = right, left ^ TABLE[i, ROUND_KEY[i, k] ^ right]
    return right << 10 | left


def dec(k, y):
    return enc(k, y, range(7, -1, -1))


def gf(a, b):
    return mul(a, b, N, MODULUS)


def rand(*shape):
    return rng.integers(0, 1 << N, shape)


def search(s, targets):
    """Look for k with enc(k, s) among the targets.  Return (cipher calls, k or None)."""
    for start in range(0, len(KEYS), 4096):
        hits = np.flatnonzero(np.isin(enc(KEYS[start : start + 4096], s), targets))
        if len(hits):
            return start + hits[0] + 1, KEYS[start + hits[0]]
    return len(KEYS), None


SALTS = 256  # an 8-bit salt
SALTED = np.concatenate(
    [X[X % SALTS == s] for s in range(SALTS) for X in [enc(KEYS, s)]]
)  # X of every valid pair


# Each search gets X for T wallets, finds one wallet's k, and returns its cipher calls.
def fixed_input(T):
    """NAEST has X = E(k, 0), so one guess is compared with every X."""
    X = enc(rng.choice(KEYS, T), 0)
    calls, k = search(0, X)
    assert enc(k, 0) in X
    return calls


LOADS = {}  # for each T, the number of wallets on the most common salt in each trial


def salted(T):
    """X = E(k, salt(X)).  One guess is compared with the wallets that share the most common salt."""
    X = rng.choice(SALTED, T)
    s = np.bincount(X % SALTS).argmax()
    calls, k = search(s, X[X % SALTS == s])
    assert (enc(k, X % SALTS) == X).any()
    LOADS.setdefault(T, []).append(np.bincount(X % SALTS).max())
    return calls


# Each search gets one recipient's X, finds the J of one of its M outputs, and returns its cipher calls.
def link_naest(M):
    """The key is (E(J, X), E(J, X + 1)).  One guess is compared with every key, among 1,000 others."""
    X, J = np.append(np.full(M, rand(1)), rand(1000)), rng.choice(KEYS, M + 1000)
    y1, y2 = enc(J, X), enc(J, X ^ 1)
    for guesses in KEYS.reshape(-1, 4096):
        for g in guesses[np.isin(enc(guesses, X[0]), y1)]:
            if ((enc(g, X[0]) == y1) & (enc(g, X[0] ^ 1) == y2))[:M].any():
                return g // 4 + 1


def link_variant(M):
    """y = E(J, r) + h * X.  One guess is compared with the keys that share r1.  All are the recipient's."""
    X, J, r, h = rng.choice(SALTED), rng.choice(KEYS, M), rand(2, M), rand(2, M)
    y = enc(J, r) ^ gf(h, X)
    values, counts = np.unique(r[0], return_counts=True)
    r1, pads = values[counts.argmax()], y ^ gf(h, X)
    for g in KEYS[np.isin(enc(KEYS, r1), pads[0, r[0] == r1])]:
        if (enc(g, r) == pads).all(axis=0).any():
            return g // 4 + 1


def middle_input(free):
    """The deeper two-call NAEST has X = E(k, 0), y1 = E(X, x1), y2 = E(y1, x2). x1 is free or is fixed."""
    x1, x2 = rand(2)
    y1 = enc(enc(rng.choice(KEYS), 0), x1)  # an account's viewing key
    own_X = enc(rng.choice(KEYS), 0)
    return enc(enc(own_X, dec(own_X, y1) if free else x1), x2) == enc(y1, x2)


def table(heading, searches, sizes):
    print(f"  {heading:14}" + "".join(f"{n:7}" for n in sizes))
    for f in searches:
        print(
            f"  {f.__name__:14}"
            + "".join(f"{np.log2(np.mean([f(n) for _ in range(200)])):7.1f}" for n in sizes)
        )


print("1. Counting step, exhaustively")
for em in (False, True):
    violations, line = counting_step(em)
    assert violations[0] == 0 and violations[1:].all()
    print("  " + line)
print("  Outside the theorem's hypotheses:")
for label, change in (
    ("six valid pairs", {"pairs": 6}),
    ("J has one zero bit", {"planted": range(0, 16, 2), "allowed": range(0, 16, 2)}),
    ("the verifier ignores J's zero bits", {"allowed": range(16)}),
):
    violations, line = counting_step(False, np.random.default_rng(2), **change)
    assert violations[0] > 0
    print(f"    {label}: {violations[0]} violations")
print(
    f"2. log2 of mean cipher calls to find a key; 20-bit blocks, 2^18 keys, 8-bit salt ({len(SALTED)} valid pairs)"
)
table("wallets", (fixed_input, salted), (1, 16, 256, 4096))
# Each of d targets has its own key and, by accident, a quarter of another one on average.
for label, loads in (("d = T", lambda T: [T]), ("d = fullest", LOADS.get)):
    expected = [np.mean([len(KEYS) / (1 + 5 * d / 4) for d in loads(T)]) for T in (1, 16, 256, 4096)]
    print(f"  {label:14}" + "".join(f"{np.log2(x):7.1f}" for x in expected) + "   predicted, 2^18 / (1 + 5d/4)")
print("3. log2 of mean cipher calls to link one output to a stealth address")
table("outputs", (link_naest, link_variant), (1, 16, 256))
free, fixed = (sum(middle_input(b) for _ in range(200)) for b in (True, False))
print(f"4. An account's viewer finds a witness with one decryption: {free} of 200 ({fixed} if x1 is fixed)")
