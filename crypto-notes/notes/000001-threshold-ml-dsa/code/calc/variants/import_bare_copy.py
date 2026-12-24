"""Blind faults on the stored secret key of an owner (proofs/yedoma-imports.md, section 1), at the sizes of ML-DSA-65.

Run:  python3 import_bare_copy.py   (about two minutes)

The same bit is turned in the packed s2 and t0, and the tests of step 1 of the import on ranges, t0 and tr run on the result. Whether they pass shows.
Play 1. The store ends with no digest, and a process that loads it forms the digest on what it reads. The verdicts fix coefficients of s2, and linear algebra gives s1.
Play 2. The twin: the store ends with the digest that was formed with the key.
"""
import hashlib
import numpy as np
from _fips204 import *

rng = np.random.default_rng(11)
A = expand_a(rng.bytes(32))
s1, s2 = rng.integers(-4, 5, (L, 256)), rng.integers(-4, 5, (K, 256))
As1 = intt(mat(A, ntt(s1)))
t = (As1 + s2) % Q
t1, t0 = power2round(t)
e2, e0 = 4 - s2, (1 << 12) - t0            # the fields as the standard packs them
digest = lambda x, y: hashlib.shake_256(b"kept" + x.tobytes() + y.tobytes()).digest(64)


def step_one(x, y, kept):
    """The digest, the range of s2, and the fit of t0 and of t1, which tr fixes."""
    if digest(x, y) != kept or (x > 8).any():
        return False
    u1, u0 = power2round((As1 + 4 - x) % Q)
    return bool((u0 == (1 << 12) - y).all() and (u1 == t1).all())


def solve(rows, rhs, n):
    w = np.concatenate([rows, rhs[:, None]], axis=1)
    for c in range(n):
        p = c + int(np.nonzero(w[c:, c])[0][0])
        w[[c, p]] = w[[p, c]]
        w[c] = w[c] * pow(int(w[c, c]), -1, Q) % Q
        f = w[:, c].copy()
        f[c] = 0
        w[:, c:] = (w[:, c:] - f[:, None] * w[c, c:][None, :]) % Q
    return np.where(w[:n, -1] > Q // 2, w[:n, -1] - Q, w[:n, -1])


first, known, loads, twin = digest(e2, e0), [], 0, 0
assert step_one(e2, e0, first)
for i in range(K):
    for p in range(256):
        seen = []
        for b in range(4):
            x, y = e2.copy(), e0.copy()
            x[i, p] ^= 1 << b
            y[i, p] ^= 1 << b
            seen.append(step_one(x, y, digest(x, y)))
            twin += step_one(x, y, first)
            loads += 1
        fit = [v for v in range(9) if all(((v >> b & 1) == (e0[i, p] >> b & 1) and v ^ (1 << b) <= 8) == seen[b] for b in range(4))]
        if len(fit) == 1:
            known.append((i, p, 4 - fit[0]))

columns = []
for j in range(L * 256):
    u = np.zeros(L * 256, dtype=np.int64)
    u[j] = 1
    columns.append(intt(mat(A, ntt(u.reshape(L, 256)))).reshape(-1) % Q)
rows = np.array(columns, dtype=np.int64).T[[256 * i + p for i, p, v in known]]
found = solve(rows, np.array([(t[i, p] - v) % Q for i, p, v in known], dtype=np.int64), L * 256).reshape(L, 256)

exact = sum(len([w for w in range(9) if all((((w >> b & 1) == (z >> b & 1)) and w ^ (1 << b) <= 8) == (((v >> b & 1) == (z >> b & 1)) and v ^ (1 << b) <= 8) for b in range(4))]) == 1 for v in range(9) for z in range(16))
print(f"no digest on the store: {loads} loads fix {len(known)} of {K * 256} coefficients of s2, {sum(v != s2[i, p] for i, p, v in known)} wrongly; s1 found: {bool((found == s1).all())}")
print(f"four verdicts fix a coefficient in {exact} of {9 * 16} cases; s1 has {L * 256} unknowns")
print(f"the digest formed with the key: {twin} of {loads} loads pass")
