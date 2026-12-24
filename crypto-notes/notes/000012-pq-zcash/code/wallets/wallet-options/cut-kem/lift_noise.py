# Noise after decompression (the lift), which reads no key, against its predicted variance; exact joint uniformity of (rho, qb mod P) over t < Pq.
import numpy as np
from reference import mul

q, P, V, N = 3329, 512, 16, 256
g = np.random.default_rng(3)
cb = lambda *s: g.binomial(4, 0.5, s) - 2
for y, j in ((0, 0), (1234, 77), (3328, 511)):
    X = (P * y + j + np.arange(P * q)) % (P * q)
    print("joint uniform at y, j =", y, j, len(np.unique((X % q) * P + (q * (X // q)) % P)) == P * q)
nz = []
for it in range(150):
    A = g.integers(0, q, (4, 4, N))
    s, e, r, e1 = cb(4, N), cb(4, N), cb(4, N), cb(4, N)
    e2 = cb(N)
    tu = g.integers(0, P * q, (4, N))
    tv = g.integers(0, q, N)
    t = np.array([sum(mul(A[i][j], s[j]) for j in range(4)) + e[i] for i in range(4)]) % q
    yu = (np.array([sum(mul(A[j][i], r[j]) for j in range(4)) for i in range(4)]) + e1) % q
    yv = (sum(mul(t[j], r[j]) for j in range(4)) + e2) % q
    u = ((P * yu + g.integers(0, P, (4, N)) + tu) // q) % P
    v = ((V * yv + g.integers(0, V, N) + tv) // q) % V
    C = (sum(mul(2 * tu[j] - q + 1, s[j]) for j in range(4)) + 32 * (q - V - 2 * tv) + 512) >> 10
    z = ((q * v + 8) // V + C - sum(mul(q * u[j] // P, s[j]) for j in range(4)) + q // 2) % q - q // 2
    nz.append(z)
nz = np.concatenate(nz)
print(
    "sd %.1f pred %.1f mean %.2f max %d"
    % (
        nz.std(),
        (1024 * (2 + q * q / 12 / P / P + 1 / 6) + 13 / 12 + q * q / 12 / V / V) ** 0.5,
        nz.mean(),
        abs(nz).max(),
    )
)
