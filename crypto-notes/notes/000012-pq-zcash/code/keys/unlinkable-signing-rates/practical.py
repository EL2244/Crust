# The pool of keys, and Theorems 6(b), 9, 10 and 15, at practical sizes
from fractions import Fraction as Fr
from math import ceil, comb, log, log2


def B(a, j):
    return sum(comb(a, i) for i in range(min(a, j) + 1))


def T1(Q, z, d):
    return z * (ceil(2 / d) + 2 * Q * (1 + log(1 / d))) + 2


def T2(Q, z, v, r, d):
    BQ = B(Q, r - 1)
    K = ceil(2 * BQ / d)
    return z + int(Q * z / d * (1 + log(1 / d))) + 3 + B(v, r - 1) * (K * z + int(2 * Q * z * (1 + log(BQ / d))) + 3)


def secrets(lam0):
    w = 2
    while comb(w, w // 2) < 2**lam0:
        w += 2
    return w


lam, Q, v, z, d = 128, 2**20, 2**10, 2**18, Fr(1, 32)
lam0 = 142
w = secrets(lam0)

# Shapes of the subset tree with k log(b/r0) >= lam0 and b^(L-L0) >= 2^64; k is the least that fits.
shapes = []
for lb in range(2, 11):
    b, depth = 2**lb, ceil(64 / lb)
    for L0 in range(1, 300):
        L = depth + L0
        for k in range(1, 400):
            r0 = -(-(L + k) // L0)
            if r0 >= b:
                break
            if b**k >= 2**lam0 * r0**k:
                shapes.append((L * (2 * k * b * b + 1) + 2, L * (k + 1) + w // 2 + 2, b, k, L, L0, r0))
                break
show = lambda s: "log z %.1f, v %d, b %d, k %d, L %d, L0 %d, r0 %d" % (log2(s[0]), *s[1:])
print("pool, least z of any shape:", show(min(shapes)))
print("pool, least z with v <= 2^10:", show(min(s for s in shapes if s[1] <= v)))
b, k, L, L0 = 64, 42, 22, 11
r0, lam1 = -(-(L + k) // L0), max(k, L) * 6
print(
    "pool, the page's shape: r0 %d, lam1 %d, k log(b/r0) %.1f, log approvals %d, v %d, log 2kb^2L %.1f"
    % (r0, lam1, k * log2(b / r0), 6 * (L - L0), L * (k + 1) + w // 2 + 2, log2(2 * k * b * b * L))
)
print("bits of f(sd,j):", w * lam0 + lam1 + 2 * lam0, "; keys at w+2 and 2w+3 queries:", Q // (w + 2), Q // (2 * w + 3))
print("lam0 256: w", secrets(256), "keys", Q // (secrets(256) + 2))
for r in (4, 5):
    t = T2(Q, 2**23, v, r, d)
    print("z = 2^23, r %d: log T2 %.1f, T2 <= d 2^lam %s" % (r, log2(t), t <= d * 2**lam))

p = 1 - 6 * d
print("Theorem 6(b): log of (nu+2) v at nu = v Q/(p^2 r): %.1f" % log2((v * Q / (p * p * 4) + 2) * v))

c, T = 7400448, T1(8 * Q, 8 * z, d)
kappa = ceil(log2(3 * c) + 9 * log2(T) - log2(d))
print("Theorem 9: log c %.1f, log T1 %.1f, kappa %d, log T' %.1f" % (log2(c), log2(T), kappa, 2 * kappa + log2(T)))
print("  log(32 T^4 + 8 T^3) at T = 2^30, 2^31: %.1f %.1f" % tuple(log2(32 * t**4 + 8 * t**3) for t in (2**30, 2**31)))

# Theorem 10: T* counts the forger's T'_1 without t_0
T = z + 4 * Q * z / d * (1 + log(1 / d)) + 2
k0 = ceil(log2(4 * T * T / d))
print("Theorem 10: log T* %.2f, kappa0 %d, 4(kappa0 - 1) %d" % (log2(T), k0, 4 * (k0 - 1)))
print("  log T* with 2 xi = d at kappa0 = 128: %.1f" % ((128 + log2(d) - 3) / 2))

t, Q0, q, z = 2, 2**20, 2**17, 2**19
d = Fr(1, 8 * t)
N = ceil(Q0 / d)
Q = Q0 + q * N
print("Theorem 15: log N %.1f, log Qz %.4f, 8 log Qz %.4f" % (log2(N), log2(Q * z), 8 * log2(Q * z)))
for v in range(2, 9):
    cost = N * z + T2(Q, z, v, min(v // t, Q) + 1, d)
    print("  v %d: log queries %.1f, breaks the level %s" % (v, log2(cost), cost < ((1 - d) / t - 5 * d) * 2**lam))
