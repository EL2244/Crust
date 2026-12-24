"""The distance bound adv1 of Theorem S(b), in double precision.

Lemmas and Theorems 4 and 5 are those of notes/keys/stock-verifier-key-shift.md.
A body is (N, G, nu). Functions return base-2 logarithms, except cnt, cs and F.
"""

from functools import cache
from math import comb, e, exp, floor, inf, lgamma, log, log2, pi, sqrt
import numpy as np

n, q, l, tau, beta = 256, 8380417, 7, 60, 120
lq = log2(q)
N1 = N2 = 2**13
G1, G2 = 2 * (2**18 - beta) - 1, 2 * ((q - 1) // 32 - beta) - 1
LAYERS = [(0.5,), (0.25, 0.5), (0.25, 0.5, 0.75), (0.3, 0.6, 0.8), (0.4, 0.7, 0.9), (0.2, 0.35, 0.5, 0.7, 0.9)]


def add(*xs):
    m = max(xs, default=-inf)
    return m if m == -inf else m + log2(sum(2 ** (x - m) for x in xs))


def C(d, m=n):
    return log2(comb(m, d))


# Lemma 4: sums of the m largest cosines, for each coset of the 512th roots of unity.
words = np.outer([pow(10, i, q) for i in range((q - 1) // (2 * n))], [pow(1753, i, q) for i in range(n)]) % q
sums = np.sort(np.cumsum(-np.sort(-np.cos(2 * pi * words / q)), axis=1).T.copy()) + 1e-9
moment = {p: (n**p + 2 * n * float((sums[-1] ** p).sum())) / q for p in range(2, 13, 2)}


@cache
def cnt(d, m, theta):
    M = float(sums[m - 1][-1])
    out = [float(q) ** d] + [float(q) ** d * mp / theta**p for p, mp in moment.items()]
    if d == 1:
        out.append(2 * n * int((sums[m - 1] > theta).sum()))
    if theta**2 > m * M:
        out.append(float(q) ** (d - 1) * floor((m - M) / (theta**2 / m - M)))
    return min(out)


def mu2(d):
    return q ** (-2 * d / n)


@cache
def cs(d, w):  # Lemma 5
    thetas = (64, 128, 160, 200)
    ks = [float(q) ** d] + [cnt(d, n, t) for t in thetas]
    return sum(k * ((1 + t / n) / 2) ** (w * n / 2) for k, t in zip(ks, thetas)) + ks[-1] * exp(-w * pi**2 * mu2(d) / 2)


def dl(d):
    return -2 * pi**2 * mu2(d) * log2(e)


def kappa(d):
    return max(-x * lq + log2(cs(x, 1)) + 0.75 * dl(x) for x in range(1, d + 1))


@cache
def Mo(z):
    return add(0, *(C(x, z) + x * lq + kappa(x) for x in range(1, z + 1)))


@cache
def xi(body, d, a=0, b=0):  # Lemma 6
    N, G, nu = body
    if d == 0:
        return 0
    h = lambda u: log2(2 * pi * e * (u + 1 / 12)) / 2
    out = [
        n * log2(1 + w / N) + n * nu * log2(1 + tau * w / G) + log2(1 + cs(d, w)) + a * h(w / 4) + b * h(tau * w / 4)
        for w in range(1, 80)
        if d <= 40
    ]
    if a == b == 0:
        for v in ([2 ** (i / 2) for i in range(-16, 5)] if nu else [1]):
            R = 2 * exp(lgamma(n / 2 + 1) / n) / sqrt(pi) * sqrt(1 + nu * v) * q ** (d / n)
            for f in (0.01, 0.03, 0.1, 0.2, 0.3, 0.5, 0.7, 0.9):
                p = R * sqrt(log(2 * n * (1 + nu) / f) / 6)
                out.append(-log2(1 - f) + n * log2(1 + 2 * p / N) + n * nu * log2(1 + 2 * p * sqrt(tau / v) / G))
    return min(out)


@cache
def Mx(N, d):  # Lemma 7
    return min(n * log2(1 / N + sqrt(n) * q ** (-d / n)), *(xi((N, 1, 0), x) - x * lq for x in range(d + 1)))


@cache
def F(body, d, a, b, m):  # Lemma 8, to depth 7
    N, G, nu = body
    stop = lambda k: sqrt(k * 2 ** xi(body, d, a, b))
    best, free = stop(m), n - a - tau * b
    if m == 0 or free <= 0 or a + b == 7:
        return best
    St = lambda k: 2 / N * F(body, d, a + 1, b, k) + (2 * tau / G * F(body, d, a, b + 1, k) if nu else 0)
    for ys in LAYERS:
        ks = [m] + [min(m, cnt(d, free, y * free)) for y in ys]
        last = stop(ks[-1])
        if a == b == 0:
            last = min(last, 7 * n * St(ks[-1]) / (80 * mu2(d)))
        best = min(best, sum(St(k) / (1 - y) for k, y in zip(ks, ys)) + last)
    return best


def lam(body, d):
    return log2(F(body, d, 0, 0, float(q) ** d))


def Lam(body, d):
    return add(0, lam(body, d)) if d else 0


@cache
def theorem5(K, L, T, LA, d1, d2, d0, k=8):
    """The terms low, cut, mid and top for bodies K and L, T key cells and LA = log2 L_A."""
    (n1, _, nu), n2 = K, L[0]
    pX = nu * k * n * log2(16 * G2 / q)
    p = k * n * log2(T * n2 / q) + pX
    low = add(
        *(
            C(d)
            - l * d * lq
            + l * Lam(K, d)
            + add(
                *(C(j, k) + j * lam(L, d) for j in range(1, k + 1)),
                *(
                    C(x, d) + C(j, k) + j * lam(L, d) + (k - j) * Lam(L, d - x) + x * lq + kappa(x) + (j - 1) * dl(x)
                    for x in range(1, d + 1)
                    for j in range(1, k + 1)
                    if nu
                ),
            )
            for d in range(1, d1 + 1)
        )
    )
    cut = add(
        *(
            C(z)
            + l * xi(K, z)
            - (l - nu) * z * lq
            + add(-p, 0, *(C(d) + k / 2 * (xi(L, d) + Mo(min(z, d))) for d in range(1, d1 + 1)))
            for z in range(d0 + 1, max(d1, d0 + 1) + 1)
        )
    )
    mid = -pX + add(
        *(
            C(b)
            + 2
            * add(
                *(
                    C(z)
                    + (l * xi(K, b + z) + k * xi(L, b + z) + k * Mo(z) - ((l - nu) * z + (l - nu - 1) * b) * lq) / 2
                    for z in range(d0 + 1)
                    if d1 < b + z <= d2
                )
            )
            for b in range(d2 + 1)
        )
    )
    n3 = 2 * n2 - 1
    pi2 = C(d2 + 1) + (nu + 1) * (d2 + 1) * lq + l * Mx(n1, d2 + 1)
    Xi = k * xi(L, d2) + add(*(C(d) + d for d in range(d2 + 1)))
    dmax = min(n - 1, floor(n * log2(sqrt(n) * (n1 - 1)) / lq))
    top = (
        k * n * log2(T)
        + nu * LA
        - 2 * p
        + add(
            -l * n * log2(n1),
            log2(3) + pi2 + 2 * Xi + k * n * log2(n2 / q),
            *(min(pi2, C(d) + l * Mx(n1, d)) + k * (Mx(n3, d) + n * log2(n3) + (d - n) * lq) for d in range(dmax + 1)),
        )
    )
    return low, cut, mid, top


def scaled(terms, keys, a1, a):
    """The four summands of Theorem 5 for 2^keys keys, alpha_1 = 2^-a1 and the other alphas 2^-a."""
    low, cut, mid, top = terms
    return low + a1, keys + cut + a, (keys + mid + a) / 2, (keys + top + a) / 2


pU, pX, pz = 2048 * log2(1022 * N2 / q), 2048 * log2(16 * G2 / q), l * n * log2(G1 / 2**19)
vanish = log2(n) + l * Mx(G1, 1)
dep = 1 + vanish - pU - pX
chi = n * add(-19 * l, 8 * log2(((q - 1) // 8 + 1) / q))  # Lemma 12
e1 = lambda LA: theorem5((N1, G1, 1), (N2, G2, 1), 1022, LA, 3, 56, 2)
eU = lambda: theorem5((N1, 1, 0), (N2, 1, 0), 1022, 0, 3, 20, 1)
eX = lambda: theorem5((G1, 1, 0), (G2, 1, 0), 16, 0, 4, 20, 2)


def eps_H(keys, excess):
    return log2(7) + keys + (512 + chi + excess) / 2 - pU - pX - pz


def adv1(LA, keys, x=None, grind=0, dep=dep):
    """Theorem 4: the mean over A (the worst of 2^grind draws), or for all but 2^-x of A."""
    a1, a, excess = (0, 0, 0) if x is None else (x + 1, x + 6, 100)
    return add(
        1 + dep,
        grind
        + add(
            1 + add(*scaled(e1(LA), keys, a1, a)),
            1 + add(*scaled(eU(), keys, a, a)),
            log2(3) + add(*scaled(eX(), keys, a, a)),
            eps_H(keys, excess),
        ),
    )


def hints(omega):
    return log2(sum(comb(2048, i) for i in range(omega + 1)))


wide = l * n * log2((2 * 507783 + 1) / G1)
narrow = log2(sum(comb(l * n, i) * 2 ** (19 * (l * n - i)) * (2**18 - 1) ** i for i in range(114))) - l * n * log2(G1)
LN = wide + hints(120)
show = lambda xs: "  ".join(f"{x:8.2f}" for x in xs)

print(f"tries {2**-pU:.2f}, trials {2**(-pX - pz):.2f}, slack {13*l*n - 2048*log2(1022):.1f} bits")
print("\nAll figures below are base-2 logarithms.")
print("\ntests                  L      adv1 (2^64 keys, all but 2^-20 of A)")
for name, LA in [(f"omega {w}", wide + hints(w)) for w in (75, 120, 136, 144, 160, 2048)] + [
    ("C87S", narrow + hints(120))
]:
    print(f"{name:16}{show([LA, adv1(LA, 64, 20)])}")
print("\nC87N (omega 120)")
print("z' vanishes in a slot, dep     ", show([vanish, dep]))
print("low, cut, mid, top             ", show(e1(LN)))
print("\nAt 2^30 keys, for all but 2^-20 of A")
print("low, cut, mid, top (summands)  ", show(scaled(e1(LN), 30, 21, 26)))
print("e_U, e_X, eps_H                ", show([add(*scaled(t, 30, 26, 26)) for t in (eU(), eX())] + [eps_H(30, 100)]))
KEYS = (30, 64, 80, 88, 94, 100, 128)
print("\nadv1, by number of keys        ", show(KEYS))
print("mean over A                    ", show(adv1(LN, k) for k in KEYS))
print("mean over A, without dep       ", show(adv1(LN, k, dep=-inf) for k in KEYS))
for x in (20, 40):
    print(f"all but 2^-{x} of A             ", show(adv1(LN, k, x) for k in KEYS))
for x in (20, 40):
    print(f"mean, worst of 2^{x} matrices   ", show(adv1(LN, k, grind=x) for k in KEYS))
