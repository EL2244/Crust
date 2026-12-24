"""Evaluate the bounds of three-hash-ladder. Every figure is a base-2 logarithm."""
from math import factorial, log2, sqrt

P = 2.0**-256
EPS = 2.0**-132
LOADS = (31, 37, 46)  # cells in 50 years at 1, 100 and 50,000 per second
HONEST = 24           # honest oracle calls per cell: the trees of PK and of AK in sizes.out, and grinding
ATTEMPTS = 8 * 2.0**LOADS[-1]  # eight for each cell, at the highest load


def extraction(T, C, eps=EPS, nu=2.0**21):
    """Theorem 1."""
    if T == 0:
        return C * eps + 2 * C * C * P + C * P
    U, e = T + C, eps + nu * P
    bad = T * sqrt(2 * e + 4 * e * e + 3 * U * nu * P) + sqrt(C * e) + C * sqrt(2 * U * nu * P)
    return 8 / 9 * (1 + U * P)**2 * U**3 * P + bad**2


def two_budgets(T, C, eps=EPS):
    """Lemma H of seal-oracle-steps, with q = (4U + 3)p."""
    q = (4 * (T + C) + 3) * P
    d = eps + q
    u, u1 = T * sqrt(max(2 * d + 4 * d * d, 3 * q)), T * sqrt(3 * q)
    e, s, a = sqrt(C * eps), sqrt(q * C * T), float("inf")
    for _ in range(200):  # descend to the largest fixed point
        w = C * q + s * min(2, 6 * a)
        a = u + e + sqrt(5 * e * e + (e + sqrt(w))**2 + 2 * e * (u + u1))
    return a * a


def simulation(U, w, n=ATTEMPTS, N=2.0**18, k=16):
    """Theorem 3, at the largest k that 2^22 blocks allow."""
    pw = P * (2.0**(-64 * w) + P * P)
    return (1.5 * n * N * (sqrt(U * pw) + k * P * sqrt(2 * U))
            + 2 * U * sqrt(n * pw + 2 * k * n * N * P * P) + n * n * N * pw + (n * N * k * P)**2)


def bank(mu, extra, a=896, n=256):
    """Lemma 6 of tower-quantum-theorem for 2^mu queries, with r = 3 mu + extra + 1 and B! >= 2^(2 mu + extra):
    the distance, the gates per query and the qubits of the table."""
    r, B = 3 * mu + extra + 1, 1
    while factorial(B) < 2**(2 * mu + extra):
        B += 1
    k = r - mu
    W = k + a + n + 1
    gates = 2 * a * r + 2 * B * (r * r + 4 * r) + B * (20 * k + 8 * W + 40) + 3 * mu + 2 * a + 11 * n + k + 64
    return 6 * 2.0**mu * sqrt(1 / factorial(B) + 2.5 * 2.0**(mu - r)), gates, 2.0**mu * B * W


def reach(bound, target=1.0):
    lo, hi = 0.0, 250.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < target else (lo, mid)
    return "%.2f" % lo


def birthday(C):
    return C * C * P / 2


def supply(C, eps=EPS):
    return extraction(0, C + 1, eps) + birthday(C)


def authority(C):  # without EUF and PRF; the second birthday term is the sum of q_i^2 p / 2
    return supply(C) + birthday(C)


def block_proof(C):  # Er(0, C) of seal-oracle-steps
    return C * EPS + C * C * P


def quantum(target=1.0, **kw):  # the extraction term, at each load
    return " ".join(reach(lambda T: extraction(T, 2.0**(n + HONEST), **kw), target) for n in LOADS)


print("Theorem 2: classical; quantum at the three loads")
for name, t in (("1", 1.0), ("1/2", 0.5), ("2^-20", 2.0**-20)):
    print("  bound %s: %s; %s" % (name, reach(supply, t), quantum(t)))
print("  bound 1, round error 2^-136: %s; %s" % (reach(lambda C: supply(C, 2.0**-136)), quantum(eps=2.0**-136)))
print("  value at T = 1:", " ".join("%.2f" % log2(extraction(1, 2.0**(n + HONEST))) for n in LOADS))
print("  mirror ladder, classical:", reach(lambda C: C * EPS + 2 * birthday(C)))
print("Classical calls at T = 1: Theorem 1 %s; Lemma H %s"
      % (reach(lambda C: extraction(1, C)), reach(lambda C: two_budgets(1, C))))
print("Theorem 4: %s; %s" % (reach(authority), quantum(nu=2.0**24)))
print("Corollary 5, classical: supply %s; authority %s"
      % (reach(lambda C: supply(C) + block_proof(C)), reach(lambda C: authority(C) + block_proof(C))))
for w in (2, 1):
    print("Theorem 3, w = %d: value at U = 2^73 %.2f; bound 1 at %s"
          % (w, log2(simulation(2.0**73, w)), reach(lambda U: simulation(U, w))))
print("Guessing one of 2^49 seeds: %s; %s"
      % (reach(lambda U: U * ATTEMPTS * P), reach(lambda U: 2 * U * sqrt(ATTEMPTS * P))))
print("Witness indistinguishability: %.2f" % log2(sqrt(2 * ATTEMPTS * 2.0**18 * P)))
print("Simulating the oracle at the highest load, in compressions: %.1f" % (log2(2.0**65.5 + 2.0**(LOADS[-1] + HONEST)) + 22.7 - 15))

print("Lemma H in place of Theorem 1, at the three loads")
for name, t in (("1", 1.0), ("1/2", 0.5), ("2^-20", 2.0**-20)):
    print("  bound %s: %s" % (name, " ".join(reach(lambda T: two_budgets(T, 2.0**(n + HONEST)), t) for n in LOADS)))
print("  value at T = 1:", " ".join("%.2f" % log2(two_budgets(1, 2.0**(n + HONEST))) for n in LOADS))
print("At nu = 2^24 and T = 1: classical calls %s; value at the highest load %.2f"
      % (reach(lambda C: extraction(1, C, nu=2.0**24)), log2(extraction(1, 2.0**(LOADS[-1] + HONEST), nu=2.0**24))))
print("Guessing a seed at U = 2^73: %.2f; %.2f" % (log2(2.0**73 * ATTEMPTS * P), log2(2 * 2.0**73 * sqrt(ATTEMPTS * P))))
print("The finer simulation: distance, gates per query, qubits")
for mu in (66, 71):
    print("  up to 2^%d queries: %s" % (mu, " ".join("%.1f" % log2(x) for x in bank(mu, 67))))
work = (2.0**55.5 + 2.0**(LOADS[-1] + HONEST)) * bank(71, 67)[1] / 2**15
print("  at the highest load, in compressions: %.1f" % log2(work))
print("Col as T^3 p: at T = 2^55.5 %.1f; at that size %.1f" % (log2(2.0**(3 * 55.5) * P), log2(work**3 * P)))
plain = (11 * 896 + 256 + 20) / 2**15  # compressions per U^2, for one sorted list
print("Without quantum RAM: U^2 times %.1f; passes 2^(2 * 256 / 5) at U = %s; at the three loads %s"
      % (log2(plain), reach(lambda U: plain * U * U, 2.0**102.4),
         " ".join("%.1f" % log2(plain * 4.0**(n + HONEST)) for n in LOADS)))
