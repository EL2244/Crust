"""Evaluate Lemma 4 of Appendix A at the constants of the prototype."""
from math import floor, log, log2, sqrt

p = 2.0**-256                     # p' = p to double precision
M, m_f, F, K = 2.0**27, 2.0**20, 32, 2.0**33.01   # M = m * ell
m_e = 6                           # an old entry's digest and at most five windows
nu, w = 2.0**-198, 2.0**-511
n = 2.0**256                      # n* of SHA-256, the smallest primitive
rho = 2 / n


def density(bits):                # Lemma 5, plus M p'
    return (1 + 2.0**-18) * 2.0**-bits + M * p


def classical(C, bits=132):       # Lemma 4(d) with alpha = 3/2
    return C * (density(bits) + nu + C * w + K * p) + 0.75 * C * C * p + 2.0**-128


def quantum(T, C, bits=132, K=K, D=0.0, planted=0.0, untagged=None):
    """Lemma 4(b'). D is added to D_0, planted is sqrt(eta), and untagged(theta, ...) gives the terms of (c)."""
    eps, R = density(bits), T + C
    D0 = 2 * T * sqrt(rho) + sqrt(rho * T * C) + C * sqrt(2 * T) / n + D
    q1 = nu + R * w
    D1 = 4 * T * sqrt(q1) + 4 * sqrt((T + 1) * C * q1) + sqrt(q1)
    # Lemma 2's sum over queries, bounded by concavity
    Dq = (1 + 2 * (D0 + D1)) * T * sqrt(12 * (K + m_e * (C + (T + 1) / 2)) * p)
    delta, q = D0 + D1 + Dq, (m_e * R + K) * p
    ac = (1 + 2 * delta) * (sqrt(C * C / 2 + C * K) + sqrt(C * T)) * sqrt(p) + planted
    Dc = ac * (1 + sqrt(2 * C * q))
    M1, Y, Lam = min(T + 1, M), 2 * T + 4 * C * q, 1 + log(min(C, M))
    A1 = (T * sqrt(8) + sqrt(2 * C)) * sqrt(eps)
    gamma, X = 1 + 2 * (delta + Dc + sqrt(q)), C * C * p / 2
    best = float("inf")
    if C * T * p > 1 / 64:
        return best
    for e in range(0, 512):
        theta = 2.0 ** (e / 4)
        beta = sqrt(2 * Lam * theta * C * Y * p)
        lam = (sqrt(2 * M1 * C * (m_f * C / theta + F * T) * p) + sqrt(3 * M * C * T * p)
               + sqrt((C * C + 2 * C * T) * p) + sqrt(2 * X) + beta + planted)
        if untagged:
            more_beta, more_lam = untagged(theta, Lam, Y)
            beta, lam = beta + more_beta, lam + more_lam + planted
        if lam < 1:
            best = min(best, delta + Dc + gamma * ((2 * T + sqrt(C)) * sqrt(eps) + sqrt(X))
                       + beta + lam * (1 + A1 + sqrt(2 * X) + beta) / (1 - lam))
    return best**2 + 2.0**-128


def budget(f, target):            # log2 of the budget at which f reaches target, rounded down
    lo, hi = 0.0, 140.0
    for _ in range(40):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid) < target else (lo, mid)
    return floor(10 * lo) / 10


def main():
    C = 2.0**104
    for name, target in (("1", 1), ("1/2", 0.5), ("2^-20", 2.0**-20)):
        print(f"bound reaches {name}: 2^{budget(classical, target)} calls, or "
              f"2^{budget(lambda T: quantum(T, C), target)} queries beside 2^104 calls")
    print(f"bound at 2^96 calls and no queries: 2^{log2(classical(2.0**96)):.1f}")
    print(f"round error 2^-136: 2^{budget(lambda T: quantum(T, C, 136), 1)} queries beside 2^104 calls")
    print(f"no round error: 2^{budget(lambda T: quantum(T, C, 1000), 1)} queries beside 2^104 calls")

    # Further figures of Appendix A
    for c in (112, 120):
        print(f"bound reaches 1: 2^{budget(lambda T: quantum(T, 2.0**c), 1)} queries beside 2^{c} calls")
    print(f"with one query, bound reaches 1 at 2^{budget(lambda C: quantum(1.0, C), 1)} calls")
    for c in (74, 96, 104):
        print(f"bound at 2^30 queries and 2^{c} calls: 2^{log2(quantum(2.0**30, 2.0**c)):.0f}")
    for c in (74, 96):
        print(f"no round error: 2^{budget(lambda T: quantum(T, 2.0**c, 1000), 1)} queries beside 2^{c} calls")
    for alpha in (2, 3):              # with the signature's roots; by the coarse count
        print(f"alpha = {alpha}: 2^{budget(lambda C: classical(C) + (alpha - 1.5) * C * C * p / 2, 1)} calls")
    print(f"round error 2^-81.1: 2^{budget(lambda C: classical(C, 81.1), 1)} calls, or "
          f"2^{budget(lambda T: quantum(T, 2.0**74, 81.1), 1)} queries beside 2^74 calls")
    global nu
    nu = 2.0**-180
    print("nu = 2^-180: " + ", ".join(f"2^{budget(lambda T: quantum(T, 2.0**c), 1)}" for c in (104, 112, 120))
          + " queries beside 2^104, 2^112 and 2^120 calls")


if __name__ == "__main__":
    main()
