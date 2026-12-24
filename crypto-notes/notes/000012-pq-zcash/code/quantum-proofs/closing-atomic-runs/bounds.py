"""Evaluates the bounds of Theorem T1 and the simulator's cost factor c_B.

Each figure in a table is log2 of the number T of queries at which the error reaches 1.
"""

from math import exp, log2, sqrt

# The caps of Section 1: tweaks, classes, grinding bits, verifier calls.
NPOS, CLASSES, G, V = 2.0**24, 2.0**10, 24, 2.0**12

# -log2 of the round error, digest bits, seed bits, salt words,
# -log2 of the abort probability, log2 of the cascade length.
PROFILES = {
    "P1": (132, 256, 256, 8, 184, 15),
    "P2": (264, 392, 384, 11, 311, 15),
    "wide PD": (197, 360, 256, 10, 247, 15),
}


def errors(profile, seeded, depth, N, T):
    """The errors of (a) and (b), and halt. depth is "classical", None or log2 D."""
    le, n, kc, sg, lab, lc = PROFILES[profile]
    eps, p, c9 = 2.0**-le, 2.0**-n, 2.0**lc
    e = N * 2.0 ** -(kc if seeded else min(64 * sg, n + 64))
    root_P = (CLASSES + 3 * 2 ** (G / 2)) * sqrt(p)
    halt = N * (2.0**-lab + 3 * exp(-256) + 2.0 ** (8 - 64 * sg))
    halt += N * N * (NPOS + 3 * 2**G) * p
    if seeded:
        root_P += (c9 + 1) * 2 ** (-kc / 2)
        halt += N * N * (c9 + 1) * 2.0**-kc / 2
    T1 = T + N
    eta = N * T * (2 ** (G + 1) + 3) * p
    if depth == "classical":
        z = T * e + T * N * max(2**G * p, 2.0**-kc if seeded else 0) + halt
        return z, T * (eps + N * p) + T1 * T1 * p / 2 + eta + z, halt
    D = T if depth is None else min(T, 2.0**depth)
    delta = 2 * sqrt(D * T * e) + 2 * sqrt(T * N) * root_P
    seq = sqrt(6 * T * T * (eps + 2 * N * p) + 3 * p * T * T * T)
    links = 6 * CLASSES * N * p + (12 * CLASSES + 13 * NPOS) * T1 * p
    par = sqrt(D * T) * (sqrt(6 * eps) + sqrt(links))
    b = min(seq, par) + N * sqrt(6 * T1 * p) + sqrt(eta)
    return delta + halt, delta + sqrt(b * b + 2 * (V + N) * p + halt), halt


def bits(part, profile, seeded, depth, N=2.0**40):
    lo, hi = 0.0, 400.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if errors(profile, seeded, depth, N, 2.0**mid)["ab".index(part)] < 1:
            lo = mid
        else:
            hi = mid
    return lo


ROWS = [
    ("P1", "classical"),
    ("P1", None),
    ("P1", 62),
    ("P1", 40),
    ("P2", "classical"),
    ("P2", None),
    ("wide PD", "classical"),
    ("wide PD", 62),
]
HEADS = ["(b) true", "(b) seeded", "(b) N=0", "(a) true", "(a) seeded"]
print("N = 2^40".ljust(27) + "".join(h.rjust(12) for h in HEADS))
for profile, depth in ROWS:
    who = {"classical": "classical", None: "quantum"}.get(depth, f"quantum, D = 2^{depth}")
    row = [
        bits("b", profile, False, depth),
        bits("b", profile, True, depth),
        bits("b", profile, False, depth, 0.0),
        bits("a", profile, False, depth),
        bits("a", profile, True, depth),
    ]
    print(f"{profile} {who}".ljust(27) + "".join(f"{x:12.1f}" for x in row))

print(f"\nlog2(P/p) with true randomness: {2 * log2(CLASSES + 3 * 2 ** (G / 2)):.2f}")
for profile in PROFILES:
    print(f"{profile}: log2(halt) = {log2(errors(profile, True, None, 2.0**40, 1.0)[2]):.1f} (seeded)")
print(f"c_B at n = 256: {1 + (4 * (3 * 256 + 58) + 6 * 256 + 430) / 2**13:.3f}")


def errors_v(profile, seeded, depth, N, T, Tc):
    """The errors of (a) and (b) in Corollary (v), with the verifier's calls among the Tc free ones."""
    le, n, kc, sg, lab, lc = PROFILES[profile]
    eps, p, c9 = 2.0**-le, 2.0**-n, 2.0**lc
    e = N * 2.0 ** -(kc if seeded else min(64 * sg, n + 64))
    root_P = (CLASSES + 3 * 2 ** (G / 2)) * sqrt(p) + ((c9 + 1) * 2 ** (-kc / 2) if seeded else 0)
    halt = errors(profile, seeded, None, N, 1.0)[2] + Tc * e
    D = T if depth is None else min(T, 2.0**depth)
    Tb, T2 = T + Tc + N, T + Tc
    q = (Tb + N) * p
    b = sqrt(6 * T2 * T2 * (eps + 2 * N * p) + 3 * p * T2 * T2 * T2)
    b += N * sqrt(6 * Tb * p) + sqrt(N * T2 * (2 ** (G + 1) + 3) * p)
    if q <= 2.0**-11:
        y, r = sqrt(8 * p / 3) * (Tb + N) ** 1.5, (Tc + N) * sqrt(6 * q)
        cl = min(y, sqrt(12 * D * T * q) + r) + sqrt(N * Tb * 2 ** (G + 1) * p)
        m = min(T * sqrt(6 * eps) + y, sqrt(D * T) * (sqrt(6 * eps) + sqrt(13 * (NPOS + CLASSES) * q)) + r)
        m += sqrt(6 * eps * Tc) + sqrt(N * Tb * NPOS * p)
        b = min(b, sqrt(cl * cl + m * m))
    delta = 2 * sqrt(D * T * e) + 2 * sqrt(T2 * N) * root_P
    return delta + halt, delta + sqrt(b * b + 2 * (Tc + N) * p + halt)


def bits_v(part, profile, seeded, depth, Tc):
    lo, hi = 0.0, 330.0
    for _ in range(60):
        mid = (lo + hi) / 2
        if errors_v(profile, seeded, depth, 2.0**40, 2.0**mid, Tc)["ab".index(part)] < 1:
            lo = mid
        else:
            hi = mid
    return lo


print("\nCorollary (v), T_c = 2^52: (b) true, (b) seeded, (a) true, (a) seeded")
for profile, depth in ROWS:
    if depth != "classical":
        row = [bits_v(part, profile, s, depth, 2.0**52) for part in "ba" for s in (False, True)]
        who = "quantum" if depth is None else f"quantum, D = 2^{depth}"
        print(f"{profile} {who}".ljust(27) + "".join(f"{x:12.1f}" for x in row))

N, A_H = 2.0**40, 3 * 256 + 58
true, seeded = (log2(errors("P1", s, None, N, 2.0**64)[0]) for s in (False, True))
print(f"\nP1, T = 2^64: log2 of the error of (a) = {true:.1f} (true), {seeded:.1f} (seeded)")
print(
    f"P1 simulator: log2 of its free work = {log2(N * (2**31 + 3 * 2 ** (G + 8))):.1f}, "
    f"of its table's bits = {log2(N * NPOS * (A_H + 3 * 256 + 6)):.1f}"
)
