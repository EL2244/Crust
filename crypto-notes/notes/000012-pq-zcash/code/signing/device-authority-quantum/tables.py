"""Evaluates the bounds of Sections 4 to 6, with the formulas of bounds.py."""

from math import ceil, factorial, inf, log2, prod, sqrt

from bounds import SETS, adv, bits, col, cover, down, ladder, theorem1

US, UW = 2**30, 2**40  # seeds, and wide keys of one purpose
P = 2.0**-256
LOADS = {  # V = V_b, l, l_V
    "A": (2.0**44, 2.0**52, 2.0**52),
    "B": (2.0**64, 2.0**77, 2.0**77),
    "C": (2.0**94, 2.0**102, 640 * 2.0**94),
    "D": (2.0**94, 640 * 2.0**110, 640 * 2.0**110),
    "E": (2.0**94, 2.0**107, 2.0**107),
}
ATTACKERS = ["classical", inf, 2.0**40, 2.0**62]
PD = dict(D=2.0**62, nd=352, kappa=256, rho=224, tau=256)
P2 = dict(D=inf, nd=384, kappa=384, rho=288, tau=256)


def neg(x, digits=1):
    return down(-log2(x), digits)


def device(s, covers, U, D, load="B"):
    """Theorem 1 and col, as functions of T."""
    V, l, lV = LOADS[load]
    es, f = theorem1(s, covers, U, US, UW, l, lV, V)
    return (lambda T: adv(T, D, es, f)), (lambda T: col(T, D, l, 2.0 ** -s["nd"]))


def theorem3(T, D, N, p1, p):
    if D == "classical":
        return N * (T + 8) * (p1 + p) + 8 * N * N * p1
    search = 2 * sqrt(min(D, T) * T) + 3
    return ((search + 30 * sqrt(T)) * sqrt(N * p1) + search * sqrt(N * p) + sqrt(8 * N * N * p1)) ** 2


def lemma_s(T, D, m, pass1):
    l, e1 = LOADS["B"][1], pass1 * US * P
    if D == "classical":
        return (T + l) * (m * P + e1) + US / 2 * e1
    search = 2 * sqrt(min(D, T) * T)
    return ((search + sqrt(l)) * sqrt(m * P) + search * sqrt(e1) + sqrt((l + US / 2) * e1)) ** 2


def lemma_t(T, N, h=16, salt=2.0**-192):
    l = LOADS["B"][1]
    return (
        2 * sqrt((T + l) * N) * (sqrt(salt) + (h - 1) * sqrt(P))
        + (2 * T + sqrt(l)) * sqrt(h * N * P)
        + N * sqrt(salt + h * h * P)
    ) ** 2


print("Section 4: Theorem 3")
nu = lambda s, nd: 1 + sum(min(1, 2.0 ** (36 + s * i - nd * (i - 1)) / factorial(i)) for i in range(2, 12))
print(f"  nu in P2: {nu(320, 384):.4f}")
for n in (40, 64):
    print(
        f"  N = 2^{n}:",
        *(
            f"{name} {bits(lambda T: theorem3(T, D, 2.0**n, p1, p))};"
            for name, D, p1, p in [
                ("P1 classical", "classical", nu(64, 256) * P, P),
                ("P1", inf, nu(64, 256) * P, P),
                ("P2", inf, 6.01 * 2.0**-384, 2.0**-384),
                ("PD", 2.0**62, P, 2.0**-352),
            ]
        ),
    )
more = lambda T: (sqrt(theorem3(T, inf, 2.0**40, 6.01 * 2.0**-384, 2.0**-384)) + 2 * T * sqrt(2.0**40 * P)) ** 2
print("  P2 at N = 2^40, with one pass on 2^40 keys of 32 bytes:", bits(more))

print("\nSection 5: Lemma S at load B (classical, quantum)")
for name, m, pass1 in [
    ("policy", 9 * 2**30, 1),
    ("address", 1 + 2**-8.8, 0),
    ("certificate, date last", 2**92, 1),
    ("certificate, date first", 2**62 * (1 + 2**-5), 1),
]:
    print(f"  {name:24}", *(bits(lambda T: lemma_s(T, D, m, pass1)) for D in ATTACKERS[:2]))
print("  collisions among certificates: 2^-%s" % neg(2**30 * (1 + 2**-5) * 2.0**124 * P))
print("  Lemma T, quantum, 2^40 and 2^64 runs:", *(bits(lambda T: lemma_t(T, 2.0**n)) for n in (40, 64)))

print("\nSection 6: the 640-call set (classical, quantum, D = 2^40, D = 2^62)")
s, U = SETS["C640"], 2**30
covers = cover(s, U)
e3 = theorem1(s, covers, U, US, UW, 0, 0, 0)[0][2]
for load, (V, l, lV) in LOADS.items():
    pairs = [device(s, covers, U, D, load) for D in ATTACKERS]
    print(f"  load {load}: l_V e_3 2^-{neg(lV * e3)}, col at T = 0 2^-{neg(4.74**2 * l * l * P)}")
    print(
        "    Theorem 1",
        *(bits(f) for f, c in pairs),
        "| col",
        *(bits(c) for f, c in pairs),
        "| sum",
        *(bits(lambda T: f(T) + c(T)) for f, c in pairs),
        "| col in P2, PD",
        *(bits(lambda T: col(T, x["D"], l, 2.0 ** -x["nd"])) for x in (P2, PD)),
    )
pairs = [device(s, covers, U, D) for D in ATTACKERS[:2]]
print("  sum reaches 1/2, load B:", *(bits(lambda T: 2 * (f(T) + c(T))) for f, c in pairs))
print("  f with l_V = V_b = 0: 2^-%s" % neg(theorem1(s, covers, U, US, UW, 2.0**120, 0, 0)[1]))
print("  a_0 plus the whole cover: 2^-%s" % neg(s["a0"] + covers[0], 2))

print("\nKeys and signatures, load A: cover; Theorem 1 (classical, quantum)")
WS = dict(s, k=168, pi=64, L=91, g=12, M=256, N=2**22.47, a0=2.0**-128 + 2.0**-168)
for name, x, u, q in [
    ("C640", s, 0, 64),
    ("C640", s, 30, 64),
    ("C640", s, 40, 64),
    ("C640", s, 30, 65),
    ("C640", s, 30, 66),
    ("WS-128", WS, 0, 12),
    ("WS-128", WS, 30, 12),
    ("WS-128", WS, 30, 13),
]:
    best, excess = cover(x, 2**u, 2.0**q)
    best = min(best, cover(dict(x, a0=2.0**-80), 2**u, 2.0**q)[0])  # larger cutoffs too
    print(
        f"  {name:6} U = 2^{u}, q = 2^{q}: {neg(best)};",
        *(bits(device(x, (best, excess), 2**u, D, "A")[0]) for D in ATTACKERS[:2]),
    )
print("Requests like those of load C, U = 2^30: Theorem 1 (classical, quantum)")
for q in (65, 66):
    covers = cover(s, U, 2.0**q)
    covers = (min(covers[0], cover(dict(s, a0=2.0**-80), U, 2.0**q)[0]), covers[1])
    for name, V in [("q", 2.0**q), ("Uq", U * 2.0**q)]:
        es, f = theorem1(s, covers, U, US, UW, 2**8 * V, 640 * V, V)
        print(
            f"  q = 2^{q}, V = {name:2}: l_V e_3 2^{-neg(640 * V * es[2])};",
            *(bits(lambda T: adv(T, D, es, f)) if f < 1 else "none" for D in ATTACKERS[:2]),
        )

print("\nWidths (n, n_d, kappa, k' = rho): Theorem 1 plus col, then with one bit less in each")
for profile, widths in [(PD, (193, 323, 241, 201)), (P2, (259, 387, 306, 266))]:
    out = []
    for less in range(-1, 4):
        n, nd, kappa, rho = (x - (i == less) for i, x in enumerate(widths))
        x = dict(profile, nd=nd, kappa=kappa, rho=rho, pi=88, N=2.0**80, en=2.0**-n, a0=2.0**-n + 2.0 ** -(n + 8))
        f, c = device(x, [x["a0"] / 16], U, x["D"])
        out.append(bits(lambda T: f(T) + c(T)))
    print(" ", widths, *out)

print("\nWider sets at load B")
H62, H64 = [1024] + [64] * 2 + [32] * 8, [1024] + [64] * 4 + [32] * 6
coded = lambda fours, *rest: [1, 2] + [4] * fours + list(rest)


def secret_calls(ladders, ladder_nodes, walk_nodes, k):
    """Family-10 calls of a pass: k-bit secrets cut from 512-bit cells, and one subkey per ladder and walk."""
    return ladders * (ceil((ladder_nodes - 1) * k / 512) + 1) + ceil((walk_nodes - 1) * k / 512) + 1


for name, profile, n, k, pi, a, b, zeros, levels, w, L in [
    ("D4u", PD, 194, 197, 55, 4, [1] * 92, 10, H64, 4, 95),
    ("D4c", PD, 200, 208, 96, 4, coded(16, 3), 0, H64, 4, 94),
    ("PD, 925 rows", PD, 200, 208, 96, 4, coded(17), 1, H64, 4, 96),
    ("Q3u", P2, 260, 268, 72, 3, [1] * 160, 4, [729, 81] + [27] * 10, 5, 161),
    ("P2, 3^39 walks", P2, 260, 268, 72, 3, [1] * 160, 4, [729] + [27] * 11, 5, 170),
    ("the same, L' = 174", P2, 260, 268, 72, 3, [1] * 160, 4, [729] + [27] * 11, 5, 174),
    ("Q4c", P2, 259, 267, 80, 4, coded(22, 2), 0, H64, 4, 128),
    ("P2, n = 256", P2, 256, 264, 80, 4, coded(22, 1), 0, H62, 4, 135),
]:
    W = [a * x for x in [1] + b[:-1]]
    gamma = lambda digits: (243 / 256) ** ceil(digits / 5) if a == 3 else 1
    pi_h = 2.0**-zeros * gamma(len(b)) * prod(factorial(x) / y**x for x, y in zip(b, W))
    acc = 2.0**-zeros * gamma(len(b)) * prod(1 - i / y for x, y in zip(b, W) for i in range(x))
    selectors = sum(ceil(log2(x) / log2(a) - 1e-9) for x in levels)
    g = 8 - log2(gamma(selectors + L))
    ladder_rows, ladder_nodes = ladder(a, b, zeros)[:2]
    rows = 1 + selectors + len(levels) * ladder_rows + 1 + L
    # A pass builds one top ladder, every lower level and one walk, and finds the counters.
    ladders, walk_nodes = 1 + sum(levels[1:]), sum(a ** min(i, w) for i in range(L + 1))
    calls = ladder_nodes * ladders + sum(levels[1:]) / (a - 1) + walk_nodes + len(levels) / acc + 2**g
    secrets = secret_calls(ladders, ladder_nodes, walk_nodes, k)
    block = 64 * ceil(a * n / 64) if max(b) > 1 else a * n
    en = max(2.0**-n, pi_h)
    x = dict(profile, pi=pi, N=2.0**80, en=en, a0=en + 2.0**-k, a=a, w=w, L=L, g=g, M=prod(levels), rmax=110)
    pairs = [device(x, cover(x, 2**u), 2**u, x["D"]) for u in (30, 40)]
    print(
        f"  {name:18} rows {rows}, signer's calls {calls:.0f}, input bits {block + k + pi + 82};",
        "U = 2^30, 2^40: Theorem 1",
        *(bits(f) for f, c in pairs),
        "| sum",
        *(bits(lambda T: f(T) + c(T)) for f, c in pairs),
    )
    print(f"    calls in family 10: {secrets}, or {100 * secrets / calls:.1f}% more; together {calls + secrets:.0f}")
    if name == "Q3u":
        print("    bytes split into ternary digits:", len(levels) * ceil(len(b) / 5) + ceil((selectors + L) / 5))
    if name == "Q4c":
        f, c = device(dict(x, nd=387), cover(x, U), U, inf)
        print("    sum with 387-bit digests:", bits(lambda T: f(T) + c(T)))
