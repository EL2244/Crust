"""Evaluate Theorem A-ck (B.10) and Theorem A-STD (B.12) of the sealed-cell design.

A count of bits is log2 of the work T at which a bound reaches 1, rounded down.
The work-independent term is the quantum bound at T = 0. One-wayness has its
generic value, by Lemma O(ii) of preimage-proof-signature. The terms d_Q and
those in e^(-2^19) or e^(-2^51) are too small for a float and are left out.
"""
from dataclasses import dataclass, replace
from math import comb, exp, floor, inf, log2, sqrt

# Section 4 of cell-transfer-bounds at 2^40 cells: honest work, extraction, the core.
R_CHAIN = 2.0**68 + 2.0**40 * (2.0**31 + 12 * 2.0**34) + 2.0**80
DEPTHS = (None, inf, 2.0**40, 2.0**62)      # None is a classical attacker


@dataclass(frozen=True)
class Game:
    form: str = "S+"            # the rule for signing randomness: S or S+
    digest: int = 256           # bits of a digest
    key: int = 256              # bits of the spend key
    ck: int = 256               # bits of the randomness key
    seed: int = 256
    eps: float = 2.0**-132      # round error of the signature
    seeds: float = 2.0**30
    users: float = 2.0**31
    per_key: float = 2.0**64    # q
    runs: float = 2.0**95       # N_r
    sets: float = 2.0**10       # parameter sets, or kinds of build
    Tc: float = 2.0**52         # free calls and the verifier's calls
    R: float = R_CHAIN          # free calls under the tags of seeds and randomness keys
    omega: int = 32             # digests that one priced query forbids (B.12, M2)
    fr: float = 0

    p = property(lambda g: 2.0**-g.digest)
    e1 = property(lambda g: g.seeds * 2.0**-g.seed)

    @property
    def ec(g):
        return 2.0**-g.ck * (g.users if g.form == "S" else 1)

    @property
    def form_terms(g):
        """What form S adds to bad."""
        return g.users**2 * 2.0**-(g.ck + 1) if g.form == "S" else 0


def rise(a, d):
    """(a + d)^1.5 - a^1.5, without cancellation."""
    b = a + d
    return d * (b + sqrt(a * b) + a) / (sqrt(b) + sqrt(a)) if d else 0


def sequential(T, eps, p):
    """Theorem 1 of one-layer-fold-quantum."""
    d = eps + T * p
    return ((1 + d) * sqrt(8) / (3 * p) * rise(eps, T * p) + sqrt(T * d / (1 - d)))**2 if d < 1 else inf


def extraction(g, T, D, omega, p_link, m, second_r):
    """Lemma F of preimage-proof-signature, with the replacements of Lemma F*."""
    Tc, Tb, p = g.Tc, T + g.Tc, g.p
    e2 = 2 * g.eps + 4 * g.eps**2
    cl = min(sequential(Tb, 0, p), 6 * Tb * p * (sqrt(D * T) + sqrt(Tc))**2)
    r = min(Tc * sqrt(3 * p_link * Tb), second_r)
    kappa = 3 * p * (1 + sqrt(6 * Tb * p))**2
    a = sqrt(e2 * Tc) + min(
        T * sqrt(e2) + sqrt(4 * p_link / 3) * Tb**1.5,
        T * sqrt(e2) + T * sqrt(3 * p_link * Tb) + r,
        sqrt(e2 * D * T) + sqrt(kappa * m * D * Tb * min(Tb / 2, T)) + r)
    return min(sequential(Tb, g.eps, omega * p), cl + a**2)


def one_way(g, T, D, Tc):
    """Lemma O(ii): an inverter with time T, depth D and Tc classical units."""
    e = 2 * g.users * 2.0**-g.key
    rest = (Tc + 1) * e + 2 * g.users**2 * 2.0**-g.key
    if D is None:
        return T * e + rest
    return (2 * sqrt(min(D, T) * T * e) + sqrt(rest))**2


# The tweak layout of B.10.
TWEAK_POS, TWEAK_CLASSES = 5568, 103


def a_ck(g, T, D):
    """Theorem A-ck."""
    p, Tc, Tb, Nr = g.p, g.Tc, T + g.Tc, g.runs
    names = g.users * g.sets * g.per_key
    ez = Nr * 2.0**-min(512, g.digest + 128)
    selections = exp(min(500, TWEAK_POS * names**2 * p / 2))
    tail = Nr**2 * (TWEAK_POS * 2.0**-512 + TWEAK_CLASSES * p * 2.0**-115) + exp(-256)
    bad = (g.fr + g.R * (g.e1 + g.ec) + g.seeds**2 * 2.0**-(g.seed + 1) + g.form_terms
           + Tc * (ez + Nr * p) + Nr * g.per_key * p / 2 + tail)
    Tc_B = 2 * Tc + 2**17 * (Nr + TWEAK_POS) + 2**22 + 2.0**84
    if D is None:
        return (one_way(g, 4 * T, None, Tc_B) + selections * (Tb * g.eps + Tb**2 * p / 2)
                + 4 * Tb * names * p + T * (g.e1 + g.ec + ez + Nr * p) + bad)
    D = min(D, T)
    second_r = (sqrt(3 * TWEAK_POS * Tc * Tb * p)
                + Tb * sqrt(45 * TWEAK_POS * Tc * p * (g.eps + Tb * p)))
    ks = extraction(g, T, D, 1, p, TWEAK_POS + 2 * TWEAK_CLASSES, second_r)
    P = p * (1 + TWEAK_CLASSES * 2.0**-57)**2
    delta = 2 * sqrt(D * T) * (sqrt(g.e1) + sqrt(g.ec) + sqrt(ez)) + 2 * sqrt(T * Nr * P)
    rest = (one_way(g, 4 * T, 7 * D + 1, Tc_B) + selections * ks
            + (2 * sqrt(D * T) + sqrt(Tc))**2 * names * p + 3 * Tb * names * p + 2 * Tc * p + bad)
    return (delta + sqrt(rest))**2


# This design's layout (B.12): leaves, five classes of nodes, steps 0 to 37.
LEAVES, NODES, STEPS = 1536, (768, 384, 192, 96, 48), 38
TREE_POS = LEAVES + sum(NODES) + 1
N_POS = LEAVES + sum(NODES) + STEPS
S = LEAVES**2 + sum(m * m for m in NODES) + STEPS
M_LINK = 1538 + sum(m * m + 2 * m for m in NODES) + 114
P_Z, SIGMA0 = 2.0**-360, 2.0**-365


def inverter_units(g):
    return 2 * g.Tc + 2**17 * (g.runs + N_POS) + 2**22 + 2.0**84


def std_bad(g):
    """The terms of bad in Theorem A-STD, by name."""
    p, N1 = g.p, g.users * g.per_key
    return {
        "fr": g.fr,
        "free calls on seeds and randomness keys": g.R * (g.e1 + g.ec),
        "equal seeds": g.seeds**2 * 2.0**-(g.seed + 1),
        "overlapping runs": (g.Tc + g.runs) * g.runs * SIGMA0,
        "two collisions on one path": sum(NODES) * g.sets * S * N1**3 * p * p,
        "unused names": S * N1 * p,
        "form": g.form_terms,
        "grinding": exp(-256),
    }


def a_std(g, T, D):
    """Theorem A-STD. The term e_z = N_r 2^-1024 is below a float's range."""
    p, Tc, Tb, Nr, N1 = g.p, g.Tc, T + g.Tc, g.runs, g.users * g.per_key
    selections = exp(min(500, TREE_POS * g.sets * N1**2 * p / 2))
    hn, bad = LEAVES * N1 * p, sum(std_bad(g).values())
    if D is None:
        return (one_way(g, 11 * T, None, inverter_units(g))
                + selections * (Tb * g.eps + g.omega * Tb**2 * p / 2)
                + Tb * hn + T * (g.e1 + g.ec + Nr * SIGMA0) + bad)
    D, ps = min(D, T), 769 * p
    second_r = (sqrt(3 * M_LINK * Tc * Tb * p)
                + Tb * sqrt(45 * N_POS * Tc * ps * (g.eps + 769 * Tb * ps))
                + 4 * ps * Tc * sqrt(Tb))
    ks = extraction(g, T, D, 32, ps, M_LINK, second_r)
    delta = 2 * sqrt(D * T) * (sqrt(g.e1) + sqrt(g.ec)) + 2 * sqrt(T * Nr * P_Z)
    rest = (one_way(g, 11 * T, 7 * D + 1, inverter_units(g)) + selections * ks
            + (2 * sqrt(D * T) + sqrt(Tc))**2 * hn + 2 * Tc * p + bad)
    return (delta + sqrt(rest))**2


def degree_test(t):
    """Lemma 3 of one-call-device-signatures: 64 t columns, t + 19 coefficients."""
    return comb(64 * t, t + 20) / 2**300 * (6 / 2.0**192)**2 * (18 / 2.0**64) * 2.0**300


def given_pairs(g, nu):
    """Theorem A-STD': leaves that open in nu ways, at t = 24."""
    return replace(g, eps=max(g.eps, (nu**44 + 1) * degree_test(24)))


def pair_odds(g):
    """Bounds on the chance of pairs at one, two and three blocks, and of three equal values."""
    n = 24 * g.runs
    lam = 3 * n * n * g.p / 2
    return lam, lam**2 / 3, (lam / 3)**3, n**3 * g.p**2 / 2


def weighted(g, T, D):
    """The bounds for nu = 1, 2, 4 and 8, weighted, with three equal values conceded."""
    *pairs, triple = pair_odds(g)
    return a_std(g, T, D) + triple + sum(
        odds * min(1, a_std(given_pairs(g, nu), T, D)) for odds, nu in zip(pairs, (2, 4, 8)))


def bits(f, target=1.0):
    lo, hi = 0.0, 300.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid) < target else (lo, mid)
    return floor(10 * lo - 1e-6) / 10


def show(name, *values):
    print(f"{name:52}" + "".join(f"{v:9.1f}" for v in values))


def main():
    print("B.10, tweak layout, 2^30 users with 2^64 runs each: forms S and S+")
    forms = [Game(form=f, users=2.0**30, runs=2.0**94) for f in ("S", "S+")]
    show("  the term in e_c alone, classical", *(bits(lambda T: T * g.ec) for g in forms))
    show("  the same, quantum", *(bits(lambda T: 4 * T * T * g.ec) for g in forms))
    show("  the whole bound, classical", *(bits(lambda T: a_ck(g, T, None)) for g in forms))
    show("  the same, quantum", *(bits(lambda T: a_ck(g, T, inf)) for g in forms))
    show("  log2 of the work-independent term, T_c = 266",
         *(log2(a_ck(replace(g, Tc=266), 0, inf)) for g in forms))
    print("log2 of fr under H1 = N_r q_m 2^-(e_r + 1)")
    for runs, qm, er in ((66, 20, 128), (94, 64, 128), (94, 64, 192), (95, 64, 256)):
        show(f"  2^{runs} runs, q_m = 2^{qm}, e_r = {er}", runs + qm - er - 1)
    show("log2 of the birthday term N_r^2 2^22 p, at 2^66, 2^94, 2^95 runs",
         *(2 * runs + 22 - 256 for runs in (66, 94, 95)))

    print(f"\nB.12: {TREE_POS} tree positions, N_pos = {N_POS}, "
          f"S = 2^{log2(S):.1f}, m = 2^{log2(M_LINK):.1f}, "
          f"time factor {1 + (9 * 8300 + 366) / 2**13:.2f}")
    print(f"{'':52}" + "".join(f"{c:>9}" for c in ("classic", "quantum", "D=2^40", "D=2^62", "T=0")))
    base = Game()
    for name, g in (("q = 2^64, omega = 32", base),
                    ("2^66 runs in all, omega = 32", replace(base, runs=2.0**66)),
                    ("q = 2^64, omega = 2", replace(base, omega=2)),
                    ("q = 2^84, omega = 2", replace(base, omega=2, per_key=2.0**84, runs=2.0**115))):
        show("  " + name, *(bits(lambda T: a_std(g, T, D)) for D in DEPTHS),
             log2(a_std(replace(g, Tc=330), 0, inf)))
    show("log2 of the work-independent term, T_c = 2^52, 2^68",
         *(log2(a_std(replace(base, Tc=2.0**c), 0, inf)) for c in (52, 68)))
    print("log2 of the terms of bad at 2^95 runs")
    for name, v in std_bad(base).items():
        if v:
            show("  " + name, log2(v))
    show("log2 of a signer giving up, 34 N_r e^-128", log2(34 * base.runs * exp(-128)))
    show("log2 of equal seeds at 128 bits", log2(base.seeds**2 * 2.0**-129))
    show("log2 of the masses: 36 steps in P and in sigma_0", 2 * log2(36) - 371, log2(36) - 371)
    for runs in (95, 66):
        units = log2(inverter_units(replace(base, runs=2.0**runs, Tc=330)))
        show(f"2^{runs} runs: inverter's units, and the term at c = 128", units, units - 128)

    show("log2 of the products to encode a run: by FFT, without",   # 25 rows of 43 coefficients, 24 strata of 64 points
         log2(25 * 24 * 64 * 6 / 2), log2(25 * 43 * LEAVES))
    print("log2 of a pair among inner chaining values")
    for name, count, runs in (("all 4,682 of a run", 4682, 95), ("the 146 shown", 146, 95),
                              ("all 4,682 of a run", 4682, 66)):
        show(f"  {name}, 2^{runs} runs", 2 * (log2(count) + runs) - 257)
    pair = log2(3 * (24 * 2.0**95)**2 / 2) - 256
    show("  at one block of two opened leaves; with the index first", pair, pair - log2(LEAVES))
    show("log2 of the chance of nu = 2, 4, 8; of a triple", *map(log2, pair_odds(base)))
    show("log2 of the round error at nu = 2, 4, 8", *(log2(given_pairs(base, nu).eps) for nu in (2, 4, 8)))
    show("  q = 2^64, omega = 32, given one pair",
         *(bits(lambda T: a_std(given_pairs(base, 2), T, D)) for D in DEPTHS))
    for name, g in (("q = 2^64, omega = 32", base), ("2^66 runs in all", replace(base, runs=2.0**66)),
                    ("q = 2^64, omega = 2", replace(base, omega=2)),
                    ("q = 2^84, omega = 2", replace(base, omega=2, per_key=2.0**84, runs=2.0**115))):
        show("  weighted, " + name, *(bits(lambda T: weighted(g, T, D)) for D in DEPTHS),
             log2(weighted(replace(g, Tc=330), 0, inf)))
    print("Round errors of the signature, in bits with grinding")
    show("  the degree test at t = 23, 24, 27", *(-log2(degree_test(t)) for t in (23, 24, 27)))
    show("  the last round at t = 22, 23, 24, before grinding", *(6 * t - 18 for t in (22, 23, 24)))
    for bad, grind in ((63, 10), (2, 5), (6, 7), (1, 4)):
        show(f"  {bad} bad challenges, {grind} bits", 128 + grind - log2(bad))
    show("  last round, t = 24; looser count",
         8 - log2(max(7 * 2.0**-128, 2.0**-126 + 3 * 2.0**-192)), 8 - log2(7 * 2.0**-128 + 2.0**-125))


if __name__ == "__main__":
    main()
