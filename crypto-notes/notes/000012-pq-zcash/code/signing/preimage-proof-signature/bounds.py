"""Evaluate Theorem A, Lemma Ph, Lemma O and Proposition B of preimage-proof-signature.

"Bits" is log2 of the T at which a bound reaches 1, rounded down.
The "constant term" is the bound at T = 0, with its log2 rounded up.
One-wayness is taken at its generic value (Lemma O(ii)), on the inverter's budget,
or with via_prf from Lemma O(i).
"""
from dataclasses import dataclass, replace
from math import ceil, exp, floor, inf, log2, pi, sqrt


@dataclass(frozen=True)
class Params:
    n: int = 256              # digest bits
    kappa: int = 256          # bits of ask
    kappa_c: int = 256        # bits of cn (kappa')
    eps: float = 2.0**-130    # round error
    n_pos: float = 5339       # positions
    h: int = 102              # classes of positions
    U: float = 2.0**30        # keys
    q: float = 2.0**64        # runs per key
    q_m: float = 2.0**64      # runs per key and message
    B: float = 2.0**10        # builds per key
    B_kinds: float = 2.0**10  # kinds of build (B')
    e_r: float = 256          # min-entropy of rnd; inf under the build rule
    Tc: float = 2.0**52       # classical queries
    a_in: int = 826           # input bits of a query
    g_u: float = 2.0**13      # gates per unit of time
    w: float = 2.0**17        # units allowed for simulating a run
    via_prf: bool = False     # bound one-wayness by Lemma O(i)

    p = property(lambda s: 2.0**-s.n)
    N_r = property(lambda s: s.U * s.q)
    N = property(lambda s: s.U * s.q * s.B_kinds)
    mu = property(lambda s: s.n_pos * s.N**2 * s.p / 2)
    e_c = property(lambda s: (2.0**(-s.kappa_c / 2) + sqrt(s.U * s.B * s.p))**2)
    e_z = property(lambda s: s.N_r * 2.0**-min(512, s.n + 128))
    c_B = property(lambda s: 1 + (9 * s.a_in + s.n + 110) / s.g_u)
    Tc_B = property(lambda s: 2 * s.Tc + s.w * (s.N_r + s.n_pos) + 2**10 * s.U * s.B + 2**22)


def bad(s, e_c):
    # d_Q and 40 N_r exp(-2^51) are too small for a float.
    fr = s.N_r * s.q_m * 2.0**-(s.e_r + 1)
    return (fr + s.Tc * (e_c + s.e_z + s.N_r * s.p) + (s.U * s.B)**2 * s.p
            + s.N_r * s.q_m * s.p / 2
            + s.N_r**2 * (s.n_pos * 2.0**-512 + s.h * s.p * 2.0**-115) + exp(-256))


def sequential(T, eps, p, phase=False):
    """Theorem 1 of one-layer-fold-quantum; at eps = 0, its bound on collisions."""
    d = eps + T * p
    # (d^1.5 - eps^1.5) / p, written so that nothing cancels
    rise = T * (d + sqrt(d * eps) + eps) / (sqrt(d) + sqrt(eps))
    if phase:
        return 20 / 9 * rise**2
    return ((1 + d) * 2 * sqrt(2) / 3 * rise + sqrt(T * d / (1 - d)))**2 if d < 1 else inf


def lemma_F(s, T, D, phase=False, first_r=False):
    """Return (cl, a)."""
    Tc, Tb = s.Tc, T + s.Tc
    e2 = 2 * s.eps + 4 * s.eps**2
    e2_A = 4 * s.eps + s.eps**2 if phase else e2
    eps, p = (5 / 3 * s.eps, 5 / 3 * s.p) if phase else (s.eps, s.p)
    cl = min(sequential(Tb, 0, s.p, phase), 6 * Tb * p * (sqrt(D * T) + sqrt(Tc))**2)
    r = Tc * sqrt(3 * p * Tb)
    if not first_r:
        r = min(r, sqrt(3 * s.n_pos * Tc * Tb * p)
                + Tb * sqrt(45 * s.n_pos * Tc * p * (eps + Tb * p)))
    link = 3 * p * (1 + sqrt(6 * Tb * p))**2 * (s.n_pos + 2 * s.h)
    a = sqrt(e2 * Tc) + min(
        T * sqrt(e2_A) + sqrt(4 * p / 3) * Tb**1.5,
        T * sqrt(e2_A) + T * sqrt(3 * p * Tb) + r,
        sqrt(e2_A * D * T) + sqrt(link * D * Tb * min(Tb / 2, T)) + r)
    return cl, a


def lemma_O_i(s, T, D, Tc):
    """Lemma O(i), with PRF at its random-oracle bound (K3a) plus a fixed function's bias."""
    e = 2.0**-s.kappa
    prf = 2 * sqrt(D * T * e) + Tc * e + sqrt(e / (2 * pi))
    return s.U * (2 * prf + e)


def one_wayness(s, T, D, phase=False):
    D = min(D, T)
    k = 2 if phase else 1  # the inverter answers a phase query with two queries
    T_B = k * s.c_B * T
    D_B = min(7 * k * D + 1, T_B)
    if s.via_prf:
        return lemma_O_i(s, T_B, D_B, s.Tc_B)
    e_o = 2 * s.U * 2.0**-s.kappa
    return (2 * sqrt(D_B * T_B * e_o) + sqrt((s.Tc_B + 1) * e_o + 2 * s.U**2 * 2.0**-s.kappa))**2


def quantum(s, T, D=inf, phase=False, original=False):
    """Theorem A(b), or Proposition B(i) for the original prover."""
    D = min(D, T)
    Tc, Tb, p = s.Tc, T + s.Tc, s.p
    cl, a = lemma_F(s, T, D, phase, first_r=original)
    e_c, P, extra = s.e_c, p * (1 + s.h * 2.0**-57)**2, 0
    if original:
        X = Tb + s.N_r
        mu0 = 6 * p * (sqrt(D * T * X) + sqrt(Tc * X + s.N_r * Tb))**2
        ks = cl + mu0 + (a + sqrt(3 * p * s.N_r * Tb * mu0))**2
        e_c, P = (sqrt(e_c) + sqrt(s.U * p))**2, 4 * P
        extra = ((s.U * s.B)**2 + s.N_r**2 + 2 * s.N_r) * p
    else:
        ks = min(sequential(Tb, s.eps, p, phase), cl + a**2)
    delta = 2 * sqrt(D * T) * (sqrt(e_c) + sqrt(s.e_z)) + 2 * sqrt(T * s.N_r * P)
    rest = (one_wayness(s, T, D, phase) + exp(min(s.mu, 500)) * ks
            + (2 * sqrt(D * T) + sqrt(Tc))**2 * s.N * p + 3 * Tb * s.N * p + 2 * Tc * p
            + bad(s, e_c) + extra)
    return (delta + sqrt(rest))**2


def classical(s, T, level=None, original=False):
    """The classical bound. With a level c, one-wayness is time / 2^c."""
    Tb, p, time = T + s.Tc, s.p, 2 * T + s.Tc_B
    ow = time * 2.0**-level if level else (2 * s.U * (time + 1) + 2 * s.U**2) * 2.0**-s.kappa
    if s.via_prf:
        ow = lemma_O_i(s, 0, 0, time)
    e_c, extra = s.e_c, 0
    if original:
        e_c = (sqrt(e_c) + sqrt(s.U * p))**2
        extra = ((s.U * s.B)**2 + s.N_r**2 + 2 * s.N_r + Tb * s.N_r) * p
    return (ow + exp(min(s.mu, 500)) * (Tb * s.eps + Tb**2 * p / 2) + 4 * Tb * s.N * p
            + T * (e_c + s.e_z + s.N_r * p) + bad(s, e_c) + extra)


def bits(bound, at=1.0):
    if bound(1.0) >= at:
        return "vacuous"
    lo, hi = 0.0, 250.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < at else (lo, mid)
    return f"{floor(lo * 10) / 10:.1f}"


def power(x):
    return f"2^{ceil(log2(x) * 10) / 10:.1f}"


DEPTHS = (inf, 2.0**62, 2.0**40)


def row(name, s, phase=False, original=False):
    cols = [bits(lambda T: classical(s, T, original=original))]
    cols += [bits(lambda T: quantum(s, T, D, phase, original)) for D in DEPTHS]
    cols += [power(quantum(s, 0, inf, phase, original))]
    print(f"{name:34}" + "".join(f"{c:>11}" for c in cols))


if __name__ == "__main__":
    s = Params()
    print(f"{'':34}" + "".join(f"{c:>11}" for c in
                               ("classical", "any depth", "D = 2^62", "D = 2^40", "constant")))
    row("Theorem A", s)
    row("  one verification (Tc = 258)", replace(s, Tc=258))
    row("  Tc = 2^102", replace(s, Tc=2.0**102))
    row("  N = 2^118 names", replace(s, B_kinds=2.0**24))
    row("  e_r = 234", replace(s, e_r=234))
    row("  e_r = 157", replace(s, e_r=157))
    row("  phase queries", s, phase=True)
    row("  OW from Lemma O(i)", replace(s, via_prf=True))
    row("  the same, phase queries", replace(s, via_prf=True), phase=True)
    for c in (52, 77, 77.3, 80, 82, 85, 86):
        row(f"Proposition B, Tc = 2^{c}", replace(s, Tc=2.0**c), original=True)

    print("Proposition B reaches 1/2, Tc = 2^77:",
          bits(lambda T: quantum(replace(s, Tc=2.0**77), T, original=True), at=0.5))
    print(f"\nmu = {power(s.mu)}; c_B = {s.c_B:.3f}; log2 Tc_B = {log2(s.Tc_B):.1f}; "
          f"table of {power(s.N_r * s.n_pos)} points")
    print("c_B at P2, PD:", *(f"{replace(s, n=n, a_in=1338).c_B:.3f}" for n in (392, 352)))
    print("Generic one-wayness, bits:", *(bits(lambda T: one_wayness(s, T, D)) for D in DEPTHS),
          f"; constant term 2^{log2(one_wayness(s, 0, inf)):.1f}")
    for c in (128, 132):
        print(f"Classical bits with one-wayness at time / 2^{c}:",
              bits(lambda T: classical(s, T, level=c)))
    print("Generic one-wayness at T = 2^64.4:", power(one_wayness(s, 2.0**64.4, inf)))

    for S in (1, s.Tc_B):
        one_key = sqrt(S * 2.0**-s.kappa / (2 * pi))
        print(f"Advice of 2^{log2(S):.0f} bits: Lemma O(i) gives at best "
              f"{power(2 * s.U * one_key)}, and (i') {power(5 * sqrt(s.U) * one_key)}")
