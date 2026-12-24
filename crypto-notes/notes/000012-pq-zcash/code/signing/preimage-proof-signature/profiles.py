"""Evaluate Sections 4 and 5 of preimage-proof-signature: other parameter sets,
the terms of Theorem A one at a time, Proposition D and Corollary C."""
from dataclasses import replace
from math import exp, expm1, inf, log1p, log2, pi, sqrt

from bounds import (DEPTHS, Params, bad, bits, classical, lemma_F, one_wayness,
                    power, quantum, sequential)

P1 = Params()
# Round errors, positions and classes are those of sets.out.
PD = Params(n=352, eps=2.0**-192, n_pos=5849, h=115, a_in=1338, w=2.0**21)
P2 = Params(n=392, kappa=320, kappa_c=320, eps=2.0**-259, n_pos=13903, h=187, a_in=1338, w=2.0**21)
PD_TIGHT = replace(PD, eps=2.0**-195)
P2_TIGHT = replace(P2, eps=2.0**-264, n_pos=14196, h=188)
p = P1.p


def row(name, c_bound, q_bound, constant=False):
    cols = [bits(c_bound) if c_bound else ""]
    cols += [bits(lambda T: q_bound(T, min(D, T))) for D in DEPTHS]
    cols += [power(q_bound(0, 0))] if constant else []
    print(f"  {name:36}" + "".join(f"{c:>11}" for c in cols))


def theorem_A(name, s, phase=False):
    row(name, lambda T: classical(s, T), lambda T, D: quantum(s, T, D, phase), True)


def ks(s, T, D):
    cl, a = lemma_F(s, T, D)
    return min(sequential(T + s.Tc, s.eps, s.p), cl + a**2)


def proposition_D(s, T, D):
    delta = 2 * sqrt(D * T) * (sqrt(s.e_c) + sqrt(s.e_z)) + 2 * sqrt(T * s.N_r * s.p)
    spr = (2 * sqrt((D + 1) * T) + sqrt(s.Tc_B + 1))**2 * s.U * 2.0**-248 + s.U**2 * 2.0**-249
    b = bad(s, s.e_c)
    term = (2 * (delta + sqrt(spr + b))**2 + 2 * b + 2 * (T + s.Tc) * (s.e_z + s.N_r * s.p)
            + s.U * exp(-256) + s.U**2 * 2.0**-s.kappa)
    others = (sqrt(quantum(s, T, D)) - delta)**2 - one_wayness(s, T, D)
    return (delta + sqrt(others + term))**2


def growth(T, Tc):
    return Tc**1.5 * expm1(1.5 * log1p(T / Tc))  # (T + Tc)^1.5 - Tc^1.5


def kap(T, D, Tc, eps, cN):
    """Lemma 3 of tower-quantum-theorem."""
    q = (T + Tc) * p
    e, w, omega = sqrt(Tc * eps), Tc * sqrt(q), Tc * q + 2 * sqrt(q * Tc * T)
    u = min(T * sqrt(6 * eps) + 2 / 3 * sqrt(6 * p) * growth(T, Tc),
            sqrt(D * T) * (sqrt(6 * eps) + sqrt(cN * q)))
    return (u + min(sqrt((4 * e + 2 * w) * u) + 3.45 * (e + w),
                    2 * sqrt(e * u) + 4.24 * e + sqrt(omega)))**2


def col(T, D, Tc, p0, e0):
    """Lemma 3C of tower-quantum-theorem."""
    e = sqrt(Tc * (e0 + (T + Tc) * p0))
    u = min(T * sqrt(6 * e0) + 2 / 3 * sqrt(6 * p0) * growth(T, Tc),
            sqrt(D * T * (6 * e0 + 12 * (T + Tc) * p0)))
    return (u + 2.06 * sqrt(e * u) + 4.74 * e)**2


def one_layer(T, D, Tc, eps, m):
    """The best of Theorems 1 to 3 of one-layer-fold-quantum, with D_C = T_C = Tc."""
    Tb, e2 = T + Tc, 2 * eps + 4 * eps**2
    link = 3 * p * (1 + sqrt(6 * Tb * p))**2 * m * Tb
    second = sequential(Tb, 0, p) + (sqrt(e2) * (T + sqrt(Tc)) + sqrt(4 * Tb**3 * p / 3))**2
    third = 6 * Tb * p * (sqrt(D * T) + Tc)**2 + (
        sqrt(e2) * (sqrt(D * T) + sqrt(Tc)) + sqrt(link * D * min(Tb / 2, T)) + sqrt(link) * Tc)**2
    return min(sequential(Tb, eps, p), second, third) + 2 * Tc * p


# The tower at P1, with 2^40 wallet proofs and the caps (c4).
EPS, FOLD_EPS, L_C, L_V = 2.0**-132, 63 * 2.0**-192, 2.0**77, 2.0**77
E1, E2, BLOBS = 2.0**-226, 2.0**-216, 2.0**(64 - 128)
E3 = 2.0**-128 + 2.0**-136 + 2.0**-149.1  # the hypertree's label term


def tweaks(levels):
    return [2.0**24] + [2**25.2] * (levels - 1)


def load(levels):
    return 2.0**40 * (2.0**31 + levels * 2.0**31)


def hypertree(T, D, calls, blobs, e3=E3):
    """Theorem 1 of device-authority-quantum."""
    f = calls * (E1 + 2 * E2 + e3) + blobs + 2.0**-80.7
    return (sqrt(D * T) * (2 * sqrt(E1) + 2 * sqrt(E2) + 2 * sqrt(e3)) + sqrt(f))**2


class Capped(Params):
    """2^66 runs in all. The inverter has time factor 4 and 2^84 more classical units."""
    N_r, c_B = 2.0**66, 4
    Tc_B = property(lambda s: Params.Tc_B.fget(s) + 2.0**84)


SIGNER = Capped(Tc=load(15) + L_V)


def corollary_C(T, D, levels, tree=False):
    Tc, D = load(levels), D + levels
    K = sum(min(kap(T, D, Tc, EPS, 13 * N + 12 * 1024), one_layer(T, D, Tc, EPS, N + 2 * 1024))
            for N in tweaks(levels))
    fold = kap(T, D, Tc + 2**14, FOLD_EPS, 2.0**22) if levels > 1 else 0
    if tree:
        dev = hypertree(T, D, Tc + L_V, BLOBS, e3=2**-127.99)  # the tower's value of e3
    else:
        dev = (2 * sqrt(D * T) * (sqrt(E1) + sqrt(E2))
               + sqrt(quantum(SIGNER, T, D) + (Tc + L_C + L_V) * (E1 + E2)
                      + BLOBS + 4 * 2.0**80 * p))**2
    return K + fold + col(T, D, Tc + L_C, p, p) + dev


def corollary_C_classical(T, levels, burn=False):
    Tb = T + load(levels)
    pairs = (Tb + L_C)**2 * p / 2
    return (levels * (Tb * EPS + pairs) + (levels > 1) * (Tb * FOLD_EPS + pairs)
            + (1 + 182 * burn) * pairs + (1 + 364 * burn) * (Tb + L_C) * p
            + classical(SIGNER, T) + (Tb + L_C + L_V) * (E1 + E2) + BLOBS)


print(f"{'':38}" + "".join(f"{c:>11}" for c in
                           ("classical", "any depth", "D = 2^62", "D = 2^40", "constant")))
print("The terms of Theorem A, one at a time")
s, Np = P1, P1.N * p
row("lucky challenges", lambda T: T * s.eps, lambda T, D: 2 * D * T * s.eps)
row("collisions and links", lambda T: (T + s.Tc)**2 * p / 2,
    lambda T, D: ks(replace(s, eps=0), T, D))
row("honest digests", lambda T: 4 * (T + s.Tc) * Np,
    lambda T, D: ((2 * sqrt(D * T) + sqrt(s.Tc))**2 + 3 * (T + s.Tc)) * Np)
row("mask keys", lambda T: T * s.e_c, lambda T, D: 4 * D * T * s.e_c)
row("one-wayness", lambda T: 2 * s.U * (2 * T + s.Tc_B + 1 + s.U) * p,
    lambda T, D: one_wayness(s, T, D))
row("unopened leaves", None, lambda T, D: 4 * D * T * s.e_z)
row("a signer's input, in advance", lambda T: T * s.N_r * p, lambda T, D: 4 * T * s.N_r * p)

print("Theorem A")
theorem_A("P1", P1)
row("P1, at 1/2", lambda T: 2 * classical(P1, T), lambda T, D: 2 * quantum(P1, T, D))
theorem_A("P1, t = 24", replace(P1, n_pos=5568, h=103))
theorem_A("P1, t = 26", replace(P1, n_pos=6028, h=107))
theorem_A("P1, tighter", replace(P1, eps=2.0**-132, n_pos=5568, h=103))
theorem_A("P1, 2^40 keys", replace(P1, U=2.0**40))
theorem_A("P1, Tc = 2^102", replace(P1, Tc=2.0**102))
theorem_A("P1, Tc = 2^107", replace(P1, Tc=2.0**107))
theorem_A("P1, Tc = 2^118", replace(P1, Tc=2.0**118))
row("P1, Proposition D", None, lambda T, D: proposition_D(P1, T, D), True)
theorem_A("PD", PD)
theorem_A("PD, tighter", PD_TIGHT)
theorem_A("PD with 256-bit digests", replace(PD, n=256))
theorem_A("P2", P2)
theorem_A("P2, tighter", P2_TIGHT)
theorem_A("P2 with a 256-bit spend key", replace(P2, kappa=256))
for name, wide in (("PD", PD), ("PD, tighter", PD_TIGHT), ("P2", P2), ("P2, tighter", P2_TIGHT)):
    theorem_A(f"{name}, phase queries", wide, phase=True)
for name, wide, D in (("PD", PD, 2.0**62), ("P2", P2, inf)):
    theorem_A(f"{name}, under H0", replace(wide, e_r=inf))
    T = 2.0**float(bits(lambda T: quantum(wide, T, D)))
    print(f"    inverter at T = 2^{log2(T):.1f}: 2^{log2(wide.c_B * T):.1f} quantum units, "
          f"2^{log2(wide.Tc_B):.1f} classical, 2^{log2(min(7 * min(D, T) + 1, wide.c_B * T)):.1f} rounds")

print("The hypertree")
for name, calls, blobs in (("Theorem 1, load A", 2.0**52, 2.0**-84),
                           ("Theorem 1, load D", 2**119.3, 2.0**-34)):
    row(name, lambda T: (T + calls) * E3, lambda T, D: hypertree(T, D, calls, blobs), True)

print("Corollary C, with every delta_l = 0")
for k in (1, 15):
    row(f"L = {k - 1}", lambda T: corollary_C_classical(T, k), lambda T, D: corollary_C(T, D, k), True)
    row("  burning", lambda T: corollary_C_classical(T, k, True),
        lambda T, D: corollary_C(T, D, k) + col(T, D + k, load(k) + L_C, 182 * p, 364 * p))
    row("  with the hypertree", None, lambda T, D: corollary_C(T, D, k, True))

print("The sum K through 15 levels, by Lemma 3 of the tower")
for name, extra in (("signing as a service", 0), ("signers inside the attacker", 2.0**(66 + 17))):
    row(name, None, lambda T, D: sum(kap(T, D + 14, load(15) + extra, EPS, 13 * N + 12 * 1024)
                                     for N in tweaks(15)))

print("Generic search, log2 of the XOR queries (to the nearest tenth)")
for name, e in (("a lucky challenge", P1.eps), ("one of the spend keys", 2 * P1.U * p)):
    costs = [1 / e] + [max(pi / 2 / sqrt(e), 2.4 / (e * D)) for D in DEPTHS]
    print(f"  {name:36}" + "".join(f"{log2(c):11.1f}" for c in costs))
