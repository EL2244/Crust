#!/usr/bin/env python3
"""Proximity certificates and round errors for every set of proof parameters in the registry, in exact arithmetic.

For each code level (n, D) it picks a threshold A, finds integers (m, B, H) that certify correlated agreement at A,
and evaluates the round errors of Theorem 1 of the proof system. With --lean it prints the Lean file that checks them.
"""
import sys
from fractions import Fraction as Fr
from math import isqrt, log2

Q = 2**192
TARGET = 132
# key, name, nb, n_fin, code levels (k, d, t, g); all shapes have one ordinary lane
SHAPES = [
    ("walletS2", "wallet, 2 inputs, scale S", 11, 484, [(6, 12, 49, 17), (4, 13, 26, 18)]),
    ("walletS4", "wallet, 4 inputs, scale S", 12, 616, [(6, 13, 44, 18), (4, 13, 27, 18)]),
    ("walletS8", "wallet, 8 inputs, scale S", 12, 424, [(6, 15, 35, 21), (5, 13, 25, 21)]),
    ("walletL2", "wallet, 2 inputs, scale L", 11, 504, [(6, 12, 49, 19), (4, 13, 26, 19)]),
    ("walletL4", "wallet, 4 inputs, scale L", 12, 324, [(6, 13, 44, 20), (5, 13, 24, 22)]),
    ("walletL8", "wallet, 8 inputs, scale L", 12, 472, [(6, 15, 36, 19), (5, 13, 26, 18)]),
    ("small", "small merge and wrap", 12, 404, [(6, 13, 46, 21), (5, 13, 25, 20)]),
    ("large", "large merge", 15, 392, [(6, 12, 107, 19), (4, 12, 46, 20), (4, 12, 28, 18)]),
    ("terminal", "terminal wrap", 11, 416, [(6, 14, 35, 20), (4, 13, 25, 21)]),
    ("third", "third wrap", 11, 416, [(6, 16, 28, 19), (4, 15, 21, 20)]),
    ("thirdTerminal", "terminal wrap after it", 11, 312, [(6, 17, 23, 27), (4, 17, 17, 24)]),
    ("tileShard", "tile certificate, shard", 15, 260, [(6, 12, 96, 18), (4, 11, 51, 18), (4, 10, 34, 15)]),
    ("tileMerge", "tile certificate, merge", 15, 480, [(6, 12, 118, 18), (4, 11, 58, 18), (4, 10, 38, 15)]),
    ("tileWrap", "tile certificate, wrap", 12, 440, [(6, 15, 35, 24), (5, 15, 22, 22)]),
    ("tileTerminal", "tile certificate, terminal wrap", 11, 400, [(6, 14, 36, 19), (4, 14, 23, 21)]),
]
MULTIPLICITIES = (16, 32, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096)


def bits(x):
    s = x.numerator.bit_length() - x.denominator.bit_length()
    return -(s + log2(x / Fr(2) ** s))


def counts(n, D, A, m, B):
    """Unknowns and equations of the interpolation step, each as (coefficient of H + 1, constant)."""
    c = m * A
    return ((B + 1) * c - D * B * (B + 1) // 2, c * B * (B + 1) // 2 - D * B * (B + 1) * (2 * B + 1) // 6,
            n * m * (m + 1) // 2, n * (m - 1) * m * (m + 1) // 6)


def valid(n, D, A, m, B, H):
    s0, s1, e0, e1 = counts(n, D, A, m, B)
    return D * B <= m * A and H >= max(B, m) and (H + 1) * s0 - s1 > (H + 1) * e0 - e1


def exceptions(n, D, A, B, H):
    return (H * ((A - D) * 2 * B + (n - D) * (1 + 4 * D * B)) + B * ((A - D) * (n - D) + n - D)) // (A - D)


def certificate(n, D, A):
    """The certificate with the fewest exceptions among multiplicities from the least feasible one upward."""
    def feasible(m):
        s0, _, e0, _ = counts(n, D, A, m, (m * A - 1) // D)
        return s0 > e0
    hi = 1
    while not feasible(hi):
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if feasible(mid) else (mid, hi)
    found = []
    for percent in range(100, 260, 4):
        m = hi * percent // 100
        B = (m * A - 1) // D
        s0, s1, e0, e1 = counts(n, D, A, m, B)
        if s0 > e0:
            H = max(B, m, (s1 - e1) // (s0 - e0))
            assert valid(n, D, A, m, B, H)
            found.append((exceptions(n, D, A, B, H), m, B, H))
    return min(found)


def threshold(n, D, M):
    x = n * D * (2 * M + 1) ** 2
    r = isqrt(x)
    return -(-(r + (r * r < x)) // (2 * M))


def rounds(nb, nfin, levels, Ms):
    logs, m = [], nb + 8
    for k, *_ in levels:
        m -= k
        logs.append(m)
    code = []
    for (k, d, t, g), m, M in zip(levels, logs, Ms):
        n, D = t << d, (nfin << m - logs[-1]) - 1
        A = threshold(n, D, M)
        code.append((n, D, A, n * (A - D) // (A * A - n * D), certificate(n, D, A)))
    L0 = code[0][3]
    err = {"rho": Fr(3 * 2 ** (nb + 2) * L0, Q), "z": Fr(126 * L0, Q), "alpha": Fr(8 * L0, Q), "sigma": Fr(2**31 * L0, Q)}
    for l, ((n, D, A, L, cert), (k, d, t, g)) in enumerate(zip(code, levels)):
        after = code[l + 1][3] if l + 1 < len(code) else 1
        err[f"fold{l}"] = Fr(cert[0], Q - 1) + Fr(2 * L, Q)
        if l:
            err[f"zeta{l}"] = Fr(L * (L - 1) // 2 << logs[l - 1], Q)
        err[f"query{l}"] = (Fr(A - 1, n) ** t + Fr((t + 1) * after, Q)) / 2**g
    return err, code


def best(nb, nfin, levels):
    Ms = [256] * len(levels)
    for l in reversed(range(len(levels))):
        def worst(M):
            err = rounds(nb, nfin, levels, Ms[:l] + [M] + Ms[l + 1:])[0]
            return max(e for name, e in err.items() if name.endswith(str(l)) or (l == 0 and name == "sigma"))
        Ms[l] = min(MULTIPLICITIES, key=worst)
    return rounds(nb, nfin, levels, Ms)


lean = "--lean" in sys.argv
if lean:
    print("import BenchmarkShapeBudgets\n/-! Round errors of at most 2^-132 for every set of proof parameters in the registry design.\n"
          "Written by code/systems/registry-specification/certificates.py. -/\nnamespace CorrAgreeCount.Registry")
for key, name, nb, nfin, levels in SHAPES:
    err, code = best(nb, nfin, levels)
    assert max(err.values()) <= Fr(1, 2**TARGET), name
    if lean:
        rows = ", ".join("⟨%d,%d,%d,%d,%d,%d,%d,%d⟩" % (*lv, c[2], *c[4][1:]) for lv, c in zip(levels, code))
        print(f"/-- {name} -/\ntheorem {key} : ShapeOK {TARGET} {nb} 1 {nfin} [{rows}] := by decide +kernel")
        if key == "walletS2":
            print(f"/-- one more bit fails -/\nexample : ¬ ShapeOK {TARGET + 1} {nb} 1 {nfin} [{rows}] := by decide +kernel")
        continue
    print(f"{name}: nb {nb}, n_fin {nfin}, weakest round {bits(max(err.values())):.2f} bits")
    for lv, (n, D, A, L, (E, m, B, H)) in zip(levels, code):
        print(f"  level {lv}: n {n}, D {D}, A {A}, list {L}, certificate (m, B, H) = ({m}, {B}, {H}), exceptions {E}")
    print("  " + ", ".join(f"{k} {bits(e):.2f}" for k, e in err.items()))
if lean:
    for key, *_ in SHAPES:
        print(f"#print axioms {key}")
    print("end CorrAgreeCount.Registry")
