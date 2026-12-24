"""Error bounds of the many-key KEM: the terms of Lemma (no miss) in Appendix B.5.

Part (a) of the lemma is a sum of three terms, for decoding and for the two rankings,
and part (b) is the bound on two encryptions that share u. Logarithms are natural inside the
script and to base 2 in the output.
"""
import sys
from fractions import Fraction
from math import comb, cosh, exp, log
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "shared"))
from lattice_size import lwe_block  # noqa: E402

Q = 3329
LN2 = log(2)


def centered(x):
    return (x + Q // 2) % Q - Q // 2


def compress(x, b):
    return ((x << (b + 1)) + Q) // (2 * Q) % (1 << b)


def decompress(y, b):
    return (Q * y + (1 << (b - 1))) >> b


def law(values):
    """The law of a list of equally likely integers, as {value: Fraction}."""
    out = {}
    for v in values:
        out[v] = out.get(v, 0) + Fraction(1, len(values))
    return out


def symmetric_cover(p):
    """The least symmetric measure above p: its mass, and the measure scaled to mass 1."""
    top = {a: max(p.get(a, 0), p.get(-a, 0)) for v in p for a in (v, -v)}
    mass = sum(top.values())
    return mass, {a: w / mass for a, w in top.items()}


def add(p, r):
    out = {}
    for a, x in p.items():
        for b, y in r.items():
            out[a + b] = out.get(a + b, 0) + x * y
    return out


def is_proxy(p, c):
    """True if the symmetric law p has E exp(tX) <= exp(c t^2 / 2) for all t.

    It is enough that E X^(2k) <= c^k (2k-1)!! for all k. Once 2k+1 >= B^2/c,
    for B the largest value, the right side grows faster than the left.
    """
    big, k, odd = max(p), 1, 1
    while True:
        odd *= 2 * k - 1
        if sum(w * a ** (2 * k) for a, w in p.items()) > c ** k * odd:
            return False
        if (2 * k + 1) * c >= big * big:
            return True
        k += 1


def variance(p):
    return sum(w * a * a for a, w in p.items())


def log_mgf(p, f):
    return log(sum(float(w) * exp(f(a)) for a, w in p.items()))


CBD = {-2: Fraction(1, 16), -1: Fraction(4, 16), 0: Fraction(6, 16),
       1: Fraction(4, 16), 2: Fraction(1, 16)}
W8 = [decompress(k, 3) for k in range(8)]

# Rounding errors on a uniform residue: of u, of v when decoding, of v when scoring.
mass_u, DU = symmetric_cover(law([centered(decompress(compress(x, 10), 10) - x) for x in range(Q)]))
PAIRS = [(x, (16 * x + beta + 1657) // Q % 16) for x in range(Q) for beta in range(16)]
mass_d, DV = symmetric_cover(law([centered(x - decompress(k, 4)) for x, k in PAIRS]))
mass_s, DS = symmetric_cover(law([centered(2 * x - W8[k % 8]) for x, k in PAIRS]))
E1U = add(CBD, DU)
c_u, c_s = variance(DU), variance(DS)
assert is_proxy(CBD, 1) and is_proxy(DU, c_u) and is_proxy(DS, c_s)
c_u, c_s = float(c_u), float(c_s)
mass_u, mass_d, mass_s = map(float, (mass_u, mass_d, mass_s))
print(f"rounding of u: mass {mass_u:.6f}, variance {c_u:.4f}")
print(f"rounding of v, scored: mass {mass_s:.6f}, variance {c_s:.1f}, largest {max(DS)}")
print(f"rounding of v, decoded: mass {mass_d:.6f}, largest {max(DV)}")


# Part (a): two wrong bits -------------------------------------------------------
THRESHOLD = 832


def cycle(p, lam, length):
    """ln of a bound on E prod_k cosh^4(lam (x_k +- x_{k+1}) / 2) round a cycle, for any signs."""
    xs = sorted(p)
    root = np.sqrt([float(p[x]) for x in xs])
    kernel = np.array([[cosh(lam * (a + b) / 2) ** 4 for b in xs] for a in xs])
    eig = np.abs(np.linalg.eigvalsh(root[:, None] * kernel * root[None, :]))
    top = eig.max()
    return length * log(top) + log(((eig / top) ** length).sum())


def pair(lam, length):
    """ln Pr[two given noise coefficients both reach the threshold, with given signs]."""
    cycles = 4 * 256 // length
    single = log_mgf(CBD, lambda a: lam * a) + log(mass_d) + log_mgf(DV, lambda a: lam * a)
    return (-2 * lam * THRESHOLD + 2 * single + 1024 * log(mass_u)
            + cycles * (cycle(CBD, lam, length) + cycle(E1U, lam, length)))


def best(f, grid):
    return min(f(x) for x in grid)


terms = []
for j in range(8):  # the distance between the two positions is 2^j times an odd number
    length, pairs = 256 >> j, 128 * (128 >> j)
    terms.append(log(4 * pairs) + best(lambda lam: pair(lam, length), np.linspace(0.1, 0.3, 201)))
decode = np.logaddexp.reduce(terms)
one = best(lambda lam: (-lam * THRESHOLD + log_mgf(CBD, lambda a: lam * a) + log(mass_d)
                        + log_mgf(DV, lambda a: lam * a) + 1024 * log(mass_u)
                        + 1024 * log_mgf(CBD, lambda a: 4 * log(cosh(lam * a / 2)))
                        + 1024 * log_mgf(E1U, lambda a: 4 * log(cosh(lam * a / 2)))),
           np.linspace(0.1, 0.4, 301)) + log(512)
print(f"one wrong bit (what the KEM would lose without the code): 2^{one / LN2:.1f}")
print(f"two wrong bits, delta_2: 2^{decode / LN2:.1f}")


# Part (a): the two rankings -----------------------------------------------------------
def wrong_key(lam):
    """ln of the largest, over offsets c, of the mean of exp(-lam E^2) over the eight pads."""
    c = np.arange(Q)[:, None] - np.array(W8)[None, :]
    e = (c + Q // 2) % Q - Q // 2
    return log(np.exp(-lam * e.astype(float) ** 2).mean(axis=1).max())


def spectrum_tail(n, L):
    """ln Pr[some eigenvalue of the Gram matrix for n scored coefficients exceeds L]."""
    polys = 1024 // n

    def f(phi):
        return (-phi * (L - 1) - polys * (log(1 - n * phi) + log(1 - n * phi * (1 + c_u))))
    return log(n // 2) + 1024 * log(mass_u) + best(f, np.linspace(0, 1, 2001)[1:-1] / (n * (1 + c_u)))


def right_key(n, L, theta):
    """ln E[exp(theta S); all eigenvalues at most L] for the right key's score S."""
    x0 = 2 * theta * c_s
    slope = (log(1 - x0) - log(1 - x0 - 8 * theta * L)) / L
    half = n // 2
    return (n * log(mass_s) + 1024 * log(mass_u) + half * (slope - log(1 - x0))
            + 1024 * (log_mgf(CBD, lambda a: half * slope * a * a)
                      + log_mgf(E1U, lambda a: half * slope * a * a)))


def stage(n, rivals, ways):
    """ln Pr[rivals wrong keys score at most the right key's score], and the L and theta used."""
    out = []
    for L in range(10000, 120000, 500):
        tail = spectrum_tail(n, L)
        for share in np.linspace(0.5, 0.98, 25):
            theta = share / (2 * c_s + 8 * L)
            main = log(ways) + rivals * n * wrong_key(theta / rivals) + right_key(n, L, theta)
            out.append((np.logaddexp(tail, main), L, theta))
    return min(out)


for g in (64, 512, 4096):
    a, L1, t1 = stage(64, 4, comb(g - 1, 4))
    b, L2, t2 = stage(256, 1, g - 1)
    total = np.logaddexp.reduce([a, b, decode])
    print(f"g = {g}: first ranking 2^{a / LN2:.1f} (L = {L1}, theta = {t1:.3g}), "
          f"second ranking 2^{b / LN2:.1f} (L = {L2}, theta = {t2:.3g}), "
          f"delta = 2^{total / LN2:.1f}")


# Part (b): two encryptions give the same u ----------------------------------------
coll = np.logaddexp.reduce([
    log(comb(128, k)) + 8 * k * log(3 / 8)
    + min(0, 1024 * log(7) - (1024 - 8 * k) * log(Q)) for k in range(129)])
print(f"two encryptions share u: 2^{coll / LN2:.1f}; square root 2^{coll / LN2 / 2:.1f}")

# What the private offset removes: with plain rounding, one residue class modulo 8 has
# 417 preimages and the others 416. The best test counts that class among 256 values.
p0, p1 = Fraction(1, 8), Fraction(417, Q)
gap = sum(comb(256, n) * abs(p0 ** n * (1 - p0) ** (256 - n) - p1 ** n * (1 - p1) ** (256 - n))
          for n in range(257)) / 2
print(f"plain rounding of v: an address holder tells a payment from a filler with advantage {float(gap):.4f}")

# Block sizes ------------------------------------------------------------
print(f"block size, one key (4 ring samples): {lwe_block(1024, 1024, Q, 1.0)}")
print(f"block size, the payer's randomness (5 ring samples, before rounding): "
      f"{lwe_block(1024, 1280, Q, 1.0)}")

# What the factor 2 n_K n_1 of Proposition (privacy) leaves of the core-SVP cost 2^(0.292 b).
core = 0.292 * lwe_block(1024, 1280, Q, 1.0)
for n in (40, 64):
    print(f"g = 512, 2^{n} wallets and 2^{n} payments to one key: "
          f"{core:.1f} bits less the factor 2 n_K n_1 leave {core - (1 + 9 + 2 * n):.1f}")
