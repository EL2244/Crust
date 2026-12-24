"""Evaluate the terms of the cell design's privacy bound (section 7 of the page)."""

from contextlib import redirect_stdout
from io import StringIO
from math import log2, sqrt
from pathlib import Path
from runpy import run_path

p = 2.0**-256
n = q_m = 2.0**40
U, B, q, l = 2.0**30, 2.0**46, 2.0**74, 2.0**76
P_N = P_d = 2.0**81
P_i = 2.0**46
spr = spk = spn = 2.0**-248  # for a random compression function

# Constants taken from other pages.
sigma = 2.0**-249  # cell-labeled-kem, section 2
delta_L34, n_star = 2.0**-278.6, 2.0**70  # delivery-kem-quantum, section 5
delta_MK, n_K = 2.0**-174.8, 8 * U  # FIPS 203; eight keys per account
b_L34, b_MK = 624, 877  # block sizes: cell-design; cell-labeled-kem, section 2

# The transfer bounds' script, for its bound on spend authority.
CODE = Path(__file__).resolve().parents[2]
with redirect_stdout(StringIO()):
    transfer = run_path(str(CODE / "systems/cell-transfer-bounds/bits.py"))
# The theft game's attacker also runs the hosts, so its honest work is l = 2^36 calls per cell.
authority = transfer["bound"]("authority", L=12, P=dict(transfer["P1"], honest=36))  # of (T, D)


def bits(f):
    """log2 of the T at which the increasing bound f reaches 1."""
    lo, hi = 0.0, 300.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid) < 1 else (lo, mid)
    return lo


def loads(n):
    """Keys per oracle input in K(3n), K(2n), K(5n + U), K(n) and e_coin."""
    return [3 * n, 2 * n, 5 * n + U, n, n]


def guess(T, D, n=n, p=p):
    return 2 * sum(2 * sqrt(min(D, T) * T * nu * p) for nu in loads(n))


def col(T, p=p):
    """Lemma 3C of tower-quantum-theorem: T quantum and l classical queries."""
    u = min(2 / 3 * sqrt(6 * p) * ((T + l) ** 1.5 - l**1.5), T * sqrt(12 * (T + l) * p))
    e = sqrt(l * (T + l) * p)
    return (u + 2.06 * sqrt(e * u) + 4.74 * e) ** 2


def salt(T, D, nu=1, ps=2.0**-128):
    """At most nu versions of one transaction are cut at one anchor."""
    return 2 * (2 * sqrt(min(D, T) * T * nu * ps) + 2 * sqrt(T * n * ps))


def enr(T, U_e):
    return 2 * (T + n) * (U_e * 2.0**-128 + 15 * n * p)


def enr_quantum(T, U_e, pi=2.0**-128):
    return 16 * (T + 1) ** 2 * U_e * pi


def lwe(T, b, quantum=False):
    """A Module-LWE advantage, modelled as T over the core-SVP cost at block size b."""
    return T / 2.0 ** ((0.265 if quantum else 0.292) * b)


def width(f):
    """The least number of bits w at which f(2^-w) is below 1."""
    return next(w for w in range(128, 600) if f(2.0**-w) < 1)


def row(name, classical, quantum):
    c, q = (f"{bits(f):.2f}" if f else "" for f in (classical, quantum))
    print(f"{name:44}{c:>10}{q:>10}".rstrip())


print(f"{'log2 queries at which a term reaches 1':44}{'classical':>10}{'quantum':>10}")
row("guessing keys (the parts in T)", lambda T: 2 * T * sum(loads(n)) * p, lambda T: guess(T, T))
row("  n = 2^48", None, lambda T: guess(T, T, 2.0**48))
row("  D = 2^40", None, lambda T: guess(T, 2.0**40))
row("  D = 2^62", None, lambda T: guess(T, 2.0**62))
row("  e_coin alone", lambda T: 2 * T * n * p, lambda T: 4 * T * sqrt(n * p))
row("salt s, at T1 = T and nu = 1", lambda T: 2 * T * 2.0**-128, lambda T: salt(T, T))
row("  D = 2^40", None, lambda T: salt(T, 2.0**40))
row("  nu = n", lambda T: 2 * T * n * 2.0**-128, lambda T: salt(T, T, n))
row("four collision terms", lambda T: 2 * (T + l) ** 2 * p, lambda T: 4 * col(T))
row(
    "forged spends and five collisions, at 1/2",
    lambda T: 2 * (authority(T, None) + 5 * (T + l) ** 2 * p / 2),
    lambda T: 2 * (authority(T, T) + 5 * col(T)),
)
row("wrapped ML-KEM, pairs", lambda T: 4 * T**2 * sigma, lambda T: 4 * T**3 * sigma)
row("wrapped ML-KEM, failures", lambda T: 4 * n_K * T * delta_MK, lambda T: 8 * n_K * T**2 * delta_MK)
row("L34, failures", lambda T: 2 * n_star * T * delta_L34, lambda T: 8 * n_star * T**2 * delta_L34)
for name, U_e in [("U_s = 1", 15), ("U_s = 64", 15 * 64), ("U_e = U", U)]:
    row("enrollment, " + name, lambda T: enr(T, U_e), lambda T: enr_quantum(T, U_e))
# The sender's Module-LWE term at D = T, with at most n1 payments to one key: Theorem 1 of
# lwe-diversified-addresses, Lemma M' of cell-labeled-kem, Theorems QD and QM of delivery-kem-quantum.
for name, n1 in [("n1 = n", n), ("n1 = 1", 1)]:
    S = 1.09 * n * n1
    row(
        "L34, Module-LWE, " + name,
        lambda T: 4 * S * lwe(T, b_L34),
        lambda T: 2 * S * lwe(T, b_L34, True) + 4 * sqrt(T * S * lwe(T, b_L34, True)),
    )
row(
    "wrapped ML-KEM, Module-LWE, n1 = n",
    lambda T: 48 * n_K * n * lwe(T, b_MK),
    lambda T: 2 * n_K * n * lwe(T, b_MK, True) + 4 * sqrt(3 * T * n_K * n * lwe(T, b_MK, True)),
)
# n salts, 4n values rcm, 3n values bl, n proof seeds, and nk with the key tree's six values per account.
row("e_P and e_coin, at 128 bits per key", lambda T: 2 * (9 * n + 7 * U) * T * 2.0**-128, None)

T1 = 2.0**64
print("\nlog2 of the terms that do not grow with T, at T1 = 2^64 quantum queries")
terms = [
    ("closes, in four terms K", 8 * B * sqrt(4 * T1 * p)),
    ("repeated diversifier", 2 * P_d * 2.0**-128),
    ("four collision terms", 4 * col(T1)),
]
terms += [
    ("  these three together", sum(v for _, v in terms)),
    ("salt s", 4 * sqrt(T1 * n * 2.0**-128)),
    ("wrapped ML-KEM, failures", 8 * n_K * T1**2 * delta_MK),
    ("L34, failures", 8 * n_star * T1**2 * delta_L34),
    ("e_coin, 2^16 calls", 4 * sqrt(T1 * n * 2**16 * (2**16 + 1) * p / 2)),
    ("e_coin, 2^12 calls", 4 * sqrt(T1 * n * 2**12 * (2**12 + 1) * p / 2)),
    ("spk terms of circ", 4 * sqrt(2 * n * (T1 + l) * spk) + 4 * n * U * spk),
    ("repeated index", 2 * P_i * 2.0**-128),
    ("altered memo", 2 * q_m * 2.0**-128),
    ("proofs, kappa = 2^-237.7", 2 * sqrt(2 * n * 2.0**-237.7)),
    ("repeated nonce", 2 * P_N * 2.0**-192),
    ("false opening", 2 * (q + 1) * (4 * spr + 2.0**-235)),
    ("dummy nullifier", 4 * q * (spn + p)),
    ("enrollment, U_s = 64, classical queries", enr(T1, 15 * 64)),
]
for name, v in terms:
    print(f"{name:44}{log2(v):10.1f}")

T = 2.0**128
print("\nThe least widths, in bits, at which a term stays below 1 at 2^128 quantum queries")
for name, f in [
    ("keys, and digests that serve as keys", lambda x: guess(T, T, p=x) + 8 * B * sqrt(4 * T * x)),
    ("salt s, nu = 1", lambda x: salt(T, T, ps=x)),
    ("index, U_s = 64", lambda x: enr_quantum(T, 15 * 64, x)),
    ("digests that resist collisions", lambda x: 4 * col(T, x)),
]:
    print(f"{name:44}{width(f):10}")

# Forged spends at those widths, with the round errors and the field of the
# transfer bounds' profile P2.
wide = dict(transfer["P2"], proof=388, other=388, sig_digest=388, sig_key=306, seed=306)
forged = transfer["bound"]("authority", L=12, P=wide)
print("\nlog2 quantum queries at those widths")
print(
    f"{'forged spends and five collisions, at 1/2':44}"
    f"{bits(lambda T: 2 * (forged(T, T) + 5 * col(T, 2.0**-388))):10.2f}"
)
