"""Evaluate the privacy terms and the bounds of Theorems T1', V1 and V2 at the cell's constants."""
import importlib.util
import sys
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
from math import exp, log2, sqrt
from pathlib import Path
from runpy import run_path

sys.dont_write_bytecode = True
CODE = Path(__file__).resolve().parents[2]
# Theorem A of the preimage-proof signature, at its tighter set, for the term EUF.
spec = importlib.util.spec_from_file_location("signature", CODE / "signing/preimage-proof-signature/bounds.py")
signature = sys.modules["signature"] = importlib.util.module_from_spec(spec)
spec.loader.exec_module(signature)
TIGHTER = replace(signature.Params(), eps=2.0**-132, n_pos=5568, h=103)
# The transfer bounds' script, for its bound on theft.
with redirect_stdout(StringIO()):
    transfer = run_path(str(CODE / "systems/cell-transfer-bounds/bits.py"))

p, N = 2.0**-256, 2.0**40            # 256-bit digests; honest runs of the prover
t0, n0, Npos, p_ab = 40, 40 * 2**13, 2**21.3, 2.0**-184
p_late = 2.0**-64                    # an abort after lambda_3, dominated by zeta
T1, calls = 2.0**64, 2.0**76         # online queries; the challenger's own calls

# Classes in the trees of the two levels: steps of a leaf's chain (and the seal), heights of nodes, calls of the root chain.
TREES = (4 + 1 + 8 + 40) + (6 + 8 + 15)
# note-tree depth: verifier calls, seed calls, classes, most grinding bits, round error (shared/cell-prototype/counts-keyed.out)
SHAPES = {30: (1023, 4008, 217 + TREES, 17, 2**-132.57), 36: (1029, 4080, 222 + TREES, 18, 2**-133.03)}


def bits(bound, target=1):
    """log2 of the number of queries at which an increasing bound reaches the target."""
    lo, hi = 0.0, 300.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2**mid) < target else (lo, mid)
    return lo


def theorem(shape, T, quantum, seeded, depth=None, released=t0, extra=0, m=1):
    """Parts (a) and (b) of Theorem T1', for m verified proofs; extra joins the ideal game's probability."""
    kV, c9, h, g, eps = shape
    D, Tp = min(depth or T, T), T + N
    e = N * 2.0**(-256 if seeded else -320)
    halt = N * (p_ab + 3 * exp(-256)) + N * N * (Npos + 3 * 2**g + seeded * (c9 + 1) / 2) * p
    eta = N * T * (2**(g + 1) + 3 + released) * p
    if not quantum:
        z = T * e + T * N * 2**g * p + halt
        return z, T * (eps + N * p) + Tp**2 * p / 2 + eta + z + extra
    P = (h + 3 * 2**(g / 2) + seeded * (c9 + 1))**2 * p
    delta = 2 * sqrt(D * T * e) + 2 * sqrt(T * N * P)
    seq = sqrt(6 * T**2 * (eps + 2 * N * p) + 3 * T**3 * p)
    par = sqrt(D * T) * (sqrt(6 * eps) + sqrt(6 * h * N * p + (12 * h + 13 * Npos) * Tp * p))
    b = min(seq, par) + N * sqrt(6 * Tp * p) + sqrt(eta)
    return delta + halt, (delta + sqrt(b * b + 2 * (m * kV + N) * p + halt + extra))**2


def collision(T, l):
    """Lemma 3C of tower-quantum-theorem: T quantum and l classical queries."""
    u = min(2 / 3 * sqrt(6 * p) * ((T + l)**1.5 - l**1.5), T * sqrt(12 * (T + l) * p))
    e = sqrt(l * (T + l) * p)
    return (u + 2.06 * sqrt(e * u) + 4.74 * e)**2


def k_star(T, quantum, depth=None):
    """The term K*, with every query online and the counts of the privacy theorem."""
    closes, nonces = 2.0**46, 2.0**81
    rest = 2 * closes * (closes + calls) * p + calls * 3 * N * p
    accidents = N * N * p + nonces * 2.0**-192                     # P_sig and P_N
    if not quantum:
        return 2 * (2 * T * 3 * N * p + rest) + (T + calls)**2 * p / 2 + accidents
    D = min(depth or T, T)
    return 2 * (2 * sqrt(D * T * 3 * N * p) + closes * sqrt(4 * T * p) + rest) + collision(T, calls) + accidents


def v1(shape, T, quantum, honest=log2(calls / N)):
    """Theorem V1 for one-cell ranges, with every query online and 2^honest classical calls per cell for the thief."""
    c = shape[1]
    theft = transfer["bound"]("authority", L=12, P=dict(transfer["P1"], honest=honest))
    coin = N * N * c * p + calls * N * p
    coin += 2 * T * sqrt(N * p) + 2 * sqrt(T * N * c * (c + 1) * p / 2) if quantum else 2 * T * N * p
    return k_star(T, quantum) + coin + sqrt(2 * N * n0 * p) + theft(T, T if quantum else None)


def v2(shape, T, quantum, depth=None, m=2048):
    """Theorem V2 with every query online, the counts of the privacy theorem, and generic values for CR, TD and EUF."""
    work = calls + N * (2.0**28 + 3 * 2.0**(shape[3] + 8))
    s = replace(TIGHTER, Tc=work)
    if not quantum:
        ideal = (T + work)**2 * p / 2 + (T + work) * p + signature.classical(s, T)
        return k_star(T, False) + theorem(shape, T, False, True, released=n0, extra=ideal, m=m)[1]
    TB = 1.65 * T                                                  # the simulator's budget
    DB = min(7 * min(depth or T, T) + 1, TB)
    ideal = collision(TB, work) + (2 * sqrt(DB * TB) + sqrt(work))**2 * p + signature.quantum(s, TB, DB)
    return k_star(T, True, depth) + theorem(shape, T, True, True, depth, n0, ideal, m)[1]


kappa = n0 * p
print(f"kappa 2^{log2(kappa):.2f}; d_W 2^{log2(2 * kappa) / 2:.2f} for one run, "
      f"2^{log2(2 * N * kappa) / 2:.2f} for 2^40")
print(f"keeping the seed after an abort adds 2^{log2(N * (p_ab + p_late)):.2f} to e_coin")

for d, shape in SHAPES.items():
    c = shape[1]
    online = 2 * sqrt(T1 * N * c * (c + 1) * p / 2)
    rest = N * N * c * p + calls * N * p
    print(f"\nnote tree of depth {d}")
    print(f"  online part of 2 e_coin at 2^64 quantum queries: 2^{log2(2 * online):.2f}")
    print("  log2 queries at bound 1   classical   quantum   depth 2^40   depth 2^62")
    print(f"  2 e_coin                  {bits(lambda T: 2 * ((T + T1) * N * p + rest)):9.2f}"
          f" {bits(lambda T: 2 * (2 * T * sqrt(N * p) + online + rest)):9.2f}")
    for part in (0, 1):
        for seeded in (False, True):
            row = [bits(lambda T: theorem(shape, T, q, seeded, D)[part])
                   for q, D in ((False, None), (True, None), (True, 2.0**40), (True, 2.0**62))]
            name = f"({'ab'[part]}), {'seeded' if seeded else 'true'} randomness"
            print(f"  {name:25} {row[0]:9.2f} {row[1]:9.2f} {row[2]:12.2f} {row[3]:12.2f}")
    row = [bits(lambda T: v2(shape, T, q, D)) for q, D in ((False, None), (True, None), (True, 2.0**40), (True, 2.0**62))]
    print(f"  {'Theorem V2':25} {row[0]:9.2f} {row[1]:9.2f} {row[2]:12.2f} {row[3]:12.2f}")
    print(f"  {'Theorem V1, at bound 1/2':25} {bits(lambda T: v1(shape, T, False), 0.5):9.2f}"
          f" {bits(lambda T: v1(shape, T, True), 0.5):9.2f}")
    for name, f in (("V1", v1), ("V2", v2)):
        print(f"  Theorem {name} at one query: classical 2^{log2(f(shape, 1.0, False)):.2f},"
              f" quantum 2^{log2(f(shape, 1.0, True)):.2f}")
    print("  quantum, with 2^w calls of honest work counted as quantum queries")
    for w in (57, 58, 59):
        a = bits(lambda T: v1(shape, T + 2.0**w, True, w - log2(N)), 0.5)
        print(f"    w = {w}: V1 at bound 1/2 {a:.2f}, V2 at bound 1 {bits(lambda T: v2(shape, T + 2.0**w, True)):.2f}")
