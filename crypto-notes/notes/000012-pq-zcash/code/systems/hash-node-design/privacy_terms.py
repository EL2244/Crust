"""The terms of Theorem P that lie outside the table of Section BP.7 of
notes/systems/hash-node-design.md: enrollment, the KEMs, and the floors of part (b).

The counts and the formulas of Theorem T come from bounds.py. A figure in bits is
log2 of the work at which a doubled term reaches 1, rounded down.
"""

from contextlib import redirect_stdout
from io import StringIO
from math import ceil, log2, sqrt
from pathlib import Path
from runpy import run_path

with redirect_stdout(StringIO()):
    B = run_path(str(Path(__file__).resolve().parent / "bounds.py"))
bits, show, guess, ANY, D40 = (B[k] for k in ("bits", "show", "guess", "ANY", "D40"))
n, U, l, p, P_N = (B[k] for k in ("n", "U", "l", "p", "P_N"))

wallets = U + n  # each session key counts as a wallet
challenges = 3 * n
keys_MK, delta_MK = 8 * wallets, 2.0**-174.8
tables, delta_L34 = wallets * n, 2.0**-278.6  # D* of the diversified KEM's page


def depth(T, D):
    return min(T, D)


def Fl(e):
    """Lemma Fl of delivery-kem-quantum, once in e_F and once in e_DK, doubled."""
    return lambda T, D: 4 * (2 * sqrt(depth(T, D) * T * e) + sqrt((challenges + n + l) * e)) ** 2


def guess_MK(T, D):
    """The second line of Theorem QM, doubled."""
    return 4 * sqrt(depth(T, D) * T * p) * (sqrt(keys_MK) + 6.32 * sqrt(challenges))


def guess_L34(T, D):
    """The second line of Theorem QD with m = 1, doubled."""
    d = depth(T, D)
    return 4 * sqrt(d * T * wallets * p) + 8 * sqrt(d * (T + n) * 2.0**-247)


def with_table(f):
    return lambda T, D: f(T, D) + guess(T, D)


print("Enrollment with a 32-byte index: classical, quantum (estimate)")
show("2 enr", [bits(lambda T, D: 4 * T * U * p, None), bits(lambda T, D: 16 * T * T * U * p, ANY)])

print("\nMK")
show(
    "classical, three e_f: failures; two openings",
    [bits(lambda T, D: 6 * T * keys_MK * delta_MK, None), bits(lambda T, D: 6 * T * T * 2.0**-249, None)],
)
show("quantum failures: any depth; D = 2^40", [bits(Fl(keys_MK * delta_MK), D) for D in (ANY, D40)])
show("quantum guessing: alone; with the hash terms", [bits(f, ANY) for f in (guess_MK, with_table(guess_MK))])
show("log2 of the factor on Module-LWE, rounded up", [ceil(10 * log2(48 * keys_MK * n)) / 10])

print("\nL34")
show(
    "classical failures: in 2 e_F; in 2 e_DK",
    [bits(lambda T, D: 2 * k * T * tables * delta_L34, None) for k in (3 * n, 1)],
)
show("quantum failures, any depth", [bits(Fl(tables * delta_L34), ANY)])
show("quantum guessing: alone; with the hash terms", [bits(f, ANY) for f in (guess_L34, with_table(guess_L34))])
show("log2 of the factor on Module-LWE, rounded up", [ceil(10 * log2(2 * 2 * 1.09 * 2 * n * n)) / 10])

print("\nlog2 of terms that need no work, doubled")
show("MK failures, three e_f", [log2(6 * (l + challenges) * keys_MK * delta_MK)])
S = 2.0**40 * p  # one fixed alpha
show("P_N g', one fixed alpha", [log2(2 * P_N * (8 * (p + sqrt(p * S)) + 2.0**-235))])
authority = B["theorem_T"]("authority", extra=l)
show("Adv_T in part (b): classical, quantum", [log2(2 * authority(0, D)) for D in (None, ANY)])
show("  at 2^64 quantum queries", [log2(2 * authority(2.0**64, ANY))])
