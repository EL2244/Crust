#!/usr/bin/env python3
"""The price of list-decoding the first level of a tree's middle proof.

Run from code/calc:

    python3 aggregate/middle-decoder.py

It serves proofs/aggregate-rounds.md, section 12, and security/recursion-tree.md. It evaluates, in whole numbers, the
count of field products that Lean proves for the written decoder (products and Priced in lean/Aggregate/Outer/Statement/
Decoder.lean and lean/Aggregate/Decoder/Statement/Routine.lean), at the first code of the middle proof, read as the form
near category 3 reads its own (level in lean/Aggregate/High/Statement/Outer.lean): 64 columns, and a degree bound six
above that of the code. The codes come from other-forms.py. The price of 2^15 gates for a product is a convention, and
the tests of the relation on the listed tables are counted and not priced.
"""
from importlib.util import module_from_spec, spec_from_file_location
from math import isqrt, log2
from pathlib import Path
import sys

spec = spec_from_file_location("forms", Path(__file__).with_name("other-forms.py"))
forms = module_from_spec(spec)
spec.loader.exec_module(forms)


def unknowns(D, B, M):
    return sum(max(M - D * j, 0) for j in range(B + 1))


def conditions(N, m):
    return N * (m * (m + 1) // 2)


def listed(N, D, a):
    return N * (a - D) // (a * a - N * D)


def products(N, D, a, m, B, M):
    """Interpolation, search for roots, values of the candidates, and the join, for one column."""
    return 4 * (B + 1) * unknowns(D, B, M) * conditions(N, m) + (D + 1) * B * (B + 1) ** 2 * (M + 4097) + B * N * (D + 1) + listed(N, D, a) * B * N


def serves(N, D, a, m, B, M):
    return M <= m * a and conditions(N, m) < unknowns(D, B, M)


def least(N, D, a):
    """The least multiplicity that serves, with the weighted degree m a and the least degree in Y."""
    m = 1
    while not serves(N, D, a, m, m * a // D, m * a):
        m += 1
    return m, next(B for B in range(m * a // D + 1) if serves(N, D, a, m, B, m * a)), m * a


def textbook(N, D, a):
    """The choice from s = (m + 1/2) sqrt(N / D), which the outer proofs at 142 bits take (Ledger in the first Lean file)."""
    up = lambda x, y: next(r for r in range(isqrt(x // y), isqrt(x // y) + 2) if y * r * r >= x)   # least r with y r^2 >= x
    m = 1
    while up((2 * m + 1) ** 2 * N * D, 4) > m * a:
        m += 1
    return m, up((2 * m + 1) ** 2 * N, 4 * D) - 1, up((2 * m + 1) ** 2 * N * D, 4)


def gates(N, D, a, counts):
    assert serves(N, D, a, *counts) and N * D < a * a and listed(N, D, a) < 4096
    return 64 * products(N, D, a, *counts) * 2 ** 15


def scalar(f, system):
    """Rows, degree bound and agreement of the first level of a proof with scalar folds."""
    code, folds = f(*system)[0][0], system[1][0][0]
    assert folds == 6
    return code.M, code.d + folds, code.a


good = True


def control(text, ok):
    global good
    good &= ok
    print(f"control, {text}: {'holds' if ok else 'FAIL'}")


for name, system in forms.MIDDLE.items():
    N, D, a = scalar(forms.middle, system)
    best, other = least(N, D, a), textbook(N, D, a)
    print(f"middle proof, {name}: {N} rows, degree {D}, agreement {a}, at most {listed(N, D, a)} tables")
    print(f"  least counts {best}: 2^{log2(gates(N, D, a, best)):.2f} gates; textbook counts {other}: 2^{log2(gates(N, D, a, other)):.2f} gates")

# The rules must return what Lean states: middles in More/Statement/Scalar.lean, counts and Decoded in High/Statement/
# Outer.lean, choices and ExtPinsStmt in Outer/Statement/Decoder.lean, choices and Decoder in More/Statement.lean.
control("the code is that of Lean's middle systems (14 variables, rate 2^-7, agreement 216252)",
        {scalar(forms.middle, s) for s in forms.MIDDLE.values()} == {(2 ** (14 + 7), 2 ** 14 - 1 + 6, 216252)})
high = {byte: scalar(forms.high, system) for byte, system in forms.HIGH.items()}
top = max(gates(*x, least(*x)) for x in high.values())
print(f"near category 3, least counts: at most 2^{log2(top):.2f} gates")
control("Lean's counts near category 3 return, under 2^98 gates",
        {least(*x) for x in high.values()} == {(8, 506, 8912624), (24, 755, 12844680)} and top < 2 ** 98)
first = lambda mu, level: (2 ** (mu - level[0] + level[1]), 2 ** (mu - level[0]) - 1 + level[0], level[4] - 1)
module = {first(s[4][0], s[6][0]) for s in forms.base.SYSTEMS}
tree = {first(s[0][0], s[2][0]) for s in forms.TREE.values()}
for name, levels, lean, bound in (
        ("module digest", module, {(12, 565, 9269605), (35, 567, 9307532), (14, 328, 21503022), (20, 327, 21496628), (23, 531, 8713428)}, 9481),
        ("tree", tree, {(29, 943, 3868984), (32, 735, 6026162), (35, 567, 9307532), (10, 949, 3895015), (11, 735, 6031152), (12, 565, 9269605), (8, 769, 6304293)}, 9494)):
    top = max(gates(*x, textbook(*x)) for x in levels)
    print(f"outer proofs, {name}, textbook counts: at most 2^{log2(top):.3f} gates")
    control(f"Lean's counts return, and its bound of 2^{bound / 100} gates is this count rounded up",
            {textbook(*x) for x in levels} == lean and 2 ** (bound - 1) < top ** 100 < 2 ** bound)
low = {772707: 11, 265977: 32, 1538342: 12, 1076211: 17, 774219: 10, 379079: 21}
control("the multiplicities that Lean shows to be too low are one under the least", all(least(*x)[0] == low[x[2] + 1] + 1 for x in module))
print("PASS" if good else "FAIL")
sys.exit(0 if good else 1)
