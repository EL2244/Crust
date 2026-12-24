#!/usr/bin/env python3
"""Three constants of security/generator-lock.md, in exact integers on the rings, slots and step maps of specs/graupel.md: the rank of the map from 21 keys
to the 21 opened components of the checked form, the largest mass of a key, and the ratio to uniform of weighted sums of values of the step maps.
Run: python3 code/calc/security/generator-checked-form-rank.py   (ten seconds). Each check has a control that fails."""
import sys
from fractions import Fraction
from math import log2

P, ok = 769, []
M = P**4
STEP = (([36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16], [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137]),
        ([40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16], [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140]))


def check(name, holds, control):
    ok.append(bool(holds) and not control)
    print("ok  " if ok[-1] else "FAIL", name)


# Z_(P^4)[sqrt 7], and the roots of unity at the slots.
def mul(x, y): return (x[0] * y[0] + 7 * x[1] * y[1]) % M, (x[0] * y[1] + x[1] * y[0]) % M
def power(x, e): return (1, 0) if e == 0 else mul(power(mul(x, x), e // 2), x if e % 2 else (1, 0))


PSI = power((7, 1), 3 * P**6)
Z7, Z11 = [power(PSI, 28160 * e) for e in range(7)], [power(PSI, 17920 * e) for e in range(11)]
basis = lambda b, c, i, j: mul(Z7[3**(b + i) % 7], Z11[2**(c + j) % 11])      # component 10 b + c at zeta_7 -> zeta_7^(3^i), zeta_11 -> zeta_11^(2^j)
less = lambda x: ((x[0] - 1) % M, x[1])
dual = lambda b, c, i, j: mul(less(Z7[-3**(b + i) % 7]), less(Z11[-2**(c + j) % 11]))      # 77 times the dual basis under the trace
ROWS = [(z, m) for z in range(3) for m in (0, 2, 3, 4, 6, 8, 9)]
# Column (z, m) holds the components of the plaintext with 1 on this slot row and 0 on the others. The conjugate point adds the conjugate value.
L = [[2 * dual(b, c, 2 * z, m)[0] * pow(77, -1, M) % M for z, m in ROWS] for b in range(6) for c in range(10)]


def value(column, z, m, step=2):
    terms = [basis(b, c, step * z, m) for b in range(6) for c in range(10)]
    return tuple(sum(L[k][column] * t[part] for k, t in enumerate(terms)) % M for part in (0, 1))


def rank(rows):
    rows, r = [[x % P for x in row] for row in rows], 0
    for c in range(len(rows[0])):
        at = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if at is None:
            continue
        rows[r], rows[at] = rows[at], rows[r]
        inverse = pow(rows[r][c], -1, P)
        rows[r + 1:] = [[(x - row[c] * inverse * y) % P for x, y in zip(row, rows[r])] for row in rows[r + 1:]]
        r += 1
    return r


print("1. The rank")
check("psi_0 is the value of the specification, of order 197,120", PSI == (336188036121, 216629288788) and power(PSI, 197120) == (1, 0), any(power(PSI, 197120 // r) == (1, 0) for r in (2, 5, 7, 11)))
slots = lambda step: all(value(k, z, m, step) == (int((z, m) == row), 0) for k, row in enumerate(ROWS) for z in range(3) for m in range(10))
check("each of the 21 plaintexts has 1 on its slot row and 0 on the other 29, modulo P^4, and not with zeta_7^(3^z) for zeta_7^(3^(2z))", slots(2), slots(1))
check("the 60 components form 30 equal pairs, (b, c) with (b + 3, c + 5)", all(L[10 * b + c] == L[10 * (b + 3) + (c + 5) % 10] for b in range(3) for c in range(10)), L[0] == L[30])
opened = [10 * b + c for b in range(3) for c in range(7)]
check(f"components 0 to 6, 10 to 16 and 20 to 26 have rank {rank([L[k] for k in opened])} modulo P; components 0 to 20 have rank {rank(L[:21])}", rank([L[k] for k in opened]) == 21, rank(L[:21]) == 21)


# Counts of residues modulo P.
def counts(widths, values):
    out = [33] + [0] * (P - 1)
    for n, v in zip(widths, values):
        out[v] += n
        out[-v] += n
    return out


def join(a, b, weight=1):
    """The counts of x + weight y."""
    b = [(weight * y % P, n) for y, n in enumerate(b) if n]
    return [sum(a[r - y] * n for y, n in b) for r in range(P)]


ENTRY = join(counts(*STEP[0]), counts(*STEP[1]))      # an entry of W: one value of each step map
print("\n2. A key a + 32 a'")
most = max(join(ENTRY, ENTRY, 32))
check(f"the largest mass is {most:,} of P^4 points, 2^{log2(most / M):.3f}, and 2^{21 * log2(most / M):.1f} for 21 keys", most * 2**9.49 < M and sum(ENTRY) == P**2, max(join(ENTRY, ENTRY)) * 2**9.49 < M)

print("\n3. Weighted sums of entries: values of the step maps | largest of |P Pr[r] - 1| over the residues r")


def far(weights):
    total, out = [1] + [0] * (P - 1), []
    for w in weights:
        total = join(total, ENTRY, w)
        out.append(max(abs(Fraction(P * n, sum(total)) - 1) for n in total))
    return out


WEIGHTS = (1, 36, 289, 362, 43, 135, 352, 83, 332)      # each in turn makes the sum of the sizes of the Fourier coefficients least
gaps = far(WEIGHTS)
for k, x in enumerate(gaps):
    print(f"{2 * k + 2} | 2^{log2(x):.1f}")
check(f"18 values at the weights {WEIGHTS} reach a ratio within 2^-43, and neither the first 16 of them nor 18 at the weight 1", gaps[8] < Fraction(1, 2**43), min(gaps[7], far((1,) * 9)[8]) < Fraction(1, 2**43))
masks = lambda signers: signers * 27 * 5
print(f"masks for an attempt: {masks(17)} at 17 signers, which take {masks(17) * 18 * 7 / (6 * 15360):.1f} times the look-ups of a block of seven attempts; "
      f"over the 2,816 values of a nonce: {masks(17) / 2816:.2f} at 17 signers and {masks(128) / 2816:.1f} at 128")
print("PASS" if all(ok) else "FAIL")
sys.exit(not all(ok))
