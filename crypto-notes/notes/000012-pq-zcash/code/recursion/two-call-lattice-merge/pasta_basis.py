#!/usr/bin/env python3
"""Writes pasta_basis.h, a reduced basis of the ideal (p, Y - omega) of Z[Y]/(Y^32 + 1).

Here p is the modulus of the Pallas base field and omega^32 = -1 modulo p. Rounding against this
basis by Babai's nearest-plane method gives each field element a short representative.
The script prints the typical and the worst size of its coefficients, and the bound of Lemma 7
on the failure of the output cap when two worst leaves are merged with three digits."""
from fractions import Fraction
from math import sqrt
from pathlib import Path

P = 2 ** 254 + 0x224698FC094CF91B992D30ED00000001
N = 32
OMEGA = pow(5, (P - 1) // 64, P)
assert pow(OMEGA, 32, P) == P - 1


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def lll(b, delta=Fraction(99, 100)):
    """Integral LLL (Cohen, Algorithm 2.6.7): exact, on the rows of b."""
    n = len(b)
    d = [1] + [0] * n
    lam = [[0] * n for _ in range(n)]

    def reduce(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            r = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            b[k] = [x - r * y for x, y in zip(b[k], b[l])]
            lam[k][l] -= r * d[l + 1]
            for i in range(l):
                lam[k][i] -= r * lam[l][i]

    k, seen = 1, 0
    d[1] = dot(b[0], b[0])
    while k < n:
        if k > seen:
            seen = k
            for j in range(k + 1):
                u = dot(b[k], b[j])
                for i in range(j):
                    u = (d[i + 1] * u - lam[k][i] * lam[j][i]) // d[i]
                if j < k:
                    lam[k][j] = u
                else:
                    d[k + 1] = u
        reduce(k, k - 1)
        a = lam[k][k - 1]
        if d[k + 1] * d[k - 1] + a * a < delta * d[k] ** 2:
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            new = (d[k - 1] * d[k + 1] + a * a) // d[k]
            for i in range(k + 1, seen + 1):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - a * t) // d[k]
                lam[i][k - 1] = (new * t + a * lam[i][k]) // d[k + 1]
            d[k] = new
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                reduce(k, l)
            k += 1
    return [Fraction(d[i + 1], d[i]) for i in range(n)]  # squared Gram-Schmidt norms


def gram_schmidt(b):
    star, mu = [], []
    for v in b:
        row = [dot(v, s) / dot(s, s) for s in star]
        w = [float(x) for x in v]
        for m, s in zip(row, star):
            w = [x - m * y for x, y in zip(w, s)]
        star.append(w)
        mu.append(row)
    return [dot(s, s) for s in star], mu


def best_insertion(b):
    """The deep insertion that lowers the sum of the squared Gram-Schmidt norms most."""
    c, mu = gram_schmidt(b)
    best = None
    for k in range(1, len(b)):
        tail, gain = c[k], 0.0  # tail: squared norm of b[k] projected away from b[0..i)
        for i in range(k - 1, -1, -1):
            longer = tail + mu[k][i] ** 2 * c[i]
            gain += mu[k][i] ** 2 * c[i] * (c[i] / longer - 1)
            tail = longer
            if gain > 1e-6 and (best is None or gain > best[0]):
                best = (gain, i, k)
    return best


def size_reduce(b):
    for k in range(1, len(b)):
        _, mu = gram_schmidt(b[:k + 1])
        row = mu[k]
        for l in range(k - 1, -1, -1):
            r = round(row[l])
            if r:
                b[k] = [x - r * y for x, y in zip(b[k], b[l])]
                for i in range(l):
                    row[i] -= r * mu[l][i]


basis = [[P] + [0] * (N - 1)]
for i in range(1, N):
    basis.append([-pow(OMEGA, i, P)] + [int(j == i) for j in range(1, N)])
lll(basis)
while step := best_insertion(basis):
    basis.insert(step[1], basis.pop(step[2]))
    size_reduce(basis)
assert all(sum(x * pow(OMEGA, i, P) for i, x in enumerate(v)) % P == 0 for v in basis)

squares, _ = gram_schmidt(basis)
with open(Path(__file__).with_name("pasta_basis.h"), "w") as out:
    limbs = ", ".join(f"0x{OMEGA >> 64 * i & 2 ** 64 - 1:016x}" for i in range(4))
    out.write("// Written by pasta_basis.py.\n#pragma once\n")
    out.write(f"constexpr unsigned long long PASTA_OMEGA[4] = {{\n    {limbs}}};\n")
    out.write("// bound on the squared norm of a representative\n")
    out.write(f"constexpr int PASTA_WORST2 = {int(sum(squares) / 4) + 1};\n")
    out.write("constexpr short PASTA_BASIS[32][32] = {\n")
    for v in basis:
        out.write("    {" + ", ".join(map(str, v[:16])) + ",\n     " + ", ".join(map(str, v[16:])) + "},\n")
    out.write("};\n")

print(f"p^(1/32) = {P ** (1 / N):.1f}")
print(f"root mean square of the Gram-Schmidt norms: {sqrt(sum(squares) / N):.1f}")
mean = sum(squares) / N
print(f"coefficients of a representative: typical {sqrt(mean / 12):.1f}, worst {sqrt(mean / 4):.1f}")
for base in (7, 13):
    pieces = 2 * (2 * (base // 2) ** 2 + ((sqrt(mean / 4) + base ** 2 // 2) / base ** 2) ** 2)
    print(f"three digits in base {base}: the output cap fails with probability at most {27 * pieces / 68 ** 2:.2f}")
