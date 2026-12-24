#!/usr/bin/env python3
"""Tests of integer_core.c: ChaCha20, Gaussian moments, ring products, the fields, and the kernel's masses against
exact Gram-Schmidt coordinates."""
from fractions import Fraction

import numpy as np
from flint import arb, ctx

from core import conj, gauss, ints, lib, mul, mv, product, ptr, seed
from kernel import ball
from leaks import witness
from scheme import Scheme
from sets import SETS

ctx.prec = 256
rng = np.random.default_rng(1)

lib.seed(bytes(32))
block = np.zeros(2, np.uint64)
lib.rnd(ptr(block), 2)
print('ChaCha20 matches test vector 1 of RFC 8439, A.1:', block.tobytes().hex() == '76b8e0ada0f13d90405d6ae55386bd28')

seed('test')
for variance in Fraction(100), Fraction('5081.7') ** 2, Fraction(2834391 ** 2):
    x = gauss(200000, variance).astype(float)
    print('discrete Gaussian of width %.0f: mean / width %.2f, variance / width^2 %.2f' % (float(variance) ** .5, abs(x.mean()) / float(variance) ** .5,
                                                                            x.var() / float(variance)))

a, b = rng.integers(-999, 1000, (2, 3, 64)), rng.integers(-9, 10, (3, 64))
print('ring products equal schoolbook products:',
      all(mv(a, b)[r].tolist() == np.sum([product(a[r, l].tolist(), b[l].tolist()) for l in range(3)], 0).tolist()
          for r in range(2)))


def step_errors(p, r, norm):
    """The largest |ln| of the ratio of a step's mass to its ideal mass, from a start of the given norm. The
    coordinates come from a Cholesky factorization of the Gram matrix, which shares no code with kernel.factor."""
    s, rows = witness(p, p.K, r)
    S, d = p.witness(s, rows), p.d
    kernel, inner = p.kernel(rows.types, S)
    groups, gS = p.groups(rows.types), p.F.times_g(S)
    size = lambda x: float(sum(int((x[j].astype(object) ** 2).sum()) / v for j, v in groups)) ** .5
    c = rng.normal(0, 1000, d)
    x = mul(S, ints(np.trunc(c * 0.99 * norm / size(mul(S, ints(c))))))  # a point of R S, where the start counts in full
    exact = lambda y: [ball(t) for t in sum(mv(y[None, j], conj(gS[j]))[0].astype(object) / v for j, v in groups)]
    g, t = exact(gS), exact(x)
    L = [[arb(0)] * d for _ in range(d)]
    for i in range(d):
        for j in range(i + 1):
            rest = g[i - j] - sum(L[i][m] * L[j][m] for m in range(j))
            L[i][j] = rest.sqrt() if i == j else rest / L[j][j]
    y = []  # b_i xi_i
    for i in range(d):
        y.append((t[i] - sum(L[i][m] * y[m] for m in range(i))) / L[i][i])
    k, w, total = kernel.run(inner(x))
    worst = 0
    for i in range(d - 1, -1, -1):
        centre = y[i] + int(k[i]) * L[i][i]
        theta = sum((-(centre + j * L[i][i]) ** 2 / 2).exp() for j in range(-40, 41))
        worst = max(worst, abs(float((arb(w[i]) / total[i] * theta).log() + centre ** 2 / 2)))
        for m in range(i):
            y[m] += int(k[i]) * L[i][m]
    return worst, size(x), kernel.run(inner(x), k)[1:] == (w, total)


for name in SETS:
    p = Scheme(name)
    F = p.F
    u, v = rng.integers(-99, 99, (2, p.d))
    field = F.phi(mul(u[None], v)[0]) == F.phi(u) * F.phi(v) and F.phi(F.rep(F.phi(u))) == F.phi(u) \
        and F.phi(u) / F.phi(v) * F.phi(v) == F.phi(u)
    runs = [step_errors(p, r, norm) for r, norm in enumerate((100, 1024))]
    print('set %s: phi is a ring map and rep lifts it: %s; starts of norm %s: log2 error of a step at most %.1f, '
          'drawn and evaluated masses agree: %s' % (name, field, ', '.join('%.0f' % y[1] for y in runs),
                                                    np.log2(max(y[0] for y in runs)), all(y[2] for y in runs)))
