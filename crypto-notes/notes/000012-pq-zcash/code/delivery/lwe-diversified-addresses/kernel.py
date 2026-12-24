#!/usr/bin/env python3
"""The constants of the signed kernel (Lemma 16), and the distance of x + 6x' from a
discrete Gaussian (Lemma 12). Sums have 120 digits and run over [-R, R]."""
from decimal import Decimal, getcontext
from math import e, log2, pi

getcontext().prec = 120


def gaussian(v, R):
    weight = {x: (Decimal(-x * x) / (2 * v)).exp() for x in range(-R, R + 1)}
    total = sum(weight.values())
    return {x: p / total for x, p in weight.items()}


def norm(f):
    return sum(map(abs, f.values()))


def class_mass(f, i):
    return sum(p for x, p in f.items() if x % 5 == i)


V, R, THETA = 1200, 900, 2 * pi / 5
wide = gaussian(V, R)
for v, w, N in (14, 131, 3584), (40, 156, 3840):
    narrow = gaussian(v, R)
    excess = [class_mass(narrow, i) - Decimal(1) / 5 for i in range(5)]
    psi = [excess[i] / class_mass(wide, i) for i in range(5)]
    gamma = {x: narrow[x] - psi[x % 5] * wide[x] for x in wide}
    kappa = {}
    for x in range(-R, R + 1):
        kappa[x] = kappa.get(x - 5, 0) + 5 * (gamma.get(x - 2, 0) - gamma.get(x - 3, 0))
    residual = sum(abs(sum(kappa.get(x + i, Decimal(0)) for i in range(-2, 3)) / 5 - gamma[x]) for x in gamma)
    assert residual < Decimal('1e-100')  # U * kappa = gamma
    negative = {x: p for x, p in kappa.items() if p < 0}
    L, L_gamma = norm(kappa) ** N, norm(gamma) ** N
    log_eps = log2(1.01 * N * float(L_gamma)) - (v + V * w / (V + w)) * THETA ** 2 / 2 * log2(e)
    print(f'v {v} w {w} N {N}: largest excess of a class {excess[0]:.2e}, '
          f'negative mass {norm(negative):.2e} from |x| = {min(map(abs, negative))}, '
          f'L - 1 = {L - 1:.4e}, L_gamma - 1 = {L_gamma - 1:.4e}, log2 eps {log_eps:.3f}')

narrow, target = gaussian(196, 340), gaussian(7252, 7 * 340)
for x, p in narrow.items():
    for y, r in narrow.items():
        target[x + 6 * y] -= p * r
print(f"log2 distance of x + 6x' from D_7252: {log2(norm(target) / 2):.3f}")
