#!/usr/bin/env python3
"""Two counts of security/generator-rings.md: the shape of Graupel's errors in the canonical embedding, and the price of a false noise bound.

Run: python3 code/calc/security/generator-rings.py   (numpy, mpmath; seconds)
1. An error has independent coefficients in the basis of specs/graupel.md, section 4. The singular values of the matrix that embeds
   this basis are the widths of the error by direction. The matrix is a Kronecker product, so its two factors are taken apart.
2. The step of Lemma 3 in proofs/graupel.md at any order, with each error of Hypothesis E larger by 2^j. The loss is read on one term
   inside the power, and plaintexts are taken to stay right. Bounds and widths are those of graupel/proof-numbers.py.
"""
import contextlib
import io
import runpy
from itertools import product
from math import gcd, log2, prod, sqrt
from pathlib import Path

import numpy as np
from mpmath import exp, log, mpf

print("== widths by direction")
ORDER = {5: 2, 7: 3, 11: 2}  # component 60a + 10b + c multiplies zeta_5^(2^a) zeta_7^(3^b) zeta_11^(2^c)


def widths(m, exponents):
    """Singular values of the map from coefficients on these powers of a primitive m-th root of unity to all embeddings."""
    units = np.array([u for u in range(1, m) if gcd(u, m) == 1])
    return np.linalg.svd(np.exp(2j * np.pi * (np.outer(units, exponents) % m) / m), compute_uv=False)


def tensor(primes):
    m = prod(primes)
    return m, [sum(m // r * pow(ORDER[r], a, r) for r, a in zip(primes, at)) % m for at in product(*(range(r - 1) for r in primes))]


gap = lambda s: float(np.mean(np.log2(s)) - np.log2(s.min()))
two = widths(512, range(256))
print("powers of X: all 256 widths are %.3f, so the gap is %.2f bits" % (two.max(), abs(gap(two))))
for name, primes in (("R1", (5, 7, 11)), ("R2", (7, 11))):
    s = widths(*tensor(primes))
    formula, powers = sum((r - 2) / (r - 1) * log2(r) for r in primes) / 2, gap(widths(prod(primes), range(len(s))))
    assert abs(gap(s) - formula) < 1e-9 and abs(powers - formula) > 0.1
    print("%s: the least width lies %.2f bits under the geometric mean, and the largest %.2f bits over it; half the sum of (r - 2)/(r - 1) log2 r is %.2f"
          % (name, gap(s) + gap(two), np.log2(s.max()) - np.mean(np.log2(s)), formula))
    print("  control, the first %d powers of one root of order %d as the basis: %.2f bits, which misses the formula as it must" % (len(s), prod(primes), powers))
print("control, coefficients on all 385 powers: the gap is %.2f bits" % abs(gap(widths(385, range(385)))))
reduce = np.ones((1, 1))
for r in (5, 7, 11):
    reduce = np.kron(reduce, np.hstack([-np.ones((r - 1, 1)), np.eye(r - 1)]))  # zeta^0 is minus the sum of the other powers
grow = sqrt((reduce**2).sum() / len(reduce))
print("reduced to the basis, such an error has %.2f times the norm at the same width, and %.0f times at root 197,120 times the width" % (grow, grow * sqrt(197120)))

print("== a false bound")
with contextlib.redirect_stdout(io.StringIO()):
    n = runpy.run_path(str(Path(__file__).resolve().parents[1] / "graupel" / "proof-numbers.py"))
two, QS, QB, sm, (sy1, sy2), sf, sl = (n[k] for k in ("two", "QS", "QB", "sm", "sigma_y", "sigma_f", "sigma_l"))
cost = lambda count, e, s: count * e**2 / (2 * s**2)
fixed = n["draws"] * two**-99 + 5 * (QS * 1281 * sm(sf) + QS * 2**14 * sm(sl) + 7 * QB * 2816 * sm(sy2))
sampler = n["moves"] / (2 * n["alpha"]) + cost(QS * 2**14 * 127, two**-53, sl)


def nats(a, j):
    """The logarithm of the factor F1 at order a."""
    k = two**j
    shifts = cost(QS * 2**14, k * two**mpf("-43.63") + two**-53, sl) + cost(7 * QB, k * two**mpf("-98.5"), sy2)
    shifts += cost(QS, k * two**mpf("-55.14"), sf) + cost(QS, k * two**mpf("-114.82"), sf)
    merges = sum(c * (2 * a - 1) * x**2 * (1 + x)**(2 * a) / 2 for c, x in ((QS * 1281, n["chi_f"]), (QS * 2**14, n["chi_l"])))
    return (1 + 1 / (2 * a - 2)) * (2 * a * (shifts + sampler) + fixed) + merges + two**-122


loss = lambda a, j, level: level / a + (1 - 1 / a) * nats(a, j) / log(2)
orders = [two**(mpf(i) / 64) for i in range(8, 14 * 64)]
for level in (128, 192):
    for j in (0, 2, 4, 6, 8):
        a = min(orders, key=lambda x: loss(x, j, level))
        print("term 2^-%d, error 2^%d times its bound: %.2f bits at the best order, %.0f; %.2f at order 4,096" % (level, j, loss(a, j, level), a, loss(mpf(4096), j, level)))
assert nats(mpf(4096), 0) < two**mpf("-5.42") and abs(loss(mpf(4096), 0, 192) - n["loss"](192, table=1)) < 0.001
print("at order 4,096 and the true bound: 2^%.3f nat, under the proof's 2^-5.42" % log(nats(mpf(4096), 0), 2))
assert not nats(mpf(4096), 1) < two**mpf("-5.42")
print("control, twice the bound: 2^%.2f nat, which passes 2^-5.42 as it must" % log(nats(mpf(4096), 1), 2))
a, shift = mpf(20), mpf("0.3")
dist = lambda c: [x / sum(w) for w in [[exp(-(k - c)**2 / (2 * sl**2)) for k in range(-200, 201)]] for x in w]
direct = log(sum(x**a * y**(1 - a) for x, y in zip(dist(shift), dist(0)))) / (a - 1)
assert direct <= a * cost(1, shift, sl) + 5 * sm(sl) and not direct <= a * cost(1, shift, sl) / 2
print("one shift of 0.3 at order 20, summed term by term: %.5f nat, by the rule %.5f; control, half the rule, lies under it as it must" % (direct, a * cost(1, shift, sl)))
