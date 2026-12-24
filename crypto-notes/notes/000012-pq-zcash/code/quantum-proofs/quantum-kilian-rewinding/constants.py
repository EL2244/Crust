# Run counts of the worked example, and the inequalities between the constants of the proofs.
from math import log, log2, ceil, pi, sqrt

r, L, t, k, z = 1, 2**20, 128, 21, 2**-20
J = ceil(log(2 * r * t / z) / log(1.25))
print(
    'J',
    J,
    'lg runs %.1f %.1f' % (log2(320 * J * J * r * L / z), log2(420 * J * J * r * L / z)),
    'lg factor %.1f' % log2(J * r * k / 2),
    'classical %.0f' % log2(L / z),
    'L(t+5) %.1f' % log2(L * (t + 5)),
    'overhead %.1f' % log2(420 * J * J),
)
# constants of the fill lemma
a, b, c = 1 - 1.03 / 9, 1.03 * 25 / 9 - 1, 1.03 * 4 / 9
assert (
    a >= 0.885
    and b <= 1.862
    and c <= 0.458
    and 6 / 7 * (1 + 0.885 / 1.862) >= 1.25
    and 6 / 7 * 0.458 / 1.862 <= 0.211
    and 6 / 7 / 1.862 <= 0.461
    and 1.133 / 3 + 1 / 9 < 0.5
    and 21 * pi <= 66
    and 8 / 7 + (1 + 2 / sqrt(6)) / 7 <= 1.5
    and 132 * 8 / 7 + 9 <= 160
)
assert (
    all(2 * ceil(log(9 * J / z) / log(4 / 3)) <= 9 * J / z for J in range(4, 200) for z in [1, 0.9, 0.5, 0.1, 1e-3])
    and 320 + 4 * 94.5 / 4 + 7 / 16 <= 420
)
print('constants hold')
R = 1 + 320 * J * J * r * L / z
assert 3 / (1 + 320 * 16) + 4 * sqrt(2) <= 6 and all(
    sum(2 ** (-j / 2) for j in range(m)) ** 2 < 6 * sum(2.0**-j for j in range(m)) for m in range(1, 200)
)
print(
    'differing symbols: lg runs %.1f' % log2(6 * R * R / sqrt(z)),
    'collapse position binding: lg(J/2+8) %.1f' % log2(J / 2 + 8),
    'circuits: lg L(t+b) %.1f' % log2(L * (t + 512 * k)),
)
# c hash queries per run, d-bit digests: the collapsing term is J k (runs * c)^3 / 2^d by the cubic bound
f, r1, lz = log2(J * r * k), log2(320 * J * J * r * L / z), -log2(z)
print(
    'queries per run: lg tk %.1f' % log2(t * k),
    'lg term at d=256, c=tk %.1f' % (f + 3 * (r1 + log2(t * k)) - 256),
    'lg c for zeta %.1f, for 1 %.1f' % ((256 - lz - f) / 3 - r1, (256 - f) / 3 - r1),
    'classical birthday lg c %.1f' % ((257 - lz) / 2 - log2(L / z)),
    'bits at c=2^64: %d' % ceil(3 * (r1 + 64) + f + lz),
)
