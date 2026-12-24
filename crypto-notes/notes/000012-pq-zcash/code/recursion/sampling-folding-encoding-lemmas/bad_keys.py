# Part C: the counts of bad keys for the lattice digest, and Lemma C1(a) on small rings by enumeration.
from fractions import Fraction as Fr
from itertools import product
from collections import Counter
from mpmath import mp, mpf, log, log1p

mp.dps = 60
lg1p = lambda x: log1p(x) / log(2)
q = 2**63 + 99
print('100 outputs: blinder bits without and with 46 bits of dither', 100 * 63, 100 * (63 - 46))
print('first stage: gamma * 2^512 <=', mp.nstr((1 + mpf(99) / 2**63) ** (2**50), 6))
low = (2**16 - 1) * (1 + 2**15) + 1  # values that the two lower cells of a header coefficient can reach
assert Fr(low, q) <= Fr(1, 2**32) * (1 + Fr(1, 2**15))
print('upper cells: largest probability * 2^32 <= 1 + 2^%s' % mp.nstr(log(mpf(low) * 2**32 / q - 1, 2), 4))
# second stage: bits per ring coefficient by which gamma is below 1, over a grid of admissible (phi, kappa, m')
worst = None
for kappa in list(range(1, 200)) + [2**i + d for i in range(8, 40) for d in (-1, 0, 1)]:
    for phi in list(range(1, 300)) + [2**i for i in range(9, 30)]:
        for m in range(16):
            sigma = 32 * phi * kappa - 63 * kappa - 17 * m
            if sigma < 3:
                continue
            if sigma - 0.75 * phi * kappa / 2**14 > 40:
                break
            e = sigma - phi * kappa * lg1p(mpf(2) ** -15) - (kappa + m) * lg1p(mpf(99) / 2**63)
            assert e >= sigma - mpf(3) / 4 * phi * kappa / 2**14 >= 2.2
            if worst is None or e < worst[0]:
                worst = (e, phi, kappa, m)
print(
    'second stage: least exponent per coefficient on the grid',
    mp.nstr(worst[0], 6),
    "at phi, kappa, m' =",
    worst[1:],
    '; proved bound 2.2 f =',
    2.2 * 256,
)
print(
    'bad keys at tau = 2^-256: log2 of the sum <=',
    mp.nstr(log(mpf('1.02') * mpf(2) ** -256 + mpf(2) ** (256 - 563), 2), 6),
)


def mean_chi2(p, a, b, m, blinder, dither):
    G = p ** (a + b)
    tot = Fr(0)
    keys = list(product(range(p), repeat=(a + b) * m))
    for M in keys:
        c = Counter(
            tuple((sum(M[i * m + j] * r[j] for j in range(m)) - (w[i - a] if i >= a else 0)) % p for i in range(a + b))
            for r in blinder
            for w in dither
        )
        tot += G * Fr(sum(x * x for x in c.values()), (len(blinder) * len(dither)) ** 2) - 1
    return tot / len(keys), Fr(G, len(blinder) * len(dither))


for p, a, b, m, cells, dith in (
    (3, 1, 1, 3, 2, 2),
    (5, 1, 1, 2, 3, 1),
    (5, 1, 1, 2, 3, 3),
    (5, 0, 2, 2, 2, 4),
    (7, 1, 1, 2, 4, 4),
):
    x, g = mean_chi2(p, a, b, m, list(product(range(cells), repeat=m)), list(product(range(dith), repeat=b)))
    assert x <= g
    print(
        'Z_%d, a %d, b %d, m %d, blinder cells %d, dither values %d: mean chi^2' % (p, a, b, m, cells, dith),
        x,
        '<= gamma',
        g,
    )
