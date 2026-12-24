#!/usr/bin/env python3
"""The numerical side conditions of sections E and G (Lemmas 7 to 13 and 17, Theorem 4), in double precision, for the six sets."""
from math import comb, exp, log2, sqrt
from sets import *


def conditions(i):
    """(name, value, '<' or '>', the limit used in the text)."""
    d, k, l1, lk, l2, q, w1, w2, J, NL, M, M0 = SETS[i]
    a0, dl = MORE[i][:2]
    m1, n = l1 * d, l2 * d
    s1, s2 = (SCALE * w1) ** -0.5, (SCALE * w2) ** -0.5
    theta = 1 + 2 * sum(exp(-2 * pi ** 2 * s1 ** 2 / q * j * j) for j in range(1, 5))
    eps_c2 = 4 * n + 5 + (d - m1 / 2) * log2(q)
    x = np.arange(q)
    D = np.exp(-np.minimum(x, q - x) ** 2 / (2 * s2 ** 2))
    N = sum(np.roll(D, (2 * j * q + J) // (2 * J)) for j in range(J)) * q / J / D.sum()
    u = np.ones(a0)
    p = np.convolve(np.convolve(u, u), u)
    r = np.arange(len(p)) - len(p) // 2
    ov1 = min(o * np.average(r * r, weights=p ** o) for o in np.arange(1.1, 2.001, 0.005))   # v_e is at least the variance
    return [
        ('log2 eta', log2(4 * (m1 + n)) - 80 * pi ** 2 / log(2), '<', -1120),
        ('Lemma 9(a): one factor', q / J * (1 / (sqrt(2 * pi) * s2) + 1 / (q // J)), '<', 1.65),
        ('Lemma 9(b): theta^m_1', theta ** m1, '<', 1.001),
        ('Lemma 9(c): log2 eps_c^2', eps_c2, '<', -3100),
        ('Lemma 10: p_wr', (dl * (q // dl) / q) ** n, '>', 0.8),
        ('Lemma 10(b): log2 variance', 2 + m1 * log2((3 * a0 / sqrt(q) + 1.5) / a0), '<', -6150),
        ('Lemma 10(c): log2 chi',
         np.logaddexp2(n * log2(2 / J), 1 + m1 * log2((32 * s1 / sqrt(q) + 1.5) / (2.4 * s1))), '<', -4800),
        ('Lemma 13: log2 eps_bad', 32 + log2(comb(d, k) * 2 ** k + 2) + eps_c2 + 1800, '<', -1000),
        ('Lemma 13: (max N)^n', N.max() ** n, '<', 4),
        ('Lemma 17(c): log2 (n_pi / q^(n/2))',
         m1 * log2(3 * a0 / sqrt(q) + 1.5) + n * log2(dl / sqrt(q) + 1.5) - n / 2 * log2(q), '<', -4700),
        ('Lemma 17(c): log2 bad terms',
         1 + np.logaddexp2(m1 * log2(3 * a0 - 2) + n * log2(dl / q), 0) + 2 * n + 2 + (d - m1) / 2 * log2(q), '<', -4600),
        ('Lemma 17(e): log2 bad terms', 2 * n + 8 - m1 / 2 * log2(q), '<', -7000),
        ('Theorem 4: precision',
         max(1 / ov1 + 2 * (k / s1) ** 2, 12 / (1.1 * (dl * dl - 1)) + 2 * (k / s2) ** 2), '<', 0.025),
    ]


print('condition; value in sets 1 to 6; limit; whether all six meet it')
for row in zip(*map(conditions, SETS)):
    name, _, side, limit = row[0]
    values = [r[1] for r in row]
    met = all(v < limit if side == '<' else v > limit for v in values)
    print(name, '|', *('%.5g' % v for v in values), '|', side, limit, '|', 'yes' if met else 'NO')
