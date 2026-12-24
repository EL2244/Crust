#!/usr/bin/env python3
"""Evaluates the constants of Lemmas 1 to 4 and 6 and of Theorems 1 to 3 for the six sets, in floating point, and checks
the conditions on the parameters. Probabilities and counts are held and printed as logarithms to base 2."""

import sys
from math import e, exp, lgamma, log, log2, pi, sqrt
import numpy as np

sys.dont_write_bytecode = True
from sets import d, Q as q, N2, SETS, SIGMA, G_TERMS

roots = np.exp(1j * pi * (2 * np.arange(d) + 1) / d)
g2 = abs(sum(c * roots**i for i, c in G_TERMS)) ** 2  # |g|^2 at each place
N, lq = np.log2(g2).sum() / 2, log2(q)
add = lambda *x: float(np.logaddexp2.reduce(x))
rk = lambda k: sqrt(2 * k / (k - 1))
ball = lambda k, r: (k / 2 * log(pi) - lgamma(k / 2 + 1)) / log(2) + k * log2(r)
err = lambda b: 2 * sum(exp(-2 * (pi * j / b) ** 2) for j in range(1, 9))


def short_elements(r):
    """The number of ring elements of norm at most r."""
    top = int(r * r)
    one, count = np.zeros(top + 1), np.ones(1)
    one[np.arange(int(r) + 1) ** 2] = 2
    one[0] = 1
    for _ in range(d):
        count = np.convolve(count, one)[: top + 1]
    return log2(count.sum())


def rounding(D):
    """The exact distribution of round(q u / D) - Gamma, for one coefficient of a uniform Gamma."""
    h = np.arange(D + 1, dtype=np.int64)
    first, mid = -(-q * (2 * h - 1) // (2 * D)), ((2 * q * h + D) // (2 * D))[:-1]
    lo, hi = mid - first[1:] + 1, mid - first[:-1]
    a = int(max(-lo.min(), hi.max()))
    steps = np.bincount(lo + a, minlength=2 * a + 2) - np.bincount(hi + a + 1, minlength=2 * a + 2)
    return np.arange(-a, a + 1), np.cumsum(steps)[:-1] / q


def link_failure(s):
    """A Chernoff bound on eps_c. A coefficient of res is a rounding error x plus an integer y, from e_1 on a plain row and
    from g e_1 + rep(r) on a word row. Hoeffding's lemma gives E exp(t (x + y)^2) <= E exp(t x^2) exp(k y^2) for each y,
    and Lemma A1(c) of field-challenge-stateless-balance bounds the mean of exp(k |y|^2) for every r."""
    rows = [(s['M'] - 6, rounding(s['kp'][0]), np.ones(d), 0), (6, rounding(s['kw'][0]), g2, d / 4)]
    best = 0
    for t in np.linspace(0.2, 4, 96) / (q / s['kw'][0] / 2) ** 2:
        total = -t * s['br'] ** 2
        for count, (x, p), gain, shift in rows:
            w = p * np.exp(t * x * x)
            k = t + 2 * (t * x[-1]) ** 2 + 2 * t * abs(w @ x / w.sum())
            left = 1 - 2 * k * SIGMA**2 * gain
            total += count * (d * log(w.sum()) - np.log(left).sum() / 2 + k * shift * (gain / left).max())
        best = min(best, total / log(2))
    nd = s['n'] * d
    if s['law'] == 'T':  # a ternary s_1 always meets its bound
        assert s['bs'] ** 2 >= nd
        return best
    r = s['bs'] / SIGMA / sqrt(nd)
    return add(best, nd * (log(r) + (1 - r * r) / 2) / log(2))


def constants(s):
    n, M, sz = s['n'], s['M'], s['sz']
    key = [s['kw']] * 6 + [s['kp']] * (M - 6)
    roster = [s['rw']] + [s['rp']] * 2 if s['k'] == 2 else [s['rw']] * s['nl']
    sl = np.array([r[3] / 1e6 for r in key])
    d0, sf, tau, B = (n + M) * d, sl.max(), rk(4) * s['tau'], rk(16) * s['B']
    V = lambda r: d0 / 2 * log2(2 * pi * e * r * r / d0) + n * d * log2(sz) + d * np.log2(sl).sum()
    V1 = V(sqrt(2) * B) + d0 * log2(1 + err(5 * sqrt(d0) / (B * min(sz, q * sl.min()))))
    dp = 1 + n * d * log2(1 + sqrt(8 / q) * B * sz) + M * d * (log2(1 + sqrt(8 * q) * B * sf) - lq / 2)
    nc = short_elements(tau)
    n1 = nc + log2((d0 + 1) / (2 * d))
    U = [ball(d, 4 * tau * r[3] / 1e4 + d / (2 * sqrt(q))) for r in roster]
    rho = sqrt(n * d / sz**2 + (d / (q * sl) ** 2).sum()) / 2
    bracket = add(V(2 * tau * B + rho) + d * lq, 1 + V(2 * tau * B + sqrt(d * q) * rho) + (1 - n) * d / 2 * lq)
    zero = ball(M * d, B * sf + d * tau * sqrt(M) / (2 * min(r[0] for r in key)) + sqrt(M * d) / (2 * q))
    c = {
        'n_1': n1,
        'V_1': V1,
        'delta_1': n1 + add(0, V1, dp) - 5 * N,
        'delta_2': 2 * n1 + sum(u + 1 for u in U),
        'delta_A': add(V1 - 6 * N, dp),
        'delta_B': 2 * nc + bracket - N2 * d * lq - min(U),
        'delta_op': nc + add(V1 - d0 / 2, dp, zero),
        'eps_W': add(6 * N + d0 * log2(1 + sqrt(8)) - n * d * log2(sqrt(2 * pi) * sz), -d0),
        'eps_c': link_failure(s),
    }
    c['Q term'] = add(c['delta_1'], max(c['delta_2'], log2(815) - N))
    word, d1 = 4 * tau * s['rw'][3] / 1e4, (1 + n + M + s['nl']) * d
    ok = (
        all(w >= r[2] / q for w, r in zip(sl, key))
        and sqrt(2) * B * sf < 1
        and 1 <= tau < sqrt(q)
        and 2 * tau * B * sz < q
        and 2 * B - sqrt(M * d) * max(1 / (2 * r[1] * w) for w, r in zip(sl, key)) >= 2 * sqrt(d0)
        and word < 1
        and d1 <= 5400
        and q > 4 * d
    )
    return c, word, d1, ok


if __name__ == '__main__':
    found = {}
    for (law, k), s in SETS.items():
        c, word, d1, ok = constants(s)
        found.setdefault(law, []).append(c)
        print(law, k, '|', ' | '.join('%s %.2f' % x for x in c.items()))
        print("    4 tau' beta %.4f | d_1 %d | conditions hold: %s" % (word, d1, ok))
    for law, cs in found.items():
        total = lambda name: add(*[c[name] for c in cs])
        print(
            'three',
            law,
            'sets | Theorem 1: setup %.2f, Q term %.3f'
            % (
                add(-133 + log2(3), total('delta_A'), total('delta_B')),
                add(total('delta_1'), max(log2(815) - N, *[c['delta_2'] for c in cs])),
            ),
            '| Theorem 3: delta_op %.2f, Q term %.2f' % (total('delta_op'), log2(815) - N),
        )
    print('Theorem 2: Q^2 term %.2f, Q term %.2f' % (add(-254, -257), -N), end='')
    for keys in (0, 30):  # keys + log2(Q^2 2^-253.8 + Q / N) = 0
        a, b = 2 ** (keys - 253.8), 2 ** (keys - N)
        print(
            ' | oracle terms reach 1 for 2^%d keys at log2 Q %.1f' % (keys, log2(2 / (b + sqrt(b * b + 4 * a)))), end=''
        )
    print()
    # 2^64 requests per key or advert, each with 2^13 passes and fewer than 2^10 queries to other domains
    passes, others = 64 + 13 - N, 2 * (64 + 10)
    print(
        'requests alone, Theorem 2: N_k Q / N is N_k^2 2^%.2f, which is %.2f for 2^30 keys'
        % (passes, 2 ** (60 + passes)),
        '| without passes, the Q^2 term is N_k^3 2^%.1f, which reaches 1 at log2 N_k %.2f'
        % (others - 253.8, (253.8 - others) / 3),
    )
    print(
        'requests alone, Theorem 3: the Q^2 term is n_h^2 2^%.1f, which reaches 1/2 at log2 n_h %.2f'
        % (others - 253.5, (253.5 - others - 1) / 2)
    )
    print('largest k with d_1 <= 5400 at n + M = 24:', max(k for k in range(3, 99) if (25 + 2 * (k - 1)) * d <= 5400))
