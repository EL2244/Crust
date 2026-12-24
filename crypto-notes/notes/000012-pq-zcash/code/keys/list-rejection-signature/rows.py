#!/usr/bin/env python3
"""The evaluated bounds of Theorems 2 to 4 and Proposition 20, in double precision, for the build in signer/.

Bits of a probability are rounded down, and losses are rounded up."""
from math import ceil, comb, exp, floor, log2, sqrt
from scipy.optimize import brentq
from scipy.special import gammaln, logsumexp, log_ndtr
from sets import *

KEYS, FRACTION = 30, 20   # log2 of the keys, -log2 of the fraction phi
PK, LOOPS = 0.31, 1.25     # values used for the pass rate of the filter and the mean number of loops


def exponent(i, nu, o):
    d, k, l1, lk, l2, q, w1, w2 = SETS[i][:8]
    a0, dl = MORE[i][:2]
    u = np.ones(a0) / a0
    p = np.convolve(np.convolve(u, u), u) ** o
    r = np.abs(np.arange(len(p)) - len(p) // 2)
    j = np.arange(1, 60)
    mom = logsumexp(np.log(p[r > 0] / p.sum()) + 2 * np.outer(j, np.log(r[r > 0])), axis=1)
    v1 = np.exp(((mom - (gammaln(2 * j + 1) - gammaln(j + 1) - j * log(2))) / j).max())
    assert r.max() ** 2 / exp((gammaln(119) - gammaln(60) - 59 * log(2)) / 59) < v1   # the support settles j >= 59
    h1 = -log2(p.sum()) / (o - 1) - log2(1 + o * nu * k * v1 * SCALE * w1) / 2
    h2 = log2(dl) - log2(1 + o * nu * k * (dl * dl - 1) / 12 * SCALE * w2) / 2
    return d * (l1 * h1 + l2 * (h2 - log2(q)))


def single(i, de):
    """log2 M at which E(rho - M)_+ = de for a log-normal ratio of mean 1."""
    r = (SETS[i][1] * weight(i) * SCALE) ** 0.5
    lost = lambda m: logsumexp([log_ndtr(r / 2 - m / r), m + log_ndtr(-r / 2 - m / r)], b=[1, -1]) - log(de)
    return brentq(lost, 0.1, 30) / log(2)


here = os.path.dirname(os.path.abspath(__file__))


def table(name):
    """The first table of a saved output, by set."""
    rows = {}
    for r in (l.replace('|', ' ').split() for l in open(os.path.join(here, name))):
        if r and r[0].isdigit():
            rows.setdefault(int(r[0]), r)
    return rows


over, build, rates, keyed = map(table, ('overflow.out', 'signer/tables.out', 'signer/rates.out', 'filters.out'))
USED = {}   # set: delta_0, delta, value used for p_ok
for i in SETS:
    b, r = build[i], rates[i]
    assert float(b[7]) <= 1.07 and b[8] == '2^-14' and float(b[9]) >= SETS[i][10] and float(b[13]) >= 160
    assert float(r[4]) + 5 * float(r[5]) <= LOOPS and float(keyed[i][1]) - 5 * float(keyed[i][2]) >= PK
    d0 = 2.0 ** -float(b[6]) + 2.0 ** -156
    USED[i] = d0, d0 + 2.0 ** -float(over[i][2]) + 2.0 ** -float(b[12]) + 2.0 ** -156, floor(1e4 * (float(r[1]) - 5 * float(r[2]))) / 1e4
    assert USED[i][2] >= 0.0071
down = lambda x: '%.1f' % (floor(10 * x) / 10)
up = lambda x: '%.1f' % (ceil(10 * x) / 10)
LINK = {}
print('set; bits of delta_0 and delta, value used for p_ok; h; linking bits at 1.25 loops; at 8 loops; bits lost at 2^64 signatures;')
print('linking bits over 2^42.5 actions; log2 of the trials with one challenge (continuous Gaussian, mean shift)')
for i in SETS:
    nu, (d0, de, pok) = MORE[i][2], USED[i]
    h = [max((o - 1) * (exponent(i, n, o) - KEYS - FRACTION - 1) / o for o in np.arange(1.01, 2.001, 0.005))
         for n in range(nu + 1)]
    link = lambda n, phi: -log2(2 * (n * phi * de + 2 / pok * sum(comb(n, m) * 8 ** m * 2.0 ** -h[m] for m in range(n + 1))
                                     + 2.0 ** -137 + 2.0 ** -179))
    share = 8 * 2.0 ** 64 * (de + d0) / log(2)
    LINK[i] = [link(n, LOOPS) for n in range(1, nu + 1)]
    print(i, down(-log2(d0)), down(-log2(de)), pok, '|', *map(down, h), '|', *(down(link(n, LOOPS)) for n in range(1, nu + 1)), '|',
          *(down(link(n, 8)) for n in range(1, nu + 1)), '|', up(log2(4 / PK) + share), '|',
          down(link(nu, LOOPS) - 42.5), '| %.1f' % single(i, de))

print()
print('Theorem 4: set; log2 of 4 L; bits of eps_3 per signer; bits of the term for a repeated challenge')
for i in SETS:
    d, k, NL = SETS[i][0], SETS[i][1], SETS[i][9]
    nu, pok = MORE[i][2], USED[i][2]
    h = [max((o - 1) * exponent(i, n, o) for o in np.arange(1.1, 2.001, 0.005)) for n in range(nu + 1)]
    e3 = 2 / pok * sum(comb(nu, n) * 64 ** n * 2.0 ** -h[n] for n in range(nu + 1))
    print(i, up(log2(8 * (9 ** nu + 2 ** nu) / pok)), down(-log2(e3)), down(log2(comb(d, k)) + k - log2(8 * nu * NL)))

print()
print('Set 3: order; bits of spare entropy after 0, 1 and 2 signatures')
for o in (1.01, 1.5, 2):
    print(o, *('%.0f' % exponent(3, n, o) for n in range(3)))

eps_F = lambda q, qc: 13 * q * sqrt(qc) * 2.0 ** -256 + 13 * qc * qc * 2.0 ** -512
eps_G = lambda Q, n, mean: 1.5 * n * sqrt(Q) * 2.0 ** -255 + 4 * Q * sqrt(6 * mean) * 2.0 ** -256
link_G = lambda Q, qc: 2 * eps_G(Q, 2.0 ** 14 * qc, 129 * qc)
print()
print('Terms that grow with the quantum queries: log2 queries; bits of eps_F and of 2 eps_G in Theorem 3 for one action;')
print('the same for 2^42.5 actions; bits of eps_G per key in Theorem 2 at 2^64 signatures; per action in Theorem 4')
for lq in (80, 112, 128):
    Q = 2.0 ** lq
    print(lq, '|', *(down(-log2(f(Q, qc))) + ' |' * (f is link_G) for qc in (1, 2 ** 42.5) for f in (eps_F, link_G)),
          down(-log2(eps_G(Q, 2.0 ** 77, 65 * 2.0 ** 64))), '|', down(-log2(eps_G(Q, 2.0 ** 14, 129))))
print()
print('set; log2 of the queries to each of F and H up to which the two terms sum to less than the least linking bound;')
print('bits of the whole linking bound per action at 2^128 queries, after one signature and after two')
for i in SETS:
    both = lambda lq: eps_F(2.0 ** lq, 1) + link_G(2.0 ** lq, 1)
    print(i, '|', down(brentq(lambda lq: log2(both(lq)) + max(LINK[i]), 1, 250)), '|', *(down(-log2(2.0 ** -b + both(128))) for b in LINK[i]))
