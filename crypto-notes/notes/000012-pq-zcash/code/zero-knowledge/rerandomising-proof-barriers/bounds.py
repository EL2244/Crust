# query counts and thresholds of the barriers at q = 2^22 prover and rerandomiser queries
from math import log2 as L

q = 2**22
qs = lambda N, M: (M * (N - 1) + 1) * q + 2 * q
g = lambda N, M: 2 * q / M + q / N
l = lambda M: 2 * q / M


def row(name, N, M, frac, adv):
    Q = qs(N, M)
    print(
        name,
        'logN',
        round(L(N), 2),
        'logM',
        round(L(M), 2),
        'frac',
        round(frac, 4),
        'log q*',
        round(L(Q), 2),
        'log eps',
        round(L(adv), 2),
        'q*/eps',
        round(L(Q / adv), 2),
        'q*/eps^2',
        round(L(Q / adv**2), 2),
        'salt128',
        round(L(Q * q) - 128, 2),
        'salt256',
        round(L(Q * q) - 256, 2),
        'sqrt seed128',
        round((L(Q) - 128) / 2, 2),
        'sqrt seed256',
        round((L(Q) - 256) / 2, 2),
    )


row('general', 2**25, 2**26, g(2**25, 2**26), 1 / 8 / 2**26)
row('local', 2, 2**25, l(2**25), 1 / 8 / 2**25)
for a, b in ((4, 4), (4, 6)):
    row('general M=%dq N=%dq' % (a, b), b * q, a * q, g(b * q, a * q), (1 - g(b * q, a * q)) / (a * q))
row('local M=3q', 2, 3 * q, l(3 * q), (1 - l(3 * q)) / (3 * q))
G = [x / 20 for x in range(21, 400)]
print('grid q*/eps', min((a * a * b / (1 - 2 / a - 1 / b), a, b) for a in G for b in G if 1 - 2 / a - 1 / b > 0))
print('grid q*/eps^2', min((a**3 * b / (1 - 2 / a - 1 / b) ** 2, a, b) for a in G for b in G if 1 - 2 / a - 1 / b > 0))
print('max log q for 2^128', (128 - 8) / 4, 'for 2^256', (256 - 8) / 4)
Q = 2**73
print(
    'extraction error, 256-bit digests',
    round(L(Q / 2**128 + Q * Q / 2**256), 2),
    '384-bit digests',
    round(L(Q / 2**256 + Q * Q / 2**384), 2),
    'inversion 256',
    round(73 - 256, 2),
)
print('log proofs', L(2**26), 'log public runs', L(2**26 * 2**25), 'log gamma0 bound', L(1 / 8 / 2**26) - 1)
for s in (256, 384):
    mu = L(Q * q) - s
    pre = L(2 * 2**mu + 2 ** (47 + 22 - s))
    R = int(-pre - 29 - 1e-9)
    print(
        'sigma',
        s,
        'mu',
        mu,
        'pre',
        round(pre, 6),
        'log R',
        R,
        'inverter calls',
        R + 73,
        'inversion',
        R + 73 - s,
        'log K',
        R - 73 - 3,
    )


def runs(s, seed=None):
    """log2 of the runs covered, rounded down, for s-bit salts and a seed expanded with the oracle."""
    mu = Q * q / 2**s + (Q / 2**seed if seed else 0)
    wi = 2.0 ** (47 + 22 - s) + (2.0 ** (47 - seed) if seed else 0)
    return int(-L(2 * mu + wi) - 29 - 1e-9)


print(
    'margin below 2^128: q*/eps',
    'log',
    128 - L(256 * q**4),
    'q*/eps^2',
    round(2**128 / (3456 * q**5), 2),
    'gone at log q',
    round((128 - L(3456)) / 5, 2),
)
print('sigma 128 mu', L(Q * q) - 128, 'R', 2 ** runs(128))
print('256-bit seed: log R', runs(256, 256), 'at sigma 256,', runs(384, 256), 'at sigma 384')
print('field for the digest, log M R^2 q*:', [26 + 2 * runs(s) + 73 for s in (256, 384)])
pre = 2 * Q * q / 2**256 + 2.0 ** (47 + 22 - 256)
print(
    'forking once: promise',
    L(0.5**2 / Q),
    'bound at R = 2, sigma 256',
    round(L(2 * 2 * Q / 2**256 + 2 * 2**26 * pre), 2),
)
search = lambda logt, s: 2 + 2 * logt - s
print('quantum search at q*, sigma 256', search(73, 256))
for s in (256, 384):
    R = max(r for r in range(runs(s) + 1) if 1 + search(r + 73, s) < -3)
    print('quantum search, sigma', s, 'log R', R, 'with f of twice the length', search(runs(s) + 73, 2 * s))
