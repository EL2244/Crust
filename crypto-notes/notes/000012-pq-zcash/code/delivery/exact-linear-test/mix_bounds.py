# Slack and spread of a mix of unproved clues, and the two read terms of Theorem 6, at the q27 instance.
import numpy as np
from math import *
from instance import mk, lvol

P = mk('q27')
q, k = float(P.q), P.k
h, R1, D, rr = P.hx, P.R1, P.Bv, q / 2 / P.p
# slack of the verdict at the least cube: excess of rho plus three roundings of v over the cube, Chernoff on the sum of
# squares
H = P.Dv / 2
u = np.ones(401) / 401
s3 = np.convolve(np.convolve(u, u), u)
x3 = np.linspace(-3, 3, len(s3)) * H
# radius left after 200,000 for the products with short vectors, over three times their typical norm (printed below)
room = R1 - 200e3


def ch(x, w):
    ex = np.maximum(np.abs(x) - h + P.th * 3, 0) ** 2
    return min(k * np.log2((w * np.exp(t * ex)).sum()) - t * room**2 / log(2) for t in np.linspace(1e-13, 4e-10, 4000))


m = int(rr / (H / 200))
s4 = np.convolve(s3, np.ones(2 * m + 1) / (2 * m + 1))
x4 = (np.arange(len(s4)) - (len(s4) - 1) / 2) * (H / 200)
print('verdict: lg delta1, corner rho %.1f, uniform rho %.1f' % (ch(x3 + rr, s3), ch(x4, s4)))
# spread by the second moment: square root of the mass of S - S plus noise
print(
    'verdict: lg delta2, typical noise %.1f, worst noise %.1f'
    % (lvol(k, (4 * h + 4 * D) / q, (2 * R1 + 400e3) / q) / 2, lvol(k, (4 * h + 4 * D + 16) / q, 4 * R1 / q) / 2)
)
# dithered views: x = rho + rounding of v + Gaussian approximation of the products
rg = np.random.default_rng(1)
N = 200000
sd = sqrt(P.n * 2 / 3 * (P.Du**2 / 12 + P.Db**2 / 12 + 2 * P.sig**2))
print('typical norm of the products in a mix %.0f' % (sd * sqrt(3 * k)))
no = lambda: rg.uniform(-H, H, (N, k)) + rg.normal(0, sd, (N, k))
x = rg.uniform(-rr, rr, (N, k)) + no()
y = x + no() - no()
d = np.sqrt((np.maximum(np.abs(y) - h, 0) ** 2).sum(1))
print('mix passes the least set: share %.4f, max dist/R1 %.2f' % ((d <= R1).mean(), d.max() / R1))
for lev in (7, 11, 64):
    st = q / lev
    ta = rg.uniform(0, st, (N, k))
    print(
        'levels', lev, 'coupled views differ %.3f' % (np.floor((x + ta) / st) != np.floor((y + ta) / st)).any(1).mean()
    )
# whole x: one rounding is uniform on the cube, three have density 3/4 - y^2 there; delta1(L) = E (1 - L P'/P)+
S = np.log2(0.75 - rg.uniform(-0.5, 0.5, (N, k)) ** 2).sum(1)
for l in range(17, 23):
    d1 = np.maximum(0, 1 - 2 ** (l + S)).mean()
    print(
        'whole x: lg Lambda',
        l,
        'delta1 %.3f' % d1,
        'delta1 + read terms at (reads, N):',
        [
            (K, '2^%d' % n, round(float(d1 + 2 * K * sqrt(2 * 2**l / 2**n)), 2))
            for K, n in ((1, 22), (1, 25), (16, 30), (16, 33))
        ],
    )
N, K = 384000, 16
rhs = lambda L, R: min(L * R / (T + 1) + 2 * R * T / (N - K) for T in range(1, 3000))
print(
    'N',
    N,
    'read terms at 16 reads %.3f; least reads with read terms >= 1:' % rhs(1, 16),
    next(R for R in range(1, 999) if rhs(1, R) >= 1),
    'of 2,304 B: %.2f MB' % (2304e-6 * next(R for R in range(1, 999) if rhs(1, R) >= 1)),
)
print(
    'the same with delta1 = 0.25 and eta = 0.01 counted:',
    next(R for R in range(1, 999) if rhs(1, R) + 0.25 + 2 * 0.01 >= 1),
)
