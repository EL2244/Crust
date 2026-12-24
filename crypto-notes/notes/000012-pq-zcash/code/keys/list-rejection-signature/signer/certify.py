#!/usr/bin/env python3
"""What section C asks a build to certify, for the tables of tables.py, and a measurement of the device's arithmetic."""
import sys
from math import comb, erfc
from multiprocessing import Pool
from mpmath import iv
from scipy.optimize import minimize_scalar
from scipy.special import logsumexp, log_ndtr
from device import *
from tables import *
from overflow import chord
down = lambda x: '%.1f' % (int(10 * x) / 10)


def lemma11(b):
    """Bits of the first term and of the whole bound, in double precision. A sum over |x| > t is at most the integral from t."""
    ln = np.log(b.N)
    f = lambda g: g * log(g) - (g + 1) * log(g + 1) - g * log(b.M0 / 256) + g * (b.m1 * np.log1p(b.e1) + b.n * np.log1p(b.e2)) + b.n * (logsumexp((g + 1) * ln) - log(b.q))
    first = minimize_scalar(f, bounds=(1, 5000), method='bounded').fun
    tails = [log(2 * m) + log_ndtr(-(t - 2 * b.k) / s) for m, t, s in ((b.m1, b.t1, b.s1), (b.n, b.t2, b.s2))]
    return -first / log(2), -logsumexp([first] + tails) / log(2)


def wrap(b):
    """The pick adds in 16 bits, and finds g modulo one prime. Returns the norm of g below which no sum wraps, and bits of the mass that wrapping adds to the overflow term."""
    u, f = weight(b.i) * SCALE / 1024, b.filter
    top, x, Y = f[0] * u, [v * u for v in f[2:12]], [v * u for v in f[12:]]
    lim = (2 ** 15 - 1 - b.k / 2) / 2 ** FRAC * log(2) / sqrt(b.k)
    om = np.linspace(1e-3, 0.999, 4000) / (2 * (top + x[9]))
    tail = lambda r: (chord(lambda t: -np.log(1 - 2 * om * (top + t)) / 2, x, Y, b.d) - om * r * r).min()
    most = log(b.R / 2 ** UNIT + 2)
    terms = [most + tail(lim), tail(lim - sqrt(b.k) * (top + x[9]))]
    terms += [most + log(4 * b.d) - (PRIMES[0] // 2 - 4 * b.k * m) ** 2 / (8 * m * s * s) for m, s in ((b.lk * b.d, b.s1), (b.n, b.s2))]
    return lim, -logsumexp(terms) / log(2)


def precision(b):
    """A bound on eta_s from the number of truncations. Constants are checked in interval arithmetic, and the ranges of integers by their worst cases."""
    iv.prec = 600
    z = lambda w: iv.sqrt(iv.pi * 2 ** 28 / (w * iv.log(2))) * iv.mpf([1, 1 + mpf(2) ** -1000])
    K = (iv.mpf(b.q) / b.J) ** b.n * iv.mpf(2) ** (33 * b.m1 + 32 * b.n - b.ke) * 256 / b.M0 / z(b.w1) ** b.m1 / z(b.w2) ** b.n
    inside = lambda v, x: v <= x.a and x.b <= v + 1
    assert inside(b.kw, K) and 2 ** 222 <= b.kw < 2 ** 223
    assert all(v == 2 ** 223 if n == 0 else inside(v, iv.exp(iv.log(2) * (223 - iv.mpf(n * 16 ** j) / 2 ** 28))) for j, t in enumerate(b.exp2) for n, v in enumerate(t))
    off = iv.mpf(b.k * b.filter[1] * weight(b.i)) / 2 ** 38
    for t, u in list(enumerate(b.up)) + [(~t, u) for t, u in enumerate(b.down)]:
        x = iv.exp(iv.log(2) * (UNIT - iv.mpf(2 ** (STEP + 1) * t - b.k) / 2 ** (FRAC + 1) - off))
        assert (u == b.R or u >= x.b) and u <= x.a + 1
    (p0, p1), far = PRIMES, b.t2 + 2 * b.q // b.J
    grow = lambda x, p: x + 8 * 0.51 * p                                    # a transform's output
    sums = b.d * (p0 / 2 + b.l1 * grow(2 ** 16, p0) * p0 / 2 ** 33)          # an inverse transform's output
    assert sums < 2 ** 31 and (b.q // 2 * b.t1 * b.m1 + sums) / p0 + 1 < p1 / 2 - 2 * sums * p1 / 2 ** 33 and sums / 2 ** 33 < 0.14
    assert 2 * b.k < 128 and b.k * max(b.delta // 2 + 1, 3 * b.a0 // 2) < 2 ** 15 and b.t1 + 2 * b.k < 2 ** 15 and b.zlo << b.zbits < 2 ** 15 - 1
    assert b.w1 * b.m1 * b.t1 ** 2 + b.w2 * b.n * far ** 2 < 2 ** 58
    m = b.m1 + b.n
    a = Fr(m + m // 16, 2 ** 207)                 # the product of the weights, rounded down
    c = Fr(8, 2 ** 222) + Fr(7, 2 ** 221)         # a power of two times a constant, rounded down
    p = Fr(b.R, 2 ** 224)                         # the point of the pick
    return -log2(max((1 + p) / (1 - a) - 1, 2 * c + p + Fr(2, 2 ** 192)))


def measured(i):
    """The largest relative errors of the quotients that the emulated device compares, against 400-bit values."""
    S, n, worst, count = Scheme(i, 'blake3'), 0, [0, 0], [0, 0]
    e, fast = firmware(i, 'blake3', flags='-DOPERANDS', name='_operands'), host(i, 'blake3')
    while count[0] < 600:
        a, inp, _ = case(S, n, fast)
        n, S.log = n + 1, []
        S.sign(**a)
        out = em.run(e, inp)['out']
        for j, (kind, exact) in enumerate(S.log):
            den, num = (int.from_bytes(out[60 * j + o:60 * j + o + 28], 'little') for o in (0, 28))
            got = mpf(num) / den * mpf(2) ** struct.unpack_from('<i', out, 60 * j + 56)[0]
            worst[kind], count[kind] = max(worst[kind], abs(got / exact - 1)), count[kind] + 1
    return '%d %d %s %d %s' % (i, count[0], down(-mp.log(worst[0], 2)), count[1], down(-mp.log(worst[1], 2)))


if __name__ == '__main__':
    print('set e_1 e_2 t_1 t_2, bits of the first term of Lemma 11 and of its whole bound | kappa phi_0 M n_T | norm limit on g, bits of its added mass | bits of eta_s |')
    print('largest P_1 times 2.4 sigma_1, largest probability of w times J, bits of the distance of one challenge from uniform')
    for i in SETS:
        b = build(i, 'blake3')
        short = log2(comb(b.d, b.k - 1)) + (b.part - 8 * (b.d == 256) + 384) * log2((b.k - 1) / b.d)
        print(i, '%.3g %.3g' % (b.e1, b.e2), b.t1, b.t2, *map(down, lemma11(b)), '| %.4f 2^-%d %.8f %d |' % (b.kappa + 5e-5, UNIT, b.R / b.L / 2 ** UNIT, b.nT),
              '%.2f %s' % (wrap(b)[0], down(wrap(b)[1])), '|', down(precision(b)), '| %.4f %.4f' % (b.cdf[1] * 2.4 * b.s1 / 2 ** 32, b.wmax), down(-short))
    print('\nset, weight tests and bits of their largest relative error, ratio tests and theirs')
    with Pool(4) as p:
        print(*p.map(measured, SETS), sep='\n')
