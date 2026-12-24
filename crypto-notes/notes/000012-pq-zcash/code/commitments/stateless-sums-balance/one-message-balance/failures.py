#!/usr/bin/env python3
"""Failure rates of honest parties (D.1 and D.5): wrapped coefficients, rounding, the verifier's tests, giving up.
Also the size of the challenge set (D.2) for every K.

Wraps and rounding errors are computed from exact distributions. The tests on norms treat the noise as Gaussian,
and use the saddle-point approximation to the tail of a quadratic form."""
from math import ceil, comb, e, erfc, exp, log, log2, pi, sqrt
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scheme import SETS, Scheme, d
from inner import INNER

ZETA = np.exp(1j * pi * (2 * np.arange(d) + 1) / d)


def gaussian(width, centre=0.0):
    """Masses of a discrete Gaussian on the integers from -r to r."""
    r = int(14 * width) + 2
    p = np.exp(-(np.arange(-r, r + 1) - centre) ** 2 / (2 * width * width))
    return p / p.sum()


def beyond(p, x):
    """Mass at absolute values of at least x, for masses on the integers from -r to r."""
    r = len(p) // 2
    return p[abs(np.arange(-r, r + 1)) >= x].sum()


def wraps(width, modulus, near, n, tries):
    """The sum of two Gaussian vectors of n coefficients is sent modulo the modulus and read in [-m/2, m/2).
    A search unwraps up to 'tries' coefficients that are read as at least near. Returns the probability of a wrap,
    the probability that the search misses, and the mean number of coefficients that it considers."""
    p = np.convolve(gaussian(width), gaussian(width))
    x = np.arange(len(p)) - len(p) // 2
    read = (x + modulus // 2) % modulus - modulus // 2
    wrapped = p[read != x].sum()
    hidden = p[(read != x) & ((abs(read) < near) | (abs(x - read) > modulus))].sum()
    return n * wrapped, n * hidden + comb(n, tries + 1) * wrapped ** (tries + 1), n * p[abs(read) >= near].sum()


def misround(s):
    """Probability that Rec rounds some digit of the longer edge wrongly, given the true sum of the secrets."""
    noise = np.convolve(gaussian(2 * sqrt(2) * s.eta1), gaussian(2 * sqrt(2) * s.eta1))
    noise = np.convolve(noise, gaussian(2 * s.eta1))
    drop = np.append(np.ones(32) / 32, 0)  # -16 to 15, read as -15.5 to 15.5 after centring
    noise = np.convolve(noise, np.roll(np.convolve(drop, drop), 1))
    # One unit is given away for the fractional part of the encoding.
    return d * sum(rows * beyond(noise, s.q3 / (2 * p) - 1) for rows, p in ((s.l2, s.pw), (1, s.p1), (1, s.p2)))


def tail(lam, mult, bound):
    """Pr[sum of lam_i chi^2 with mult_i degrees of freedom > bound], by the Lugannani-Rice formula."""
    lam, mult = np.asarray(lam, float) / bound, np.asarray(mult, float)
    t = brentq(lambda t: (mult * lam / (1 - 2 * t * lam)).sum() - 1, 0, (1 - 1e-12) / (2 * lam.max()))
    w = sqrt(2 * (t + (mult * np.log1p(-2 * t * lam)).sum() / 2))
    u = t * sqrt((2 * mult * lam ** 2 / (1 - 2 * t * lam) ** 2).sum())
    return erfc(w / sqrt(2)) / 2 + exp(-w * w / 2) / sqrt(2 * pi) * (1 / u - 1 / w)


def flat(factor, n):
    """Pr[the root mean square of n Gaussian coefficients exceeds factor times their width]."""
    return tail([1.0], [n], factor * factor * n)


def challenges(s, count, rng):
    """Spectra |c(zeta)|^2 of challenges that pass both tests of D.2, with the number of candidates drawn so far."""
    gz = abs(np.polyval(s.g[::-1], ZETA)) ** 2
    ix = 1 / s.gx ** 2 if s.K > 2 else 0
    room = s.T ** 2 - (s.Gam * s.beta_f) ** 2 * (1 / s.gf ** 2 + 21 / (s.gk ** 2 * gz.min()))
    drawn = 0
    while count:
        drawn += 1
        c = np.zeros(d)
        c[rng.choice(d, s.tc, replace=False)] = rng.choice([-1, 1], s.tc)
        L = abs(np.fft.fft(c * np.exp(1j * pi * np.arange(d) / d))) ** 2
        L = np.roll(L[::-1], 1)  # in the order of ZETA
        if L.max() > s.Gam ** 2:
            continue
        lam = [L, s.tx ** 2 * L * ix, s.tx ** 2 * L * (1.05 * (s.K - 1) / (gz * s.gk ** 2) + ix)]
        top = 1 / (2 * max(x.max() for x in lam))
        f = lambda t: -t * room - sum(m * np.log1p(-2 * t * x).sum() for m, x in zip((s.l1 + s.m1, s.K - 2, 1), lam)) / 2
        if minimize_scalar(f, bounds=(0, top * (1 - 1e-9)), method='bounded', options={'xatol': top * 1e-9}).fun \
                <= (s.log_dT - 1) * log(2):
            count -= 1
            yield L, gz, drawn


def tests(s, rng):
    """Failure of (V1) for a response that the rejection step lets through, of (V2) for one half, and of (V3)."""
    v1 = v2 = 0
    draws, one = 200, np.ones(d)
    for L, gz, _ in challenges(s, draws, rng):
        v1 += tail(1.75 * s.sg ** 2 + L * 4 ** s.drop / 12, s.m1 * one, (1.05 * s.se) ** 2 * s.m1 * d)
        v2 += tail(s.t1 ** 2 * (2 * s.Gam ** 2 + L), s.l2 * one, (1.11 * s.so) ** 2 * s.l2 * d)
        v2 += tail(s.t1 ** 2 * (2 * s.Gam ** 2 + L) + 0.75 * s.so ** 2 + L * 4 ** s.nu / 12, s.m2 * one,
                   (1.10 * s.sp) ** 2 * s.m2 * d)
    last = s.sg ** 2 * (s.gf ** 2 + gz * s.gk ** 2 + (s.K - 2) * s.gx ** 2)
    v1 = v1 / draws + s.K * flat(1.2, d) + flat(1.05, s.l1 * d) + tail(last, one, (1.2 * s.wx) ** 2 * d)
    return v1, v2 / draws, flat(1.32, d) + flat(1.11, s.l2 * d) + flat(1.10, s.m2 * d)


def adv_retry(s):
    """Chernoff bound on Pr[rms of the rounding error of a uniform C > 156]."""
    x2 = np.arange(-256, 256) ** 2.0
    f = lambda t: np.log(np.exp(t * (x2 - s.keep ** 2)).mean())
    return exp(s.m1 * d * minimize_scalar(f, bounds=(0, 1e-3), method='bounded', options={'xatol': 1e-12}).fun)


if __name__ == '__main__':
    rng = np.random.default_rng(1)
    lg = lambda x: '2^%.1f' % log2(x)
    for name in SETS:
        s = Scheme(name, 2)
        wrap, miss, seen = wraps(2 * sqrt(2) * s.eta1, s.p, ceil(s.near * 4 * s.eta1), s.n3, 3)
        print('%s: sum of the secrets modulo %d wraps %s; the search from %d on sees %.1f coefficients and misses %s'
              % (name, s.p, lg(wrap), ceil(s.near * 4 * s.eta1), seen, lg(miss)))
        print('  Adv: one draw is refused %s, all three %s' % (lg(adv_retry(s)), lg(adv_retry(s) ** 3)))
        print('  log2 of the challenge set, from 300 members at each K:',
              ', '.join('%d: %.1f' % (K, s.lg_ternary + log2(300 / list(challenges(Scheme(name, K), 300, rng))[-1][2]))
                        for K in range(2, 17)))
        for K in (2, 5, 16):
            s = Scheme(name, K)
            near = ceil(2.5 * sqrt(2) * s.t1)
            wrapS, missS, seenS = wraps(s.t1, s.pw, near, s.l2 * d, 2)
            refuse = flat(1.15, s.N3)
            tried = sum(comb(s.n3, i) for i in range(4))
            wrong = log2(tried) + s.N3 * log2(s.pw * sqrt(2 * pi * e) * (1.15 * s.s3 + 32) / s.q3)
            v1, v2, v3 = tests(s, rng)
            rest = miss + misround(s) + refuse + missS + 2 * v2 + v3
            print('  K %d: longer edge: noise %.2f, digit rounded wrongly %s, true sum refused %s, wrong sum accepted 2^%.0f'
                  % (K, s.s3, lg(misround(s)), lg(refuse), wrong))
            print('    S modulo %d wraps %s; the search from %d on sees %.1f coefficients and misses %s'
                  % (s.pw, lg(wrapS), near, seenS, lg(missS)))
            print('    (V1) fails %.4f of the tries, Resp gives up 2^%.1f; (V2) fails %s per half, (V3) %s per pair'
                  % (v1, 4096 * log2(1 - (1 - v1) / s.M), lg(v2), lg(v3)))
            for i in INNER[name]:
                pair = rest + 2 ** i.failure()
                print('    inner edge of degree %d fails 2^%.1f: a pair fails %s, all %d pairs %s'
                      % (i.d, i.failure(), lg(pair), comb(K, 2), lg(comb(K, 2) * pair)))
