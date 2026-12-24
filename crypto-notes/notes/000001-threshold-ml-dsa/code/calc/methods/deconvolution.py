#!/usr/bin/env python3
"""Splits a discrete Gaussian D into U[-4,4] plus an independent offset, and prices the error.
Run: python3 deconvolution.py   (needs mpmath; seconds)

W(x) = D(x) / (9 p[x mod 9]) is uniform modulo 9. The offset nu has U * nu = W exactly if it is nonnegative.
The script checks both facts in exact-enough arithmetic, and prints the bits lost over 2,816 coefficients
at a target advantage of 2^-192, by the ratio bound and by the best Renyi order. A second table takes the worst of 17 centres
and sets the closed bounds of Lemma 8 in proofs/ladder-lemmas.md beside it. The last lines are controls:
without the rescaling the convolution misses D, and a mixture of two distant Gaussians gives a negative offset."""
from mpmath import mp, mpf, exp, log, pi, sqrt
mp.dps = 120
N, LAM, R = 2816, 192, 400

def split(sigma, centre, rescale=True, second=None):
    xs = range(-R, R + 1)
    d = {x: exp(-(x - centre) ** 2 / (2 * sigma ** 2)) for x in xs}
    if second is not None: d = {x: v + exp(-(x - second) ** 2 / (2 * sigma ** 2)) for x, v in d.items()}
    z = sum(d.values()); d = {x: v / z for x, v in d.items()}
    p = [sum(v for x, v in d.items() if x % 9 == r) for r in range(9)]
    w = {x: v / (9 * p[x % 9]) if rescale else v for x, v in d.items()}
    nu, lo = {}, -R
    for x in xs:
        if x <= centre: nu[x + 4] = nu.get(x - 5, 0) + 9 * (w[x] - w.get(x - 1, 0))
    for x in reversed(xs):
        if x - 5 > centre + 4 - 9 and x - 5 not in nu: nu[x - 5] = nu.get(x + 4, 0) - 9 * (w[x] - w.get(x - 1, 0))
    err = max(abs(sum(nu.get(x - j, 0) for j in range(-4, 5)) / 9 - w[x]) / w[x] for x in range(-60, 61))
    return p, min(nu[y] for y in range(-60, 61)), err

def bits(p):
    ratio = N * log(max(9 * v for v in p), 2)
    best = min((LAM / mpf(a) + N * log(sum((9 * v) ** a for v in p) / 9, 2) / a, a) for a in [2 ** (k / 4) for k in range(4, 280)])
    return ratio, best

def classes(sigma, centre):
    p = [sum(exp(-(x - centre) ** 2 / (2 * sigma ** 2)) for x in range(r - 90, 91, 9)) for r in range(9)]
    return [v / sum(p) for v in p]

def closed(sigma):
    """The distance, and the bits lost by the factor and by the best order, with e = 2 r + 4 r^4 on each coefficient."""
    r = exp(-2 * pi ** 2 * sigma ** 2 / 81); e = 2 * r + 4 * r ** 4; c = N * e ** 2 / 2 / log(2)
    a = max(sqrt(LAM / c), 1)
    return N * e / 2, N * e / log(2), c * a + LAM / a

if __name__ == "__main__":
    print("sigma centre  min nu >= 0  convolution exact  2 exp(-2 pi^2 s^2/81)  bits by ratio  bits by Renyi (order)")
    for s in [4, 4.5, 5, 5.5, 6, 7, 8, 10, 12, 13]:
        for c in [0, 0.5, 0.3]:
            p, m, err = split(mpf(s), mpf(c)); r, (b, a) = bits(p)
            print(s, c, m >= 0, err < mpf(10) ** -100, mp.nstr(2 * exp(-2 * pi ** 2 * s ** 2 / 81), 3), mp.nstr(r, 3), mp.nstr(b, 3), round(a))
    print("sigma  worst centre: bits by ratio, by Renyi (order)  closed bounds: distance, bits by factor, by Renyi  (192 or more: void)")
    for s in ["3", "3.24", "3.25", "3.5", "3.9", "3.91", "4", "5", "5.5", "5.7", "5.71", "6", "7"]:
        ps = [classes(mpf(s), mpf(k) / 32) for k in range(17)]
        r = max(N * log(9 * max(p), 2) for p in ps)
        b, a = min((LAM / a + N * max(log(sum((9 * v) ** a for v in p) / 9, 2) for p in ps) / a, a)
                   for a in [1 + mpf(2) ** (mpf(k) / 4) for k in range(-8, 70)])
        print(s, mp.nstr(r, 4), mp.nstr(b, 4), mp.nstr(a, 3), *(mp.nstr(x, 4) for x in closed(mpf(s))))
    _, m, err = split(mpf(4), mpf(0), rescale=False); print("control, no rescaling: convolution error", mp.nstr(err, 2))
    _, m, err = split(mpf(2), mpf(0), second=mpf(-14)); print("control, two modes: min nu >= 0 is", m >= 0)
