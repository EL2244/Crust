"""Lifting the secret U[-4,4] of ML-DSA-65 to a discrete Gaussian of any centre.

Prints checks of the deconvolution lemma with two failing controls, then the bits lost against the width.
Run: python3 ladder-sums-lift.py
"""
from _ladder_lift import *
print('# positivity and exactness')
ok = True
for a in [0.6, 1, 1.5, 2.58, 3.5, 5, 6, 9.2, 13]:
    for c in [0, 0.1, 0.25, 0.5, 0.77, 4.5]:
        r = check(gauss(mpf(a), mpf(c), int(16 * a) + 12), '')
        ok &= r[0] and r[1]
print('log-concave (Gaussian) cases all pass:', ok)
# controls: a law that is not log-concave; and W without the class weights
D = gauss(mpf(2), mpf(-12), 60); E = gauss(mpf(2), mpf(12), 60)
mix = {x: (D.get(x, 0) + E.get(x, 0)) / 2 for x in set(D) | set(E)}
lo, hi = min(mix), max(mix); mix = {x: mix.get(x, mpf(0)) for x in range(lo, hi + 1)}
print('control, two bumps: nu >= 0 ?', check(mix, '')[0], ' least', round(float(check(mix, '')[2]), 4))
G = gauss(mpf(4), mpf(0.3), 80); nu = deconv(G)
print('control, no class weights: least nu', round(float(min(nu.values())), 4))
print('series equals table to 50 digits:', max(abs(ratios(mpf(4), mpf(.3))[r] - M * classes(G)[r]) for r in range(M)) < mpf(10) ** -50)
print('# loss in bits; n coefficients at width a')
print('a  log2(e)  ratio(1536)  r128(1536) r192(1536) order192  r192(2816)  all 2^20 keys r192  all 2^40 keys r192')
for a in [3, 3.5, 4, 4.34, 4.5, 5, 5.5, 5.92, 6, 6.5, 7, 7.5, 8, 8.5, 9, 9.2, 9.5, 10, 11, 12, 12.2, 13]:
    e = -2 * pi**2 * a*a / 81 / log(2)
    r = 1536 * logmax(a) / log(2)
    l1 = loss([(a, 1536)], 128); l2 = loss([(a, 1536)], 192); l3 = loss([(a, 2816)], 192)
    l4 = loss([(a, 1536)], 192, 2**20); l5 = loss([(a, 1536)], 192, 2**40)
    f = lambda x: ('%.3g' % float(x))
    print(a, '%.1f' % float(e), f(r), f(l1[0]), f(l2[0]), (l2[1] if l2[1] == 'inf' else '%.0f' % float(l2[1])), f(l3[0]), f(l4[0]), f(l5[0]))
print('# lower bound for every key distribution at noise deviation a: bits at level 192, and its share of log K at order infinity')
def floor(a, lam, flat=False):
    cs = [mpf(2 * i + 1) / 64 for i in range(32)]; R = [ratios(mpf(a), c) for c in cs]
    best = None; al = mpf(1.05)
    while al < 1e6:
        m = fsum((fsum(x ** al for x in r) / M) ** (1 / al) for r in R) / len(R)
        v = lam / al + (0 if flat else 1536 * log(m) / log(2)); best = v if best is None else min(best, v); al *= 1.04
    return best, log(fsum(max(r) for r in R) / len(R)) / logmax(a)
for a in [4.5, 5, 6]:
    v, s = floor(a, 192); print(a, '%.3g' % float(v), '%.2f' % float(s))
print('control, with the divergence left out (must be near 0):', '%.1g' % float(floor(5, 192, True)[0]))
