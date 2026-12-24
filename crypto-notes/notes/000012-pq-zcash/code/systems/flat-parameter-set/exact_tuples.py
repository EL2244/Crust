# Errors of the random-modulus test, in exact arithmetic. NA finds rho and s for each tuple.
# In a tuple, l is the number of points, d the degree cap of the monomials, E6 the target for -log2 eps_6,
# and w/2^32 the allowance for bias in drawing one point. The first two tuples are those of F4;
# the last two open fewer points, for a last error of 2^-108.7.
# eps' is a free parameter: lowering it lowers eps_6 and raises eps_1. The first table takes the largest eps'
# that meets E6, and the second takes the slightly smaller values of F4.
# varpi is the factor 1 + A/(floor((A - Delta)/2) + 1).
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from math import comb, log2, ceil
from fractions import Fraction as F
from payment_proof import NA


def lgf(x):
    x = F(x)
    s = x.denominator.bit_length() - x.numerator.bit_length() + 70
    return s - log2((x.numerator << s) // x.denominator) if s >= 0 else s - log2(x.numerator // (x.denominator << -s))


def ex(a, chosen=None):
    k0, mu, t, l, A, rho, s, wp, E6, w = a
    Q = 65536
    q = 2**128
    k = k0 * mu
    dl = 128 * mu
    d = k + dl
    m = rho - 1
    i8 = 8 * ceil((A - d - m) / 8)
    b = lambda v: F(comb(l, d + v), comb(A - v, d))
    bs = [b(rho)]
    for v in range(rho - 1, rho - 200, -1):
        bs.append(bs[-1] * F(d + v + 1, l - d - v) * F(A - v - d, A - v))
    tail = bs[-1] * rho
    fx = bs[0] / Q**rho + F(1, q) + F(max(k0 + 242, 128 + 128 * ((m + dl) // i8)), q - 2**64)
    ep = chosen or F(1, 2**E6) - fx
    if not (ep > 0 and A - d - m >= 16 and 2 * s + t <= k):
        return a, 'FAIL', round(lgf(fx), 2)
    col = F(wp, q) ** s + F(comb(d + dl + 2 * m + s - 1, s), q**s)
    e1 = col * (Q * (sum(bs) + tail) / (Q - 1) / ep) ** 2
    if chosen:
        return a, round(lgf(ep), 2), round(lgf(e1), 2), round(lgf(fx + ep), 3)
    return (
        a,
        round(lgf(e1), 2),
        round(lgf(ep), 2),
        round(lgf(F(A - 1, l) ** t * (1 + F(w, 2**32)) ** t), 3),
        round(1 + A / ((A - k - 97) // 2 + 1), 2),
    )


TUPLES = [
    (k0, mu, t, 65536, A, *NA(k0, mu, A, 256, 119.5, 116), 256, 116, 128)
    for k0, mu, t, A in ((1624, 4, 40, 9493), (1620, 8, 59, 17685), (1624, 4, 39, 9495), (1620, 8, 57, 17475))
]
print("Largest eps': (k_0, mu, t, l, A, rho, s, d, E6, w), -log2 eps_1, -log2 eps', -log2 eps_7, varpi")
for a in TUPLES:
    print(*ex(a), flush=True)
print("The eps' of F4: tuple, -log2 eps', -log2 eps_1, -log2 eps_6")
for a, bits in zip(TUPLES, (122, 117.4)):
    print(*ex(a, F(2.0**-bits)), flush=True)
