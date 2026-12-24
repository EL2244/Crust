from errors import *
from math import comb


# Sets with one point in every stratum, and with t of 64 strata: the largest eps' that keeps 116 bits at zeta, then the
# sample at s - 1 and s.
def best(n, t, mu, k0, A, rho, s, wp, E6=116):
    Q = 2**16
    q = 2**128
    k = k0 * mu
    dl = 128 * mu
    d = k + dl
    r = rho - 1
    i0 = A - d - r
    i8 = -(-i0 // 8) * 8
    rest = (
        F(comb(n, d + rho), comb(A - rho, d)) / Q**rho
        + F(1, q)
        + F(max(k0 + 242, 128 + 128 * ((r + dl) // i8)), q - 2**64)
    )
    left = F(1, 2**E6) - rest
    print(
        'left -lg',
        round(lg(left), 2) if left > 0 else None,
        'draw factor bits',
        round(t * (n // t) / 2**32 * 1.4427, 7),
    )
    for ss in (s - 1, s):
        chk(n, t, mu, k0, A, rho, ss, wp, left * 2**120)


for a in (
    (41 * 1592, 41, 4, 1620, 9910, 2175, 581, 256),
    (61 * 1024, 61, 8, 1620, 17595, 3121, 835, 256),
    (41 * 1592, 41, 4, 1664, 9910, 2287, 611, 256),
    (65536, 40, 4, 1624, 9493, 2393, 640, 256),
    (65536, 59, 8, 1620, 17685, 3218, 860, 256),
):
    best(*a)
