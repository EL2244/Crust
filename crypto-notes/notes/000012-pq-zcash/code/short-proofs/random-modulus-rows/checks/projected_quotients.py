# Floating-point counts: the test on polynomial multipliers at 62 strata; the test on projected quotients (one more
# round) at k = 13,312.
from math import lgamma, log, log2, ceil, e

lC = lambda n, j: (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2) if 0 <= j <= n else -1e18
lf = lambda m: lgamma(m + 1) / log(2)
n = 63488
k = 13312
t = 62
# errors rounded down
for A in (18364, 18365, 18366, 18367):
    for m in range(1676, 1686):
        if A >= k + 3 * m:
            e1 = (m + 1) * (32 - log2(38)) - lC(n, k + 2 * m + 1) + lC(A - m - 1, k + m)
            if 110 < e1 < 130:
                print(
                    'multipliers A',
                    A,
                    'm',
                    m,
                    'e1 %.2f zeta %.3f pts %.3f g %d A/k %.3f'
                    % (
                        int(e1 * 100) / 100,
                        int((128 - log2(1664 + 16 * m)) * 1000) / 1000,
                        int(t * log2(n / (A - 1)) * 1000) / 1000,
                        4 * (k + m),
                        A / k,
                    ),
                )


# projected quotients, s=1, n=Q=2^16, c=c'=8, r0=7
def F(k, t, wp, E1=119.46, Eg=113.2, e7=110.952, n=65536):
    lq = 16
    d = k - 1
    A = int(n * 2 ** (-e7 / t)) + 1
    Ab = A - d
    b = lambda v: lC(n, d + v) - lC(A - v, d)
    rho = next((v for v in range(1, Ab + 1) if b(v) - lq * v <= -(Eg + 2.5)), None)
    if rho is None or A < k + rho - 1:
        return None
    r = rho - 1
    ep = Eg + 1.5  # eps'=eps''; sum 2*2^-1.5+2^-2.5<1, last term e*2^-128
    out = {}
    for name, cap in (('long', ep), ('short', None)):
        xs = []
        for m in list(range(0, 60)) + list(range(60, r + 1, max(1, r // 200))):
            for p in (
                list(range(0, 60))
                + list(range(60, r - m + 1, max(1, r // 200)))
                + list(range(max(0, r - m - 40), r - m + 1))
            ):
                if p + m > r:
                    continue
                j = min(2 * p + 1, Ab - m)
                if j <= p:
                    continue
                L = lq * (2 * p + 1 - j) + 1e-4 + lC(n, d + j) - lC(A - m, d + j)
                pr = log2(e) - lq * (p + m) + m * log2(n) - lf(m)
                xs.append(L + (min(pr, -cap) if cap else pr))
        Ls = max(xs) + 2 * log2(r + 1)  # largest sampled type times the number of types
        pair = 2 * (Ls + ep) + E1 + 1
        if name == 'long':
            split = max(lq * v + b(v + 2) for v in range(0, min(r, Ab - 2) + 1)) + 1 + ep + E1 + 1
            ee = max(ceil((pair + log2(d + 2 * r + 1400)) / 16), ceil((split + log2(1400)) / 16), r + 1)
            out[name] = 2 * ee
        else:
            l1 = ceil(pair / (128 - log2(d + 2 * r + wp + 1)))
            l2 = 0
            for v in list(range(0, min(r, Ab - 2) + 1, 25)) + [min(r, Ab - 2)]:
                best = min(
                    ceil(
                        (lq * v + lC(n, d + j) - lC(A - v - 2, Ab - j) + ep + E1 + 14)
                        / (128 - log2(max(j - 2, 1) + wp))
                    )
                    for j in range(v + 2, min(Ab, v + 4) + 1)
                )
                l2 = max(l2, best)
            out[name] = 16 * max(l1, l2)
            out['l1l2'] = (l1, l2)
    return A, r, out


per = 3418 - 64
base = 313796 - 16 * 854 - 60 * per  # the first set of table.py less its answer and its 60 columns
for t in range(53, 61):
    x = F(13312, t, 256)
    if x:
        print(t, x, 'bytes long', base + t * per + x[2]['long'] + 4, 'short', base + t * per + x[2]['short'] + 4)
