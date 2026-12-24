# Range in which the streaming proof holds the trace, and its exact length; range of the one-polynomial bound; Base
# calls.
from math import log2, ceil, comb
from functools import lru_cache
import sys

sys.setrecursionlimit(100000)


def clg(x):
    return (x - 1).bit_length()


def par(k, lam, l):
    L = 1 << lam
    m = l * lam
    e = k * L + 4 * k * k * l
    a = lam * (-(-2 * clg((e + 1) ** 2) // lam))
    Del = 1 << clg(2 * L * e)
    dl = (2 * l * l + 2) * ceil(log2(log2(4 * k))) + clg(m) + 5
    R = lambda j: 2 * 4**j * (l * l + 2) * (j * lam + 2) + dl * (j * lam + 1)
    return L, m, e, Del, a, dl, R


k = 128
print(
    'General first runs at (lgT,lam,l)',
    min((l * lam, lam, l) for lam in range(1, 80) for l in range(1, 120) if l * lam >= par(k, lam, l)[4] + 2 * lam),
)


def update(k, lam, J):  # lg of the update bound with top job J, constants 1
    L, m, e, Del, a, dl, R = par(k, lam, J)
    w = a + log2(L + 1)
    om = sum(log2(R(j) + 1) for j in range(1, J + 1))
    return om + 2 * log2(J) + lam + 3 * log2(R(J)) + w


# exact proof length (field elements, per unit s), unpadded
def exact(k, lam, l):
    L, m, e, Del, a0, dl, R = par(k, lam, l)
    D = m * int(log2(4 * k)) ** 2

    @lru_cache(None)
    def B(j, a, n):
        if j == 0:
            return (m * 3 + 2 + n * (m * (D + 2) + 1) * 2, 1 + m + n * m)
        if a <= a0:
            s = B(j - 1, a + lam, n)
            return (2**a * (L + 1) + s[0], 1 + s[1])
        r = (a - a0) // lam
        own = (L + 1) * (Del + 1 + r * (L * Del + a * (D + 2) + 1) + 2**a0) + (r + 1) * 2 * (a * (D + 2) + 1)
        s = B(j - 1, a + lam, n)
        t = B(j, a - lam, n + r + 1)
        return (own + s[0] + t[0], r * (2 + a) + 3 + (r + 1) * a + 1 + s[1] + t[1])

    return B(l, 0, 0)


res = []
for lam in range(1, 30):
    for l in range(2, 140 // lam + 1):
        L, m, e, Del, a0, dl, R = par(k, lam, l)
        if m < a0 + 2 * lam or (m - a0) // lam > 22:
            continue
        p, co = exact(k, lam, l)
        M = 162 if m <= 162 else 486
        res.append((m, lam, l, round(log2(p), 1), round(log2(p * M), 1), round(log2(co), 1)))
print('columns: lgT, lam, l, lg elements, lg bits, lg coins')
print('first with elements < T', min(x for x in res if x[3] < x[0]))
print('first with bits < T', min(x for x in res if x[4] < x[0]))
print('lgT = 101', [x for x in res if x[0] == 101])
# L = k, T = k^sqrt(lg k): largest lg k at which the update bound is at least T
print(
    'update bound at least k^sqrt(lg k) up to lg k =',
    max(lk for lk in range(5, 900) if update(1 << lk, lk, int(lk**0.5)) >= lk**1.5),
)


# the number of Base calls is a Catalan number
@lru_cache(None)
def Bc(j, r):
    return 1 if j == 0 else Bc(j - 1, r + 1) + (Bc(j, r - 1) if r > 0 else 0)


print('Catalan', all([Bc(n, 0) == comb(2 * n, n) // (n + 1) for n in range(12)]))
