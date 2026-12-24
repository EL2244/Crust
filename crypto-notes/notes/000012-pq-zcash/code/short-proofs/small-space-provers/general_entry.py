# first T at which General is entered with untuned parameters (l >= a*/lam + 2); below it the prover holds the trace
import math

for k in (6, 40, 128):
    best = None
    for lam in range(1, 33):
        for l in range(1, 400):
            e = k * 2**lam + 4 * k * k * l
            a = lam
            while 2 ** (a // 2) < (e + 1) ** 2:
                a += lam
            if l >= a // lam + 2:
                if not best or l * lam < best[0]:
                    best = (l * lam, lam, l, a)
                if 2**lam >= k > 2 ** (lam - 1):
                    print('k', k, 'L~k: lgT', l * lam, 'l', l, 'a*', a)
                break
    print('k', k, 'best (lgT,lam,l,a*)', best)


# L = k: least lg k at which General is entered within T <= k^(lg k) and T <= k^sqrt(lg k)
def entered(lk, l):
    k = 1 << lk
    e = k * k + 4 * k * k * l
    a = lk
    while 2 ** (a // 2) < (e + 1) ** 2:
        a += lk
    return l >= a // lk + 2


print(
    'T <= k^(lg k): lg k',
    next(x for x in range(2, 999) if entered(x, x)),
    '| T <= k^sqrt(lg k): lg k',
    next(x for x in range(2, 999) if entered(x, math.isqrt(x))),
)


# Theorem 6 (L = 2, l = lg T): the least lg T with a record of level j > a*, which first appears at T = 2^(j+1)
def open_entry(k):
    for m in range(1, 999):
        e = 2 * k + 4 * k * k * m
        a = 1
        while 2 ** (a // 2) < (e + 1) ** 2:
            a += 1
        if m - 1 > a:
            return m, a


for k in (128, next(k for k in range(128, 999) if k > open_entry(k)[0] + 2 * 128)):
    m, a = open_entry(k)
    print('Theorem 6: k', k, 'a*', a, 'lgT', m, "lg q' below", (k - m) / 2)
# the commitment of Theorem 1 at k = 128: the least a at which 2^a elements of 162 bits outweigh an opening
k = 128
for a in range(1, 64):
    paths = sum(1024 * k * (i + 1) for i in range(a))
    bits = sum(1024 * k * (i + 1) * (i + 25) * 3 * k for i in range(a))
    if 162 * 2**a >= bits:
        print(
            'commitment: a',
            a,
            'lg paths %.1f lg bits %.1f lg table bits %.1f' % (math.log2(paths), math.log2(bits), a + math.log2(162)),
        )
        break
