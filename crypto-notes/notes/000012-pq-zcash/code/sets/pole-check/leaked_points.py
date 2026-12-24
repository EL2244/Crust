# Theorem 3(b, c): a nonzero change to the hint vector c that goes unnoticed by k validators whose secrets r have
# leaked, and is caught by the others; and r from the sketch entry of a column with one occupant.
import random

random.seed(1)
p = 2**61 - 1
h = 64
k = 20
mul = lambda a, b: ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def W(r):
    o = []
    for x in range(h):
        a = (r[0] - x) % p
        n = pow(a * a + r[1] * r[1], p - 2, p)
        o.append((a * n % p, -r[1] * n % p))
    return o


R = [(random.randrange(p), random.randrange(1, p)) for _ in range(k + 5)]
# kernel: residues of prod_i N(Z-r_i)/prod_X (Z-X), N = minimal polynomial over F_p; needs 2k<h
ker = []
for x in range(h):
    nu = 1
    for r in R[:k]:
        nu = nu * (((x - r[0]) ** 2 + r[1] ** 2) % p) % p
    de = 1
    for y in range(h):
        if y != x:
            de = de * (x - y) % p
    ker.append(nu * pow(de, p - 2, p) % p)
ok = lambda r: all(sum(c * w[i] for c, w in zip(ker, W(r))) % p == 0 for i in (0, 1))
print('c+ker passes at leaked points', sum(map(ok, R[:k])), 'of', k, '; at others', sum(map(ok, R[k:])), 'of 5')
# one leaked sketch entry S[y] of a column with one known occupant gives r
r = R[0]
X = 5
P = 2**35 + 123
S = tuple(P * w % p for w in W(r)[X])
n = pow(S[0] ** 2 + S[1] ** 2, p - 2, p)
print('r from one 16-byte sketch entry:', ((P * S[0] * n + X) % p, (-P * S[1] * n) % p) == r)
