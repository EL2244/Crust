# How many probe groups a block needs; why one group cannot mix two payload offsets;
# and how a reused mask in the shared join reveals the validator's secret field element r.
from math import exp, factorial, log
import random


def tail(l, k):
    return sum(exp(-l + j * log(l) - log(factorial(j))) for j in range(k, k + 80))


def medmax(h, l):
    k = 1
    while 1 - exp(-h * tail(l, k + 1)) > 0.5:
        k += 1
    return k


# groups: median of the largest term count of a row (no receipts); lst, rc, vec: KB per column list, value receipt,
# vector
print('--groups')
for nm, n, h, r, lst, rc, vec in (
    ('low', 67500, 2**14, 2**-6.957 + 2**-12.9, 0.545, 0.6, 127),
    ('high', 33.75e6, 2**20, 2**-9.992 + 2**-18, 4.4, 0.9, 8000),
):
    for k in (1, 1.5, 2):
        l = n * r * k / h
        ex = h * (l - 1 + exp(-l))
        print(
            nm,
            'epochs',
            k,
            'lam %.3f excess terms %.0f per 8000-value aggregate %.2f rows>=3 %.2f >=4 %.2f median groups %d listsKB %.0f receiptsKB %.0f'
            % (l, ex, ex / n * 8000, h * tail(l, 3), h * tail(l, 4), medmax(h, l), ex * lst, ex * rc),
        )
    li = 8000 * r * 2 / h
    print(' inside one aggregate: excess %.3f' % (h * (li - 1 + exp(-li))))
    for f in (0.01, 0.03, 0.1, 0.5, 1):
        l = n * (2 * r * (1 - f) + f) / h
        g = medmax(h, l)
        print(
            '  share',
            f,
            'lam %.2f groups %d vec KB %.0f P(honest busy probe meets a term) %.2f' % (l, g, g * vec, 1 - exp(-l)),
        )
print('--two payload offsets in one group')
T1, T2 = 2**33, 2**35
R = random.Random(1)
for k in range(1, 9):
    print(k, sum(T2 <= sum(R.randrange(T1, 2 * T1) for _ in range(k)) < 2 * T2 for _ in range(20000)) / 20000)
print('--mask reuse in shared join, p=2^61-1,d=3')
p = 2**61 - 1
z = next(a for a in range(2, 99) if pow(a, (p - 1) // 3, p) != 1)


def mul(a, b):
    o = [0] * 5
    for i in range(3):
        for j in range(3):
            o[i + j] += a[i] * b[j]
    return ((o[0] + z * o[3]) % p, (o[1] + z * o[4]) % p, o[2] % p)


def pw(a, e):
    r = (1, 0, 0)
    while e:
        if e & 1:
            r = mul(r, a)
        a = mul(a, a)
        e >>= 1
    return r


inv = lambda a: pw(a, p**3 - 2)
sub = lambda a, b: tuple((x - y) % p for x, y in zip(a, b))
add = lambda a, b: tuple((x + y) % p for x, y in zip(a, b))
c = lambda x: (x % p, 0, 0)
rnd = lambda: tuple(R.randrange(p) for _ in range(3))
W = lambda r, X: inv(sub(r, c(X)))
ok1 = ok2 = ok3 = 0
for _ in range(20):
    r, s, mu = rnd(), rnd(), rnd()
    m = [rnd() for _ in range(3)]
    d = [sub(sub(mul(mu, W(r, X)), m[X]), sub(W(r, X), m[X])) for X in range(2)]  # same mask for W and mu W
    q = mul(d[0], inv(d[1]))
    ok1 += inv(sub(c(1), q)) == r  # q=(r-1)/r
    # same mask, two attempts: (r-X)(s-X)/(s-r)
    d = [inv(sub(sub(W(r, X), m[X]), sub(W(s, X), m[X]))) for X in range(3)]
    a = mul(add(sub(d[2], add(d[1], d[1])), d[0]), c(pow(2, -1, p)))
    df = inv(a)
    sm = sub(c(1), mul(sub(d[1], d[0]), df))
    ok2 += mul(add(sm, df), c(pow(2, -1, p))) == s
    S = rnd()
    pad = rnd()
    P = 2**33 + 5
    X = 77
    ok3 += add(c(X), mul(c(P), inv(sub(add(add(S, mul(c(P), W(r, X))), pad), add(S, pad))))) == r
print('recovered', ok1, ok2, ok3, 'of 20')
