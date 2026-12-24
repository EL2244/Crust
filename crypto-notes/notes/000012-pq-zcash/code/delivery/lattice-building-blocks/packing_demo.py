#!/usr/bin/env python3
"""Packs the tickets of 8 strangers into one element of a small ring, and delivers a seed to each payee.

The modulus, gadget and noise are those of the page. The degree is 64 in place of 2,048, so the instance is
not secure. Like the formulas in the body of the page, the script leaves out the rounding of U and y."""
import random

random.seed(1)
q, d, N = 15 * 2 ** 27 + 1, 64, 8
C = d // N
RADIX, g, DELTA = (1024, 1536, 1280), (1024, 1024 * 1536), (q - 1) // 128


def add(*xs): return [sum(t) % q for t in zip(*xs)]
def scale(n, x): return [n * t % q for t in x]
def sub(x, y): return add(x, scale(-1, y))
def uniform(): return [random.randrange(q) for _ in range(d)]
def short(): return [(random.getrandbits(1) - random.getrandbits(1)) % q for _ in range(d)]
def keep(x): return x[::N]                                    # the bracket [x]
def size(x): return max(min(t, q - t) for t in x)


def move(x, where):
    """Send each X^n to X^where(n)."""
    y = [0] * d
    for n, t in enumerate(x):
        m = where(n) % (2 * d)
        y[m % d] = t if m < d else -t % q
    return y


def rot(x, e): return move(x, lambda n: n + e)                # times X^e
def tau(x, j=1): return move(x, lambda n: n * pow(1 + 2 * C, j % N, 2 * d))
def mul(x, y): return add(*(scale(t, rot(y, n)) for n, t in enumerate(x)))
def dot(xs, ys): return add(*map(mul, xs, ys))
def L(s): return [add(mul(w_t, s), scale(g_t, tau(s))) for w_t, g_t in zip(w, g)]


def split(x):
    """Balanced digits with x = <g, digits> + rest."""
    out, offset = [[], [], []], RADIX[0] // 2 + g[0] * RADIX[1] // 2 + g[1] * RADIX[2] // 2
    for t in x:
        t = (t + offset) % q
        assert t != q - 1, 'stop word'
        for digits, radix in zip(out, RADIX):
            t, low = divmod(t, radix)
            digits.append((low - radix // 2) % q)
    return out[1:], out[0]


def pack(v):
    k = [pow(1 + 2 * C, -j % N, 2 * d) for j in range(N)]
    A = [scale(pow(N, q - 2, q), add(*(rot(v[i], i * k[j]) for i in range(N)))) for j in range(N)]
    B, x, rest = A[-1], {}, {}
    for j in range(N - 1, 0, -1):
        x[j], rest[j] = split(tau(B))
        B = sub(A[j - 1], dot(w, x[j]))
    z = [[add(*(rot(x[j][t], -i * k[j - 1]) for j in x)) for t in (0, 1)] for i in range(N)]
    return B, z, [add(*(rot(rest[j], -i * k[j - 1]) for j in x)) for i in range(N)]


class Payment:
    """A payee's key, and one sender's ticket for it."""
    def __init__(self):
        self.s, self.r, self.delta, self.e2 = short(), short(), short(), short()
        self.b, self.K = add(mul(a, self.s), short()), [add(t, short()) for t in L(self.s)]
        self.k = [random.randrange(128) for _ in range(C)]
        self.u = add(mul(a, self.r), short())
        self.shifted = [add(t, shift, short()) for t, shift in zip(self.K, L(self.delta))]


def run(c):
    """One record under the weight c. Returns each slot's finish and digits."""
    eta = [uniform() for _ in payments]
    v = [add(mul(c, p.u), e) for p, e in zip(payments, eta)]
    U, z, eps = pack(v)
    finishes = []
    for i, p in enumerate(payments):
        def pad(x): return keep(mul(x, sub(rot(U, -i), eta[i])))
        assert v[i] == add(rot(U, -i), dot(w, z[i]), tau(add(*map(scale, g, z[i]), eps[i]), -1))
        s = uniform()
        assert keep(mul(s, v[i])) == keep(add(mul(s, rot(U, -i)), dot(L(s), z[i]), mul(tau(s), eps[i])))
        t = add(mul(add(p.b, mul(a, p.delta)), p.r), p.e2)
        y = sub(add(keep(mul(c, t)), scale(DELTA, p.k)), add(pad(p.delta), keep(dot(p.shifted, z[i]))))
        assert [(x + DELTA // 2) // DELTA % 128 for x in sub(y, pad(p.s))] == p.k
        finishes.append((y, z[i]))
    return finishes


def suspects(first, second):
    """The payees whose key K gives nearly the same y + [<K, z>] on two finishes of slot 0's ticket."""
    def probe(K, y, z): return add(y, keep(dot(K, z)))
    return [j for j, p in enumerate(payments) if size(sub(probe(p.K, *first[0]), probe(p.K, *second[0]))) < DELTA]


a, w = uniform(), [uniform(), uniform()]
payments, c = [Payment() for _ in range(N)], short()
first = run(c)
print('Both packing identities hold in all %d slots, and every payee decodes its seed.' % N)
print('Payees singled out by a second finish of slot 0 under the same weight:', suspects(first, run(c)))
print('The same under a fresh weight:', suspects(first, run(short())))
