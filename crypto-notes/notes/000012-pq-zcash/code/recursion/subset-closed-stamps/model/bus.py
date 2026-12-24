"""Balance checks for the toy ledger of model.py. Each part of a transaction evaluates its net amounts, vec = {item a: signed amount m},
at a random point g and masks the result. The masks cancel, so the results of a balanced transaction combine to the identity.
A: g*sum(m) modulo a power of two, for a single item.   B: sum(m/(g-a)) modulo a prime.
C: product((g+a)^m) in a binary field.                  D: sum(m*hash(g,a)) modulo a power of two."""

import hashlib, random


def clmul(a, b):
    r = 0
    while b:
        l = b & -b
        r ^= a * l
        b ^= l
    return r


class GF2:
    def __init__(s, n, poly):
        s.n, s.poly, s.low = n, poly, poly ^ (1 << n)

    def mul(s, a, b):
        r = clmul(a, b)
        while r >> s.n:
            r = (r & ((1 << s.n) - 1)) ^ clmul(r >> s.n, s.low)
        return r

    def pow(s, a, e):
        r = 1
        while e:
            if e & 1:
                r = s.mul(r, a)
            a = s.mul(a, a)
            e >>= 1
        return r

    def inv(s, a):
        if a == 0:
            raise ZeroDivisionError
        u, v, g, h = a, s.poly, 1, 0
        while u != 1:
            j = u.bit_length() - v.bit_length()
            if j < 0:
                u, v, g, h, j = v, u, h, g, -j
            u ^= v << j
            g ^= h << j
        return s.mul(g, 1)


class Add:
    zero = 0

    def add(s, a, b):
        return (a + b) % s.q

    def neg(s, a):
        return -a % s.q

    def rand(s, r):
        return r.randrange(s.q)

    def elems(s):
        return range(s.q)

    @property
    def size(s):
        return ((s.q - 1).bit_length() + 7) // 8


class A(Add):
    def __init__(s, bits=205):
        s.q = 1 << bits

    def gamma(s, h):
        return h % s.q

    def gammas(s):
        return range(s.q)

    def phi(s, g, v):
        return g * sum(v.values()) % s.q  # single item: ignores item names


class B(Add):
    def __init__(s, p=2**256 - 189):
        s.q = p
        s.half = 1 << (p.bit_length() - 1)

    def gamma(s, h):
        return s.half + h % (s.q - s.half)

    def gammas(s):
        return range(s.half, s.q)

    def phi(s, g, v):
        return sum(m * pow(g - a, -1, s.q) for a, m in v.items()) % s.q


class C:
    zero = 1

    def __init__(s, n=256, poly=(1 << 256) | 0x425):
        s.F = GF2(n, poly)
        s.n = n
        s.size = (n + 7) // 8

    def add(s, a, b):
        return s.F.mul(a, b)

    def neg(s, a):
        return s.F.inv(a)

    def rand(s, r):
        return r.randrange(1, 1 << s.n)

    def elems(s):
        return range(1, 1 << s.n)

    def gamma(s, h):
        return (1 << (s.n - 1)) | (h % (1 << (s.n - 1)))

    def gammas(s):
        return range(1 << (s.n - 1), 1 << s.n)

    def phi(s, g, v):
        p = q = 1
        for a, m in v.items():
            if m > 0:
                p = s.F.mul(p, s.F.pow(g ^ a, m))
            elif m < 0:
                q = s.F.mul(q, s.F.pow(g ^ a, -m))
        return s.F.mul(p, s.F.inv(q))


class D(Add):
    def __init__(s, bits=205):
        s.q = 1 << bits

    def gamma(s, h):
        return h % (1 << 256)

    def coef(s, g, a):
        return (
            int.from_bytes(
                hashlib.blake2b(g.to_bytes(48, 'little') + a.to_bytes(48, 'little'), digest_size=48).digest(), 'little'
            )
            % s.q
        )

    def phi(s, g, v):
        return sum(m * s.coef(g, a) for a, m in v.items()) % s.q


def total(code, xs):
    r = code.zero
    for x in xs:
        r = code.add(r, x)
    return r


def zero_share(code, m, rng, edges=None):
    rho = [code.zero] * m
    for i, j in (edges if edges is not None else [(i, j) for i in range(m) for j in range(i + 1, m)]):
        r = code.rand(rng)
        rho[i] = code.add(rho[i], r)
        rho[j] = code.add(rho[j], code.neg(r))
    return rho


# ---- variant with masks committed before the values
def _h(*x):
    return int.from_bytes(hashlib.sha256(repr(x).encode()).digest(), 'little')


def pre_commit(salt, mu, rho):
    return _h('C', salt, tuple(mu), rho)


def pre_gamma(Cs, p):
    return _h('G', tuple(Cs)) % p


def pre_online(p, g, net, mu, rho):
    return [(a + b) % p for a, b in zip(net, mu)], (rho + sum(pow(g, i + 1, p) * x for i, x in enumerate(mu))) % p


def pre_verify(p, msgs):
    if len({len(m) for m, _ in msgs}) != 1:
        return False
    return sum(y for _, y in msgs) % p == 0 and all(sum(c) % p == 0 for c in zip(*[m for m, _ in msgs]))
