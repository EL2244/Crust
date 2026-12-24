#!/usr/bin/env python3
"""chosen.py: an x-coordinate of a point on each curve whose square root loses a carry in its first squaring."""
import math, random
from steps import P384, P521, limbs, right, step

rng = random.Random(1)
square = lambda a, p: pow(a, (p - 1) // 2, p) == 1
root = lambda a, p: pow(a, (p + 1) // 4, p)


def solve(C, a):
    """x with x^3 - 3 x + b = a, if there is exactly one."""
    p, c = C.p, (C.b - a) % C.p
    def mul(u, v):                                      # modulo x^3 = 3 x - c
        w = [sum(u[i] * v[k - i] for i in range(3) if 0 <= k - i < 3) for k in range(5)]
        return [(w[0] - c * w[3]) % p, (w[1] + 3 * w[3] - c * w[4]) % p, (w[2] + 3 * w[4]) % p]
    if square(108 - 27 * c * c, p):                     # the discriminant: a square for no root or three
        return None
    r = [1, 0, 0]
    for bit in bin(p)[2:]:
        r = mul(r, r)
        if bit == "1":
            r = mul(r, [0, 1, 0])
    f, g = [c, p - 3, 0, 1], [r[0], r[1] - 1, r[2]]      # gcd(x^3 - 3 x + c, x^p - x) is linear
    while True:
        while g and g[-1] % p == 0:
            g.pop()
        if not g:
            return -f[0] * pow(f[1], -1, p) % p
        while len(f) >= len(g):
            q = f.pop() * pow(g[-1], -1, p)
            for i, y in enumerate(g[:-1]):
                f[len(f) - len(g) + 1 + i] = (f[len(f) - len(g) + 1 + i] - q * y) % p
        f, g = g, f


def on_curve(C, propose):
    while True:
        a = propose()
        x = a and square(a, C.p) and solve(C, a)
        if x:
            assert (x**3 - 3 * x + C.b - a) % C.p == 0
            return x, a


def propose384():
    """a^2 has t7 + t11 a little below 2^64 modulo 2^64."""
    t = [rng.getrandbits(64) for _ in range(12)]
    t[7] = (-t[11] - (t[11] >> 33)) % 2**64
    return math.isqrt(sum(w << 64 * i for i, w in enumerate(t))) % P384.p


def propose521():
    """The steps start from w = 2 a up to sign, and 2 w^2 = z has a limb 0."""
    p = P521.p
    z = rng.getrandbits(520) & ~(2**52 - 1 << 52 * 5)
    if square(z, p):                                    # 2 is a square; root gives the root that is itself a square
        return root(z * pow(8, -1, p), p)


for C, name, propose in (P384, "lossy384", propose384), (P521, "lossy521", propose521):
    x, a = on_curve(C, propose)
    if C is P521:
        a = min(2 * a % C.p, -2 * a % C.p)
    assert not right(name, limbs(name, a), step(name, limbs(name, a))[0])
    print(f"P-{C.bits} x = {C.i2b(x).hex()}: a point, and the first squaring of its root is wrong")
