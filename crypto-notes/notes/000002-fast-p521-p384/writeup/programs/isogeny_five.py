#!/usr/bin/env python3
"""Multiplication by 5 on P-521 as a 5-isogeny and its dual, in a form that can be repeated: checked against the group law and counted.
M products, S squares, C products by constants of full size. "python3 isogeny_five.py wrong" changes one constant and must fail."""
import random, sys
p = 2**521 - 1
b = 0x051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
inv = lambda v: pow(v, -1, p)
sqrt = lambda v: pow(v, (p + 1) // 4, p)
issq = lambda v: pow(v, (p - 1) // 2, p) == 1
h2, h4 = inv(2), inv(4)

def add(P, Q, a):
    l = ((3 * P[0]**2 + a) * inv(2 * P[1]) if P == Q else (Q[1] - P[1]) * inv(Q[0] - P[0])) % p
    x = (l * l - P[0] - Q[0]) % p
    return x, (l * (P[0] - x) - P[1]) % p

# The kernel: the roots in the field of the fifth division polynomial. Polynomials are lists, low coefficients first.
def mul(f, g):
    r = [0] * (len(f) + len(g) - 1)
    for i, u in enumerate(f):
        for j, v in enumerate(g): r[i + j] = (r[i + j] + u * v) % p
    return r
def sub(f, g):
    r = [((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % p for i in range(max(len(f), len(g)))]
    while r and r[-1] == 0: r.pop()
    return r
def rem(f, g):
    while len(f) >= len(g): f = sub(f, [0] * (len(f) - len(g)) + mul([f[-1] * inv(g[-1])], g))
    return f
def kernel(a, b):
    f, psi3 = [b, a, 0, 1], [-a * a, 12 * b, 6 * a, 0, 3]
    q = [-8 * b * b - a**3, -4 * a * b, -5 * a * a, 20 * b, 5 * a, 0, 1]            # psi4 = 4 y q
    psi5 = sub(mul([32], mul(q, mul(f, f))), mul(psi3, mul(psi3, psi3)))
    r = [1]
    for bit in bin(p)[2:]:
        r = rem(mul(r, r), psi5)
        if bit == '1': r = rem([0] + r, psi5)
    g, r = psi5, sub(r, [0, 1])
    while r: g, r = r, rem(g, r)
    assert len(g) == 3
    return mul([inv(g[2])], g)

# The model is scaled so that the kernel's abscissas are nu +- w0 / 2 with nu = +-1; on the image curve they are -5 nu +- w1 / 2.
h = kernel(-3, b)
sig, pi = -h[1] % p, h[0]
nu = 1 if issq(sig * h2 % p) else -1
u2 = sig * h2 * nu % p                                       # x = u2 x_model
am, bm = -3 * inv(u2)**2 % p, b * inv(u2)**3 % p
th = (sig * sig - 4 * pi) * inv(u2)**2 % p; w0 = sqrt(th); assert w0 * w0 % p == th
n = (48 * am * inv(th) + 12 + 144 * inv(th)) * inv(12) % p   # n = c - 1/c for the parameter c of Tate's form; t0 = n - 11 is the parameter of X0(5)
assert (th * (n * n + 4) - 144) % p == 0
t0 = n - 11; w1 = w0 * t0 * inv(sqrt(5)) % p
e0, e1 = th * (n + 4) * h2 % p, w1 * w1 * (125 * inv(t0) + 15) * h2 % p
if len(sys.argv) > 1: e1 += 1

class Count:
    def __init__(s): s.M = s.S = s.C = 0
    def m(s, u, v): s.M += 1; return u * v % p
    def s(s, u): s.S += 1; return u * u % p
    def c(s, k, u): s.C += 1; return k * u % p

def step(k, S, N, Z, nu, w0, e0):
    "One isogeny. S = 2 (X - nu Z^2) and N = 2 Y; A, B = (S +- W) / 2 are X less the kernel's abscissas, and H = A B"
    T = k.s(Z); W = k.c(w0, T); w = k.s(W); H = (k.s(S) - w) * h4 % p
    r = 5 * H + k.m(T, 6 * nu * S + k.c(e0, T))
    g = k.s(N); Ar, Br = k.m((S + W) * h2, r), k.m((S - W) * h2, r)
    return k.m(H, 3 * g - Ar - Br) + 2 * k.m(w, g), k.m(N, k.m(Ar - g, Br - g)), k.m(Z, H)

ok = True
for _ in range(20):
    x = random.randrange(p)
    while not issq((x**3 + am * x + bm) % p): x = random.randrange(p)
    P = x, sqrt((x**3 + am * x + bm) % p); R = P
    for _ in range(4): R = add(R, P, am)
    Z = random.randrange(1, p); X, N = P[0] * Z**2 % p, 2 * P[1] * Z**3 % p; k = Count()
    S, N, Z = step(k, *step(k, 2 * (X - nu * Z * Z), N, Z, nu, w0, e0), -5 * nu, w1, e1); Z = 5 * Z
    ok &= (S * h2 + nu * Z * Z - R[0] * Z**2) % p == 0 and (N - 2 * R[1] * Z**3) % p == 0
print(f'{k.M}M + {k.S}S + {k.C}C = {k.M + k.S + k.C}', 'ok' if ok else 'FAIL')
sys.exit(not ok)
