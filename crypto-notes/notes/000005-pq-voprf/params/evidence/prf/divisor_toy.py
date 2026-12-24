# Key recovery for x -> (k + x)^g when g = n C with n small: about g / (2 d(n) Q) guesses instead of g / Q.
# Query k at the points b eta^-i zeta (zeta^n = 1). With X = the order-C part of k eta^i / b, products of e symbols
# give chi(X^e - 1) for every divisor e of n, so X^e and X^-e are all targets in the group of order C.
import random, sys, math, sympy
n, m, runs = 7680, 4, int(sys.argv[1]) if len(sys.argv) > 1 else 24
random.seed(1)
C = sympy.nextprime(1 << 24); l = (1 << 44) + 1
while not (sympy.isprime(l) and sympy.isprime(l * n * C + 1)): l += 2
p, g = l * n * C + 1, n * C
G = sympy.primitive_root(p); eta, zeta = pow(G, l * n, p), pow(G, l * C, p)
chi = lambda z: pow(z % p, g, p)
divs = sympy.divisors(n); tot = 0
for _ in range(runs):
    k = random.randrange(1, p); O = lambda x: chi(k + x)
    b = pow(O(0), pow(g, -1, l), p)                       # chi(b) = chi(k), so k / b is in the kernel of chi
    table = {}
    for i in range(m):
        c = b * pow(eta, -i, p) % p; ci = pow(chi(c), -1, p)
        y = [O(-c * pow(zeta, j, p)) * ci % p for j in range(n)]   # chi(k / (c zeta^j) - 1); chi(zeta) = 1
        for e in divs:
            for j in range(n // e):
                v = 1
                for u in range(e): v = v * y[j + u * (n // e)] % p
                table.setdefault(v, []).append((i, e, j))           # chi(W - 1) = chi(1 / W - 1) for W in the kernel
    s1 = O(1); tries = 0; found = None
    while found is None:
        tries += 1; v = pow(eta, random.randrange(C), p)
        for i, e, j in table.get(chi(v - 1), ()):
            for w in (v, pow(v, -1, p)):
                X = pow(w, pow(e, -1, C), p) * b * pow(eta, -i, p) % p
                for u in range(n):
                    X = X * zeta % p
                    if chi(X + 1) == s1: found = X
    assert found == k; tot += tries
Q = n * m
print('log2 p %.1f l %.1f g %.1f Q %.1f' % tuple(math.log2(v) for v in (p, l, g, Q)))
print('mean guesses %.0f; g/Q = %.0f; g/(2 d(n) Q) = %.0f; gain %.1f (predicted %d)' % (tot / runs, g / Q, g / (2 * len(divs) * Q), g / Q / (tot / runs), 2 * len(divs)))
