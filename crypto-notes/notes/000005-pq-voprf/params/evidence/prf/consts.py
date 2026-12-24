# Checks the constants of the PRF's field as printed in writeup/SPEC.md. Run it from the root of the note.
import re, json, math, sympy
s = open('writeup/SPEC.md').read().split('## Appendix A')[1]
def num(n): return int(re.sub(r'\s', '', re.search(r'\n    %s = ([0-9\s]+?)(?: =|\n    [a-z]|\n\n)' % n, s)[1]))
p, lp, gp = num('p'), num('lp'), num('gp')
ls = [int(r) for r in json.load(open('params/suites.json'))['field']['l_factors']]
assert p - 1 == lp * gp and math.prod(ls) == lp and math.gcd(lp, gp) == 1
assert sympy.isprime(p) and all(map(sympy.isprime, ls))
C = max(sympy.factorint(gp, limit=1 << 20)); assert sympy.isprime(C)
print('g = n C with n =', gp // C)
print('log2 p, lp, gp, C', *(round(math.log2(v), 2) for v in (p, lp, gp, C)), [round(math.log2(l), 2) for l in ls])
def poly(n, d):
    t = re.search(r't_%d = (.*?)\n    y_' % n, s, re.S)[1]; a = [0] * d
    a[0] = int(t.split()[0])
    for c, e in re.findall(r'([+-]\d+)\s+Y\^(\d+)', t): a[int(e)] = int(c)
    return a
for d in (256, 64):
    t, y = poly(d, d), num('y_%d' % d)
    assert pow(y, d, p) == p - 1 and sum(c * pow(y, i, p) for i, c in enumerate(t)) % p == 0
    # norm of t = determinant of the negacyclic matrix, from its values modulo primes = 1 mod 2d whose product exceeds Hadamard's bound
    N, M, r = 0, 1, (1 << 61) // (2 * d) * (2 * d) + 1
    while M <= 2 * sum(c * c for c in t) ** (d // 2):
        r += 2 * d
        if not sympy.isprime(r): continue
        w = next(w for w in (pow(b, (r - 1) // (2 * d), r) for b in range(2, 99)) if pow(w, d, r) == r - 1)
        v = 1
        for j in range(d):
            x = pow(w, 2 * j + 1, r); v = v * sum(c * pow(x, i, r) for i, c in enumerate(t) if c) % r
        N += M * ((v - N) * pow(M, -1, r) % r); M *= r
    assert N == p
    print('d', d, 'norm(t) = p, y root of t; |t|^2 =', sum(c * c for c in t))
