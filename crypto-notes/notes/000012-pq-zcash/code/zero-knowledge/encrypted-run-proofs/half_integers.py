"""Why monomial folds need theta = 2. Rescale items in a small ring; the server moves qv from one remainder
to another, where v = 1/(1 - xi) has half-integer coefficients."""
import random
from fractions import Fraction as Fr
random.seed(1)
n, h, M, KAPPA, X = 64, 8, 32, 200, 20
p, q, Q1, T, Q0 = 257, 2**31 - 1, 2**61 - 1, 2**20, 2**127 - 1
def mul(a, b):
    c = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): c[(i + j) % n] += x * y if i + j < n else -x * y
    return c
add = lambda a, b, k=1: [x + k * y for x, y in zip(a, b)]
mono = lambda c: [(i == c % n) * (-1) ** (c // n) for i in range(n)]
def trace4(a):
    w = mul(a, [a[0]] + [-x for x in a[:0:-1]]); return n * mul(w, w)[0]
res = lambda x, m: Fr(x).numerator * pow(Fr(x).denominator, -1, m) % m
lift = lambda x, d: x % d - d * (random.random() < x % d / d)
center = lambda x, m: (x + m // 2) % m - m // 2
s, Q, du = [random.randint(-1, 1) for _ in range(n)], q * Q1, q // T + 2
v = [Fr(i % (n // h) == 0, 2) for i in range(n)]
assert mul(v, add(mono(0), mono(n // h), -1)) == mono(0)
for theta in (1, 2):
    items = []
    for i in range(M):
        mu, b1 = [random.randrange(p) for _ in range(n)], [random.randrange(Q) for _ in range(n)]
        b = [add(mul(b1, s), [m + p * random.randint(-9, 9) for m in mu]), b1]
        G = [[lift(res(Fr(x, theta * p), q), q) for x in bj] for bj in b]
        r = [[lift(x, T) for x in g] for g in G]; u = [[(x - y) // T for x, y in zip(g, t)] for g, t in zip(G, r)]
        if i < 2:  # the cheat, on the first component
            a = (1 - 2 * i) * (q // T); u[0] = add(u[0], v, a); r[0] = add(r[0], v, (1 - 2 * i) * q - T * a)
        c = [[res((Fr(x) - theta * p * (y + T * z)) / q, Q1) for x, y, z in zip(*t)] for t in zip(b, r, u)]
        y = [[res(Fr(q * z - x, theta), Q) for x, z in zip(*t)] for t in zip(b, c)]
        items.append((y[0], r[0], u[0], [res(z, Q0) for z in u[0]]))
        tau = trace4([theta * z for z in u[0]])
        assert tau.denominator == 1 and tau == trace4([theta * z for z in items[-1][3]]) % Q0 and tau <= 2 * n * (2 + Fr(1, n)) * Fr(theta**2 * n * du**2, 4) ** 2
        good = [center(x, Q1) * q % p for x in add(c[0], mul(c[1], s), -1)] == mu
        if i < 3: print(f"theta {theta}, item {i}: trace test passes, decrypts {'correctly' if good else 'wrongly'}")
    passed = 0
    for _ in range(KAPPA):
        al = [mono(random.randrange(2 * h) * (n // h)) for _ in items]
        Y, R, U, rho = ([sum(t) for t in zip(*(mul(a, it[k]) for a, it in zip(al, items)))] for k in range(4))
        whole = all(Fr(x).denominator == 1 for x in R + U)
        maps = all((y + p * (r + T * u)) % Q == 0 and (u - z) % Q0 == 0 for y, r, u, z in zip(Y, R, U, rho))
        short = all(trace4(w) <= n * (2 * M * d * d * n * X // 4) ** 2 for w, d in ((R, T), (U, du)))
        passed += whole and maps and short
    print(f"theta {theta}: {passed} of {KAPPA} folds have a short preimage over the integers")
