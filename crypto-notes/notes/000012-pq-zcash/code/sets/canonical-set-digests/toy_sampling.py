# Toy checks: the two-branch sampling identity (exact state vector), the Grover averaging, and the capacity that
# Theorem 7 needs in order to find digest collisions with an assumed shortest-vector solver.
import numpy as np, itertools, math, random

random.seed(1)
w = 0
lo = 9
hi = 0
for eta in range(0, 11):
    J = math.ceil(2 ** (eta / 2))
    for c in range(1, 2**eta + 1):
        th = math.asin(math.sqrt(c / 2**eta))
        a = sum(math.sin(th) * math.sin((2 * j + 1) * th) for Jp in range(1, J + 1) for j in range(Jp)) / (
            J * (J + 1) / 2
        )
        lo = min(lo, a * J)
        hi = max(hi, a * J)
print('J*mean amplitude in', lo, hi)
m, W, P = 3, 2, 5
err = 0
g = np.array([math.sin(math.pi * (j + 1) / (W + 1)) for j in range(W)])
g /= np.linalg.norm(g)
g0 = np.append(g, 0) + np.append(0, g)
g0 /= np.linalg.norm(g0)
print('overlap', g0[:-1] @ g, g0[1:] @ g, math.cos(math.pi / (2 * W + 2)))
F = np.exp(2j * np.pi * np.outer(range(P), range(P)) / P) / P**0.5
F3 = np.kron(np.kron(F, F), F)
ix = lambda x: (x[0] * P + x[1]) * P + x[2]
Y = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
ys = list(itertools.product(range(P), repeat=3))
for it in range(30):
    D = {x: random.randrange(3) for x in itertools.product(range(W + 1), repeat=3)}
    u = random.choice(Y)
    pr = np.zeros((2, P**3))
    add = lambda a, b: tuple(i + j for i, j in zip(a, b))
    for d in range(3):
        for s in range(0, 7):
            A = np.zeros(P**3)
            B = np.zeros(P**3)
            for x in D:
                if (D[x], sum(x)) == (d, s):
                    A[ix(x)] = np.prod(g0[list(x)])
            for x in itertools.product(range(W), repeat=3):
                if (D[add(x, u)], sum(x) + 1) == (d, s):
                    B[ix(x)] = np.prod(g[list(x)])
            pr[0] += abs(F3 @ (A + B)) ** 2 / 4
            pr[1] += abs(F3 @ (A - B)) ** 2 / 4
    for v in Y:
        e = sum((pr[0][ix(y)] - pr[1][ix(y)]) * math.cos(2 * math.pi * np.dot(v, y) / P) for y in ys)
        ph = sum(
            np.prod(g[list(x)]) * np.prod(g0[list(add(x, v))]) * (D[add(x, v)] == D[add(x, u)])
            for x in itertools.product(range(W), repeat=3)
        )
        err = max(err, abs(e - ph / 2))
print('two-branch sampling max error', err)
print('l gamma M log2(capacity)')
for l, ga in ((63, 1), (256, 1), (256, 256), (8192, 1), (8192, 8192)):
    m = l + 1
    M = 9
    while M / 2 * math.log2(M / (math.pi * math.e)) < m * math.log2(9 * ga) + 3:
        M += 1
    print(l, ga, M, round(math.log2(2.23 * ga * m * math.sqrt(m * M)), 2))
