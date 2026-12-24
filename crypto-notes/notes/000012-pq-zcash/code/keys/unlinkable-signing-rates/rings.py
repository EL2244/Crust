# exact checks of the counting step of the ring bound, Theorem 8(a), on random set systems, with a control
import random, itertools
from fractions import Fraction as F

random.seed(1)


def overlap(A, B):
    return len(A & B)


badr = ctlr = 0
for it in range(20000):
    n = random.randint(2, 8)
    v = random.randint(1, 3)
    N = random.randint(2, 4)
    Q = random.randint(1, 4)
    U = 2
    V = [[frozenset(random.sample(range(n), random.randint(0, min(v, n)))) for _ in range(N)] for _ in range(U)]
    phi = [[sum(x in s for s in V[u]) for x in range(n)] for u in range(U)]
    same = lambda us: sum(
        F(sum(overlap(a, b) for a, b in itertools.permutations(V[u], 2)), N * (N - 1)) for u in us
    ) / len(us)
    # rings: Y_0, Y_1 may overlap
    Y = [set(random.sample(range(n), min(Q, n))) for _ in range(2)]
    cross = F(sum(overlap(a, b) for a in V[0] for b in V[1]), N * N)
    d = [max(0, sum(phi[u][x] - phi[1 - u][x] for x in Y[u])) for u in (0, 1)]
    p = F(d[0] + d[1], 2 * N)
    if same([0, 1]) - cross < p * p / Q - F(v, N - 1):
        badr += 1
    if same([0, 1]) - cross < p * p / Q:
        ctlr += 1  # control: drop the last term
print('violations:', badr, 'control', ctlr)
