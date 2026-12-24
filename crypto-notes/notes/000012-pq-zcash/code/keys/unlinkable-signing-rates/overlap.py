import random

random.seed(1)
# The overlap inequality of Theorem 6, on random set systems with disjoint hidden sets Y_u; it holds if the least slack
# is not negative.
# Without decoys: same - cross >= (pr)^2/Q - v/(N-1). With decoys, (prU - v)+/(U-1) replaces pr, as in Theorem 6(d).
worst = 1e9
for it in range(20000):
    U = random.choice([2, 3, 5, 9])
    N = random.randint(2, 7)
    Q = random.randint(1, 5)
    v = random.randint(1, 5)
    pub = random.randint(0, 4)
    decoy = random.random() < 0.5
    cells = [(u, j) for u in range(U) for j in range(Q)] + [(-1, j) for j in range(pub)]
    V = {}
    for u in range(U):
        pool = [c for c in cells if decoy or c[0] in (u, -1)]
        for i in range(N):
            V[u, i] = set(random.sample(pool, random.randint(0, min(v, len(pool)))))
    r = random.randint(1, 2)
    p = sum(sum(c[0] == u for c in V[u, i]) >= r for u in range(U) for i in range(N)) / (U * N)
    same = sum(len(V[u, i] & V[u, j]) for u in range(U) for i in range(N) for j in range(N) if i != j) / (
        U * N * (N - 1)
    )
    cross = sum(
        len(V[u, i] & V[w, j]) for u in range(U) for w in range(U) if u != w for i in range(N) for j in range(N)
    ) / (U * (U - 1) * N * N)
    rhs = (max(0, p * r * U - v) / (U - 1) if decoy else p * r) ** 2 / Q - v / (N - 1)
    worst = min(worst, same - cross - rhs)
print('least slack', worst)
