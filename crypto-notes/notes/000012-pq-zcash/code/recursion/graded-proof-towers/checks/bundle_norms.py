# ||T||^2 <= 2 nu with points sharing a cell; exact matrices. Also [I,T+T*] <= 4||T||
import numpy as np, itertools


def cell(M):
    phi = np.ones(M + 1) / np.sqrt(M)
    phi[M] = 0
    a = phi.copy()
    a[M] = -1
    return np.eye(M + 1) - np.outer(a, a)


def test(N, bundles, rot=False):
    # bundles: list of sizes; points ordered by an arbitrary order
    dims = [(N if rot else N**b) + 1 for b in bundles]
    S = np.array([[1.0]])
    for b, d in zip(bundles, dims):
        S = np.kron(S, cell(d - 1))
    pts = [(c, i) for c, b in enumerate(bundles) for i in range(b)]
    basis = list(itertools.product(*[range(d) for d in dims]))
    worst = 0
    w2 = 0
    for order in itertools.permutations(pts):
        y = 0

        def holds(z, c, i):
            v = z[c]
            if v == dims[c] - 1:
                return False
            return ((v + i) % N == y) if rot else ((v // N**i) % N == y)

        j = np.array([next((t for t, (c, i) in enumerate(order) if holds(z, c, i)), len(order)) for z in basis])
        T = S * (j[:, None] < j[None, :])
        n = np.linalg.norm(T, 2)
        worst = max(worst, n * n)
        for signs in itertools.product([1, -1], repeat=len(order) + 1):
            I = np.diag(np.array(signs)[j].astype(float))
            w2 = max(w2, np.linalg.norm(S @ I @ S - I, 2) / n)
    print(
        'N',
        N,
        'bundles',
        bundles,
        'rot',
        rot,
        '||T||^2',
        round(worst, 4),
        '2nu',
        round(2 * len(pts) / N, 4),
        'max|SIS-I|/|T|',
        round(w2, 3),
    )


test(8, [2])
test(6, [3])
test(7, [2, 1])
test(12, [2])
test(16, [4], True)
test(12, [2, 2], True)
test(20, [2])
