import numpy as np, itertools


# Commutator of a compressed query with the top-down tree read; depth 2 chain (root cell set A, child cell set B),
# tweaks on/off
def test(n, na, nb, tweak=True):
    N = 2**n
    d = N + 1
    F = np.eye(d)
    p = np.zeros(d)
    p[:N] = N**-0.5
    b = np.zeros(d)
    b[N] = 1
    F = F - np.outer(p, p) - np.outer(b, b) + np.outer(p, b) + np.outer(b, p)
    cells = na + nb if tweak else na
    idx = np.array(list(itertools.product(range(d), repeat=cells)))

    def rd(v, Y=0):  # input a at the root names child target a+1 mod N
        a = next((i for i in range(na) if v[i] == Y), None)
        if a is None:
            return 0
        t = (a + 1) % N
        rngc = range(na, na + nb) if tweak else range(na)
        c = next((j for j in rngc if v[j] == t), None)
        return 1 + a * (cells + 1) + (0 if c is None else c + 1)

    f = np.array([rd(v) for v in idx])
    best = 0
    P = f.max() + 1
    for x in range(cells):
        for yh in range(1, N):  # Fourier value of Y: phase oracle on the cell
            ph = np.ones(d)
            ph[:N] = [(-1) ** bin(yh & z).count('1') for z in range(N)]
            o = F @ np.diag(ph) @ F
            O = np.array([[1.0]])
            for c in range(cells):
                O = np.kron(O, o if c == x else np.eye(d))
            for k in range(1, P):
                m = np.exp(2j * np.pi * k * f / P)
                C = O * (m[None, :] - m[:, None])
                best = max(best, np.linalg.norm(C, 2))
    return best, 4 * np.sqrt(2) * N**-0.5


for n, na, nb in ((2, 2, 2), (3, 2, 1), (3, 1, 2), (4, 1, 1), (5, 1, 1)):
    print('tweaked', n, na, nb, np.round(test(n, na, nb), 3))
print('untweaked', np.round(test(3, 3, 0, False), 3))
