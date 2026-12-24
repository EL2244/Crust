import numpy as np

# Checks the bounds on one cell that Lemma S2.2 uses, for m-bit values and random sets L and characters O.
print('m, then the largest ratio of squared norm to density for L(cO - O), cO - B and L cO (1 - L)')
# The lemma bounds these by 6, 12 and 6.
rng = np.random.default_rng(1)
for m in (3, 4, 6):
    M = 2**m
    phi = np.r_[np.ones(M) / np.sqrt(M), 0]
    o = np.r_[np.zeros(M), 1]
    v = phi - o
    S = np.eye(M + 1) - np.outer(v, v)
    w1 = w2 = w3 = 0
    for t in range(3000):
        a = rng.integers(1, M)
        O = np.diag([(-1) ** bin(a & y).count('1') for y in range(M)] + [1])
        U = S @ O @ S
        s = rng.integers(1, M)
        L = np.zeros(M + 1)
        L[rng.choice(M, s, replace=False)] = 1
        L = np.diag(L)
        I = np.eye(M + 1)
        B = L @ O + (I - L) @ U @ (I - L)
        th = s / M
        w1 = max(w1, np.linalg.norm(L @ (U - O), 2) ** 2 / th)
        w2 = max(w2, np.linalg.norm(U - B, 2) ** 2 / th)
        w3 = max(w3, np.linalg.norm(L @ U @ (I - L), 2) ** 2 / th)
    print(m, round(w1, 3), round(w2, 3), round(w3, 3))
