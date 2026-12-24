# hidden points: trace distance after q queries against 4 q^2 p; control: the set is revealed at the end
import numpy as np, itertools

rng = np.random.default_rng(1)


def haar(n):
    z = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    q, r = np.linalg.qr(z)
    return q * (np.diag(r) / abs(np.diag(r)))


def td(a, b):
    return 0.5 * np.abs(np.linalg.eigvalsh(a - b)).sum()


def run(K, C, q, mode, W=2):
    # phase oracle on X x {0,1} (second register: query or not / work). H = +1 everywhere wlog; G flips sign on S (worst
    # case), S = C points uniform, or correlated (a coset)
    n = K * W
    if mode == 'grover':
        u = np.zeros(n, complex)
        u[::W] = 1 / np.sqrt(K)
        D = 2 * np.outer(u, u.conj()) - np.eye(n)
        Us = [D] * q
        psi0 = u
    elif mode == 'ctrl':  # half amplitude on an idle branch
        u = np.zeros(n, complex)
        u[::W] = 1 / np.sqrt(K)
        v = np.zeros(n, complex)
        v[1] = 1
        D = 2 * np.outer(u, u.conj()) + 2 * np.outer(v, v.conj()) - np.eye(n)
        Us = [D] * q
        psi0 = (u + v) / np.sqrt(2)
    else:
        Us = [haar(n) for _ in range(q)]
        psi0 = haar(n)[:, 0]
    sets = (
        [s for s in itertools.combinations(range(K), C)]
        if C <= 2
        else [tuple((a + j) % K for j in range(C)) for a in range(K)]
    )

    def fin(S):
        O = np.ones(n, complex)
        for x in S:
            O[x * W] = -1
        p = psi0.copy()
        for U in Us:
            p = U @ (O * p)
        return p

    h = fin(())
    rh = np.outer(h, h.conj())
    rg = 0
    rev = 0
    for S in sets:
        g = fin(S)
        rg = rg + np.outer(g, g.conj()) / len(sets)
        rev += np.sqrt(max(0, 1 - abs(np.vdot(g, h)) ** 2)) / len(sets)
    p = C / K
    return td(rg, rh), 4 * q * q * p, rev


worst = 0
viol = 0
ctl = 0
cases = 0
for K, C in ((64, 1), (128, 1), (48, 2), (128, 3), (256, 1)):
    for q in (1, 2, 3, 4):
        for mode in ('grover', 'ctrl', 'rand', 'rand'):
            t, b, rev = run(K, C, q, mode)
            cases += 1
            if b < 1:
                worst = max(worst, t / b)
                viol += t > b + 1e-9
                ctl += rev > b + 1e-9
                if mode != 'rand':
                    print(K, C, q, mode, round(t, 4), round(b, 4), 'revealed', round(rev, 4))
print(
    'cases',
    cases,
    'worst ratio',
    round(worst, 3),
    'violations',
    viol,
    'control (S revealed at the end) exceeds bound',
    ctl,
)
