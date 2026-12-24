"""Checks of Lemmas 2 to 4, of the clock test and of the constants in Theorem 1, on grids and small random cases."""

from itertools import product
from math import ceil, log
import numpy as np
from numpy.linalg import eigh, norm, qr, solve

rng = np.random.default_rng(1)
dag = lambda M: M.conj().T
unitary = lambda n: qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]
cheb = lambda L, x: np.cos(L * np.arccos(x + 0j)).real
step = lambda L, A, xi: 1 - cheb(L, np.cosh(A / L) * np.sqrt(1 - xi + 0j)) ** 2 / np.cosh(A) ** 2


def projector(n, k):
    V = unitary(n)[:, :k]
    return V @ dag(V)


def lemma2():
    xi, worst = np.linspace(1e-6, 1, 200001), [0, 0, 0]
    for L, A in product((5, 20, 400), (2, 2.7, 4)):
        X = np.linspace(0, A * A, 100001)
        cA = np.max(X * np.sinh(np.sqrt(np.abs(A * A - X))) ** 2) / np.cosh(A) ** 2
        Y = step(L, A, xi)
        ratios = (
            np.max(Y / xi) / (L * np.tanh(A) / np.tanh(A / L)),
            np.max((1 - Y - np.cosh(A) ** -2) * L * L * xi) / cA,
            cA * 2.718 / A,
        )
        worst = np.maximum(worst, ratios)
    print('Lemma 2: largest ratios to the three bounds', *(f'{w:.4f}' for w in worst))


def lemma3():
    worst = [0, 0]
    for _ in range(2000):
        M, d = 16, 3
        size = rng.integers(1, 5)
        Xi = np.kron(np.diag((np.arange(M) < size) * 1.0), np.eye(d))
        P = np.kron(np.ones((M, M)) / M, np.eye(d))
        O = np.zeros((M * d, M * d), complex)
        for a in range(M):
            O[a * d : (a + 1) * d, a * d : (a + 1) * d] = unitary(d)
        B = Xi @ (np.eye(M * d) - P)
        gain = eigh(dag(O) @ dag(B) @ B @ O - dag(B) @ B)[0][-1]
        psi = unitary(M * d)[:, 0]
        root = 2 * np.sqrt(size / M)
        worst = np.maximum(worst, (gain / min(1, root), (norm(B @ O @ psi) - norm(B @ psi)) / root))
    print('Lemma 3: largest ratios to the two bounds', *(f'{w:.4f}' for w in worst))


def test_circuit():
    """The weighted rotations realize Y_L(4H(1-H)) for H = p0 (P0 + P1) + pg Pg."""
    worst, least = 0, 1
    for L, A in product((3, 6, 11), (2, 2.7)):
        n, weights = 5, np.array([0.499, 0.499, 0.0007, 0.0013])
        Ps = [projector(n, rng.integers(1, n)) for _ in range(3)] + [np.zeros((n, n))]
        Acc = sum(np.kron(np.diag(np.eye(4)[i]), Ps[i]) for i in range(4))
        alpha = np.kron(np.sqrt(weights)[:, None], np.eye(n))
        RB, RA = 2 * alpha @ dag(alpha) - np.eye(4 * n), np.eye(4 * n) - 2 * Acc
        phi = 2 * np.pi * np.arange(256) / 256
        coeff = np.fft.fft(cheb(L, np.cosh(A / L) * np.cos(phi))).real / 256
        t = np.array([coeff[(2 * i - L) % 256] for i in range(L + 1)])
        power = np.linalg.matrix_power
        stay = sum(t[i] * power(RB @ RA, i) @ power(RA @ RB, L - i) for i in range(L + 1)) / np.cosh(A) @ alpha
        lam, V = eigh(sum(w * P for w, P in zip(weights, Ps)))
        target = (V * step(L, A, 4 * lam * (1 - lam))) @ dag(V)
        worst, least = max(worst, norm(np.eye(n) - dag(stay) @ stay - target, 2)), min(least, t.min())
    print(f'The test: error below 1e-12 {worst < 1e-12}, least coefficient {least:.4f}')


def lemma4():
    """One round, two points, cells of four values with g = 1, three steps and a tail of one step.

    The space is (query register 0, query register 1, cell 0, cell 1, work). A query register holds no query or a point.
    The potential of the real history is computed from the quadratic form in the conjugated frame.
    """
    dims, T0, T, p0, w = (3, 3, 4, 4, 2), 3, 4, 0.499, 0.5
    D = int(np.prod(dims))
    basis = list(product(*map(range, dims)))
    index = {b: i for i, b in enumerate(basis)}
    diag = lambda f: np.diag([float(f(b)) for b in basis])

    def on_cell(y, M):
        parts = [np.eye(d) for d in dims]
        parts[2 + y] = M
        out = parts[0]
        for p in parts[1:]:
            out = np.kron(out, p)
        return out

    def random_step(tau):
        reg, U = tau % 2, np.zeros((D, D), complex)
        blocks = {}
        for b in basis:
            control = (b[reg], b[1 + b[reg]] if b[reg] else None)
            if control not in blocks:
                blocks[control] = unitary(6)
            for other, work in product(range(3), range(2)):
                c = list(b)
                c[1 - reg], c[4] = other, work
                U[index[tuple(c)], index[b]] = blocks[control][2 * other + work, 2 * b[1 - reg] + b[4]]
        return U

    worst = [0, 0]
    for _ in range(6):
        U = [random_step(tau) for tau in range(T0)]
        state = np.zeros(dims, complex)
        state[rng.integers(3), 0, :, :, 0] = 0.25
        state, q = state.ravel(), 0
        for tau in range(T0):
            q += norm(diag(lambda b: b[tau % 2] > 0) @ state) ** 2
            state = U[tau] @ state
        forward = [np.eye(D)]  # forward[tau] carries time tau to time T0
        for tau in reversed(range(T0)):
            forward.insert(0, forward[0] @ U[tau])
        good = rng.integers(2, size=(2, 4, 2)) | (rng.random((2, 4, 2)) < 0.5)
        out = T0 % 2
        Pi = [diag(lambda b: b[out] == y + 1 and b[2 + y] < 2 and good[y, b[2 + y], b[4]]) for y in range(2)]
        b_acc = sum(norm(P @ state) ** 2 for P in Pi)
        Tb = T + 1
        Q = (np.sqrt(min(1, 2 * np.sqrt(w)) * (q - q * q / (2 * Tb))) + np.sqrt(w)) ** 2
        kappa = (2 * q + 1) * w / (Tb * Q)
        bound = Tb**2 * (np.sqrt(5.02 * Q / b_acc) + 1.16) ** 2 * b_acc
        total = 0
        for y in range(2):
            valid = np.array([1, 1, 0, 0]) / np.sqrt(2)
            Pv = on_cell(y, np.outer(valid, valid))
            chain = np.diag([1.0] + [2.0] * (T - 1) + [1.0]) - np.eye(Tb, k=1) - np.eye(Tb, k=-1)
            H = p0 / 2 * np.kron(chain, np.eye(D)).astype(complex)
            H[T * D :, T * D :] += p0 * (np.eye(D) - Pi[y])
            for tau in range(T0 + 1):
                H[tau * D : (tau + 1) * D, tau * D : (tau + 1) * D] += (
                    2 * p0 * kappa * forward[tau] @ Pv @ dag(forward[tau])
                )
            history = lambda u: np.kron(np.ones(Tb) / np.sqrt(Tb), u)
            u = history(Pi[y] @ state)
            total += np.vdot(u, solve(H + 1e-11 * np.eye(Tb * D), u)).real
            confined = Pi[y] @ diag(lambda b: b[2 + y] == 0) @ unitary(D)[:, 0]
            if norm(confined) > 0:
                v = history(confined)
                worst[1] = max(worst[1], np.vdot(v, H @ v).real / (kappa * 0.5 * norm(confined) ** 2))
        worst[0] = max(worst[0], total / bound)
    print('Lemma 4: largest ratios to the bounds (a) and (b)', *(f'{x:.4f}' for x in worst))


def constants():
    for r, t in product((1, 2, 3, 10, 1000), (1, 70, 10**4)):
        J, A, nu = ceil(log(8 * r * t) / log(1.25)), 2 + log(r) / 2, 4 * r / 3
        assert J >= 10 and r / np.cosh(A) ** 2 < 0.0733 and 1 / (4 * 2.718) < 0.092
        assert 1 + 2 * (160 + 132 * nu) * J * J * 4 * r + 5 + 252 * (nu + 1.5) * J * 4 * r <= 1550 * r * (r + 1) * J * J
    assert 1 - 4 / 3 * (0.0733 + 0.092) - 1 / 4 > 0.52 and 4 * 4.1 <= 17 and np.exp(-35) < 2.0**-50
    print('Theorem 1: the constants hold')


lemma2()
lemma3()
test_circuit()
lemma4()
constants()
