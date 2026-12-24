"""Checks of Lemma 5 and of the test for H in Section D, on random two-round provers, in the real frame of the clock.

The space holds four cells of three values, two of them valid, two query registers, a digest bit d and direct data mu
in {0, 1, 2}. The digest of mu is mu mod 2, so it has a collision. Round j has the points (j, 0) and (j, 1), and the
proof names (j, d). A prover has three steps and a tail of one step. At this size the weights p0 and pg are free, and
the bounds are those of the proofs with these weights in place of 0.499 and 2 p0 kappa.
"""

from itertools import product
import numpy as np
from numpy.linalg import norm, qr
from scipy.sparse.linalg import LinearOperator, eigsh

rng = np.random.default_rng(2)
T0, T, R, W, P0, PG = 3, 4, 2, 2 / 3, 0.45, 0.02
SHAPE = (3, 3, 3, 3, 5, 5, 2, 3)  # cells, query registers, d, mu
grid = np.indices(SHAPE)
cells, d, mu = grid[:4], grid[6], grid[7]
unitary = lambda n: qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]
vector = lambda: (lambda v: v / norm(v))(rng.normal(size=SHAPE) + 1j * rng.normal(size=SHAPE))
challenge = lambda j: np.where(d == 0, cells[2 * j], cells[2 * j + 1])


class Prover:
    def __init__(self):
        values = list(product(range(3), repeat=4))
        self.blocks = []
        # controlled on one query register and the cell that it names
        for _ in range(T0):
            idle, query = unitary(30), [[unitary(30) for _ in range(3)] for _ in range(4)]
            self.blocks.append(np.array([[idle] + [query[y][c[y]] for y in range(4)] for c in values]))
        self.inverses = [B.conj().swapaxes(-1, -2).copy() for B in self.blocks]
        good = rng.random((3, 3, 3)) < 0.8
        self.Pi = (challenge(0) < 2) & (challenge(1) < 2) & (mu % 2 == d) & good[mu, challenge(0), challenge(1)]
        state = np.zeros(SHAPE, complex)
        state[:, :, :, :, rng.integers(5), 0, 0, 0] = 1 / 9
        self.q, state = 0, np.stack([state, 0 * state])
        for tau in range(T0):
            self.q += norm(state[0][grid[4 + tau % 2] > 0]) ** 2
            state = self.step(tau, state, None)
        self.phi = state[0]

    def step(self, tau, v, b, back=False):
        """U_tau or its inverse on (flag, space). The tail adds Pi_b to the flag."""
        if tau == T0:
            return np.where(self.Pi & (d == b[1]), v[::-1], v)
        v = v.reshape(2, 81, 5, 5, 6).transpose((1, 3, 2, 4, 0) if tau % 2 else (1, 2, 3, 4, 0))
        v = ((self.inverses if back else self.blocks)[tau] @ v.reshape(81, 5, 30, 2)).reshape(81, 5, 5, 6, 2)
        return v.transpose((4, 0, 2, 1, 3) if tau % 2 else (4, 0, 1, 2, 3)).reshape((2,) + SHAPE)

    def reflect(self, which, v, b):
        """1 - 2 Pi^0, 1 - 2 Pi^1 or 1 - 2 Pi^g on (clock, flag, space)."""
        out = v.copy()
        if which == 2:
            axis = 2 + 2 * b[0] + b[1]
            valid = np.moveaxis(out[: T0 + 1], axis, 0)[:2]
            valid -= valid.sum(axis=0)
            return out
        for tau in range(which, T, 2):
            out[tau + 1], out[tau] = self.step(tau, v[tau], b), self.step(tau, v[tau + 1], b, True)
        if (T - 1) % 2 != which:
            out[T, 0] *= -1
        return out

    def clock(self, v, b):
        return sum(p * (v - self.reflect(i, v, b)) / 2 for i, p in enumerate((P0, P0, PG)))

    def history(self, u, b):
        v = np.zeros((T + 1, 2) + SHAPE, complex)
        v[T0, 0] = u / np.sqrt(T + 1)
        v[T] = self.step(T0, v[T0], b)
        for tau in reversed(range(T0)):
            v[tau] = self.step(tau, v[tau + 1], b, True)
        return v

    def unhistory(self, v, b):
        total = v[0]
        for tau in range(T0):
            total = self.step(tau, total, b) + v[tau + 1]
        return (total + self.step(T0, v[T], b))[0] / np.sqrt(T + 1)

    def chebyshev(self, v, b, L, A):
        X = lambda u: np.cosh(A / L) * (u - 2 * self.clock(u, b))
        old, new = v, X(v)
        for _ in range(L - 1):
            old, new = new, 2 * X(new) - old
        return new / np.cosh(A)

    def energy(self, j, u, L, A, copy=True):
        """F_j u, or (Pi - M_j) u if mu is not copied."""
        out = np.zeros(SHAPE, complex)
        for y, m in product(range(2), range(3) if copy else [None]):
            keep, b = self.Pi & (d == y) & (mu == m if copy else True), (j, y)
            if (keep * u).any():
                v = self.chebyshev(self.chebyshev(self.history(keep * u, b), b, L, A), b, L, A)
                out += keep * self.unhistory(v, b)
        return out

    def test_for_H(self, u, L, A):
        """The circuit: copies, tail, copy of the flag, clock, rotations. Returns its probability of accepting."""
        amp = np.sqrt([P0, P0, PG, 1 - 2 * P0 - PG]).reshape((4,) + (1,) * (2 + len(SHAPE)))
        phi = 2 * np.pi * np.arange(64) / 64
        coeff = np.fft.fft(np.cos(L * np.arccos(np.cosh(A / L) * np.cos(phi) + 0j)).real).real / 64
        total = 0
        for j, y, m in product(range(R), range(2), range(3)):
            b, start = (j, y), (d == y) * (mu == m) * u / np.sqrt(R)
            v = self.step(T0, np.stack([start, 0 * start]), b)
            v[0] = 0  # the copied flag is set
            v = np.stack([v] * (T + 1)) / np.sqrt(T + 1)
            for i in reversed(range(T)):
                for tau in range(i + 1):
                    v[tau] = self.step(i, v[tau], b, True)
            RA = lambda x: np.stack([self.reflect(i, x[i], b) for i in range(3)] + [x[3]])
            RB = lambda x: 2 * amp * (amp * x).sum(axis=0) - x
            stay = 0
            for n in range(L + 1):
                x = amp * v
                for i in range(1, L + 1):
                    x = RB(RA(x)) if i <= n else RA(RB(x))
                stay = stay + coeff[(2 * n - L) % 64] / np.cosh(A) * x
            total += norm(stay) ** 2
        return total


def top(apply, keep):
    """The largest eigenvalue of an operator compressed to the basis states in keep."""

    def mv(x):
        u = np.zeros(SHAPE, complex)
        u[keep] = x.ravel()
        return apply(u)[keep]

    n = int(keep.sum())
    return eigsh(LinearOperator((n, n), mv, dtype=complex), 1, which='LA', tol=1e-5, v0=np.ones(n))[0][0]


def commutator(P, j, label, copy=True):
    u = vector()
    F = lambda x: P.energy(j, x, 3, 2, copy)
    Fu = F(u)
    return max(norm(F((label == a) * u) - (label == a) * Fu) for a in range(3))


circuit, kept, broken, start, lucky = 0, 0, 1, 0, 0
for _ in range(2):
    P = Prover()
    u = vector()
    mean = sum(np.vdot(u, P.energy(j, u, 3, 2)).real for j in range(R)) / R
    circuit = max(circuit, abs(P.test_for_H(u, 3, 2) - mean) / mean)

    kept = max(kept, *(commutator(P, j, label) for j in range(R) for label in (d, mu)), commutator(P, 1, challenge(0)))
    broken = min(broken, commutator(P, 0, challenge(0)), commutator(P, 1, mu, copy=False))

    b, Tb, A = norm(P.Pi * P.phi) ** 2, T + 1, 2.5
    Q = (np.sqrt(min(1, 2 * np.sqrt(W)) * (P.q - P.q**2 / (2 * Tb))) + np.sqrt(R * W)) ** 2
    flow = 2 * Tb * Q / P0 + (2 * P.q + R) * W / PG
    Phi = (np.sqrt(Tb * flow / b) + Tb * np.sqrt(2 * R / (3 * P0))) ** 2 + R / (1 - 2 * P0 - PG)
    X = np.linspace(0, A * A, 20001)
    cA = np.max(X * np.sinh(np.sqrt(A * A - X)) ** 2) / np.cosh(A) ** 2
    for L in (20, 60):
        u = P.Pi * P.phi / np.sqrt(b)
        rejected = sum(np.vdot(u, P.energy(j, u, L, A, copy=False)).real for j in range(R))
        start = max(start, rejected / (R / np.cosh(A) ** 2 + cA * Phi / (4 * L * L)))

    L, A = 3, 2
    theta_e = 4 * PG * L * np.tanh(A) / np.tanh(A / L) / 2
    for j, m in product(range(R), range(3)):
        confined = P.Pi & (mu == m) & (challenge(j) == 0)
        if confined.sum() > 2:
            lucky = max(lucky, top(lambda x: x - P.energy(j, x, L, A), confined) / theta_e)

print('The test for H accepts with the mean of the F_j: error below 1e-10', circuit < 1e-10)
print('Lemma 5(a): commutators below 1e-10', kept < 1e-10)
print(f'  F_1 with its own challenge, and M_2 with the direct data: least commutator {broken:.3f}')
print(f'Lemma 5(b), first two terms: largest ratio {start:.4f}')
print(f'Lemma 5(c), acceptance of a confined challenge: largest ratio {lucky:.4f}')
