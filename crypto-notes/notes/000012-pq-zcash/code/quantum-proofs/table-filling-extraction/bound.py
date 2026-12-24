"""Theorem 2 of the page as a function of its parameters, and the least widths that it allows.

Times are large, so they are carried as base-2 logarithms where they meet a hash bound.
"""

from dataclasses import dataclass, replace
from functools import lru_cache
from math import ceil, cosh, log, log2, sqrt, tanh
import numpy as np

DIGEST_SHARE = 0.02  # the digests are sized so that r cl_dig / b_hat is at most this
MISS = 2.0**-50  # the start of the fixed form misses with at most this probability


@dataclass(frozen=True)
class Case:
    attacker: float = 60  # log of the attacker's steps, all of them queries (None: an idle attacker)
    proofs: float = 40.5  # log of the number of honest proofs
    steps: float = 22.18  # log of the steps charged to one honest proof
    g: int = 12  # bits of grinding; an honest proof makes 2^g queries in each round
    c: float = 3  # cost of a clock step
    b: float = 0.45  # the prover's success probability
    r: int = 2  # rounds
    trees: int = 1  # the first rounds, this many, have a tree each
    t: int = 70  # openings per tree
    log_len: int = 16  # log of the length of a string
    extract: float = 0.001  # the extraction probability asked for
    bound: str = 'cubic'  # 'cubic' (Lemma 6) or 'root' (the square-root value)
    fixed: bool = False  # the fixed form in place of the keyed form
    scan: float = 0.0  # without quantum RAM: units per database entry and clock step

    def __post_init__(self):
        if 2.0**self.steps < self.calls:
            raise ValueError('the steps charged to an honest proof are fewer than its calls')

    @property
    def calls(self):
        """The calls of one honest proof: building the trees, grinding with a digest for each query, checking the paths."""
        return self.trees * (3 * 2**self.log_len - 128 + self.t * self.k) + 2 * self.r * 2**self.g

    @property
    def T(self):
        return (2.0**self.attacker if self.attacker else 0) + 2.0 ** (self.proofs + self.steps)

    @property
    def q(self):
        return (2.0**self.attacker if self.attacker else 0) + 2.0 ** (self.proofs + self.g) * self.r

    @property
    def k(self):
        return self.log_len - 7 + 2  # 128 top nodes, and a salted leaf of two hashes

    @property
    def e(self):
        return 2.0 ** (self.g - 11.5) / (self.q * self.T) * self.b / 0.45

    @property
    def b_hat(self):
        return 1 - MISS if self.fixed else self.b

    @property
    def start_steps(self):
        return 2 * self.T * ceil(35 / self.b) if self.fixed else 0  # t_0 / c


def clock(x):
    """Phi and kappa of Section C."""
    w, Tb = 2.0**-x.g, x.T + 1
    Q = (sqrt(min(1, 2 * sqrt(w)) * (x.q - x.q**2 / (2 * Tb))) + sqrt(x.r * w)) ** 2
    return Tb**2 * (sqrt(5.02 * Q / x.b) + 1.16 * sqrt(x.r)) ** 2 + 1000 * x.r, (2 * x.q + x.r) * w / (Tb * Q)


@lru_cache(None)
def c_A(A):
    """The constant of Lemma 2, as a grid maximum with a margin."""
    X = np.linspace(0, A * A, 20001)
    return 1.0001 * float(np.max(X * np.sinh(np.sqrt(A * A - X)) ** 2)) / cosh(A) ** 2


def log_time(x, steps):
    """Log of the time of this many clock steps. A scan at step i passes over at most i entries."""
    return log2(steps) + log2(x.c + x.scan * steps / 2)


def terms(x, first, second=0):
    """The collapsing bound for stages of these many clock steps, as 2^u 2^-s or 2^v 2^(-s/2): returns (u, v), one of them None."""
    total = log_time(x, first + second)
    if x.bound == 'root':
        return None, (3 * total + 1) / 2
    u = 3 * log_time(x, first) + 1
    # the scans of the second stage pass over the entries of the first
    if second:
        w = 2 * (log2(second) + log2(x.c + x.scan * (first + second / 2))) + log2(68)
        u = max(u, w) + log2(1 + 2.0 ** -abs(u - w))
    return u, None


def least_width(full, half, room):
    """The real s at which sum 2^(u - s) over full, plus sum 2^(v - s/2) over half, equals room."""
    full, half = [u for u in full if u is not None], [v for v in half if v is not None]
    m = max([u / 2 for u in full] + half)
    a = sum(2.0 ** (u - 2 * m) for u in full)
    h = sum(2.0 ** (v - m) for v in half)
    y = 2 * room / (h + sqrt(h * h + 4 * a * room))  # a y^2 + h y = room, with y = 2^(m - s/2)
    return 2 * (m - log2(y))


def advantage(x, first, second, s):
    u, v = terms(x, first, second)
    return 2.0 ** (u - s) if u is not None else 2.0 ** (v - s / 2)


def digest_game(x, L):
    """The clock steps in the two stages of the game of Lemma 5(b)."""
    return x.start_steps + 2 * x.T, 3 * x.T + L


def passes(x, chi, zetas):
    """The passes in the two stages of every game, epoch by epoch, the extractor's passes X, and (J, log n) for each tree."""
    K, X, shape = [], 1, []
    for j, z in enumerate(zetas):
        J, nu = ceil(log(2 * x.t / z) / log(1.25)), (1 + chi) * (x.r - j)
        n = 2 ** ceil(log2(66 * (nu + 8 / 7) * J * 2**x.log_len / z) - 1e-12)
        turns = ceil(log(9 * J / z) / log(4 / 3))
        test = 4 + 252 * (nu + 1.5) * J * 2**x.log_len / z
        for _ in range(J):
            X += 2 * (n + 2 * turns)
            K.append((X + 1, test))
        shape.append((J, round(log2(n))))
    return K, X, shape


def zeta_choices(x, chi, j):
    """The errors worth trying for tree j: the least one that gives each pair (J, n)."""
    nu, out = (1 + chi) * (x.r - j), set()
    for J in range(18, 48):
        for p in range(x.log_len + 11, x.log_len + 22):
            z = max(66 * (nu + 8 / 7) * J * 2**x.log_len / 2**p, 2 * x.t * 1.25**-J) * (1 + 1e-9)
            if 0.01 < z < 0.8 and ceil(log(2 * x.t / z) / log(1.25)) == J:
                out.add(z)
    return sorted(out)


def evaluate(x, chi, zetas, lam, A, e=None, digest=None):
    """Theorem 2 at these parameters, with 4 L^2 = lam Phi. Returns the least real node width and the details."""
    Phi, kappa = clock(x)
    L = sqrt(lam * Phi) / 2 + 1
    one = 3 * x.T + L
    dig = DIGEST_SHARE if digest is None else x.r * advantage(x, *digest_game(x, L), digest) / x.b_hat
    energy = x.r / cosh(A) ** 2 + c_A(A) * Phi / (4 * L * L) + dig
    lucky = (1 + 1 / chi) * 4 * kappa * L * (L / A) * tanh(A) * (1 + 1e-9) * (x.e if e is None else e)
    room = 1 - (1 + chi) * energy - sum(zetas) - lucky - x.extract
    if room <= 0:
        return None
    K, X, shape = passes(x, chi, zetas)
    weight = log2(0.461 * x.k / x.b_hat)
    uv = [terms(x, x.start_steps + first * one, second * one) for first, second in K]
    full = [u + weight for u, _ in uv if u is not None] + [3 * log_time(x, x.start_steps + X * one) + 1 - log2(x.b_hat)]
    s = least_width(full, [v + weight for _, v in uv if v is not None], room)
    return dict(
        width=s,
        chi=chi,
        zetas=zetas,
        lam=lam,
        A=A,
        shape=shape,
        room=room,
        energy=energy,
        lucky=lucky,
        K=K[-1],
        X=X,
        L=L,
        one=one,
        games=len(K) * x.k,
    )


def search(x, e=None, digest=None):
    """The best parameters on a grid. All trees after the first try the errors near that of the first."""
    Phi, kappa = clock(x)
    err = x.e if e is None else e
    best = None
    for chi in np.arange(0.08, 0.62, 0.02):
        chi = round(float(chi), 2)
        zs = [zeta_choices(x, chi, j) for j in range(x.trees)]
        lists = [[z] for z in zs[0]]
        for j in range(1, x.trees):
            lists = [l + [z] for l in lists for z in zs[j] if 0.4 * l[0] <= z <= 1.5 * l[0]]
        for lam in (2, 2.5, 3, 3.5, 4, 4.5, 5, 6, 7, 8, 10, 12, 14, 17, 20):
            cost = (
                lambda A: (1 + chi) * (x.r / cosh(A) ** 2 + c_A(A) / lam)
                + (1 + 1 / chi) * kappa * Phi * lam * tanh(A) / A * err
            )
            A = min((round(2 + 0.05 * i, 2) for i in range(60)), key=cost)
            for zetas in lists:
                v = evaluate(x, chi, zetas, lam, A, e, digest)
                if v and (best is None or v['width'] < best['width']):
                    best = v
    if best:
        best['node'] = ceil(best['width'])
        u, v = terms(x, *digest_game(x, best['L']))
        best['digest'] = ceil(least_width([u], [v], DIGEST_SHARE * x.b_hat / x.r))
    return best


def theorem1(x, share=0.2):
    """The node width with the constants of Theorem 1, when its two terms in the tree hash sum to share."""
    Phi, kappa = clock(x)
    one = 3 * x.T + sqrt((2 + log(x.r) / 2) * Phi) + 1
    J = ceil(log(8 * x.r * x.t) / log(1.25))
    K = 1550 * x.r * (x.r + 1) * J * J * x.trees * 2**x.log_len
    lt = log_time(x, x.start_steps + K * one)
    u, v = terms(x, x.start_steps + K * one)
    w = log2(J * x.r * x.k / (2 * x.b_hat))
    full = ([u + w] if u is not None else []) + [3 * lt + 1 - log2(x.b_hat)]
    return dict(
        node=ceil(least_width(full, [v + w] if v is not None else [], share)), J=J, K=K, lucky=17 * kappa * Phi * x.e
    )


def retry_loop(x):
    """The node width if the counts of the retry loop are put on the clock test, with 4 L^2 = 12.9 Phi."""
    n = 2.0**x.log_len
    steps = 625 * n**2.5 * (1 + 22.4 / sqrt(n)) * sqrt(12.9 * clock(x)[0]) / 2
    u, v = terms(x, steps)
    w = log2(3 * n)
    return ceil(
        least_width(
            ([u + w] if u is not None else []) + [3 * log_time(x, steps) + 1], [v + w] if v is not None else [], 0.93
        )
    )


def oracle_width(x, failure):
    """The tree hash as a random oracle: least s with 6 T^2 eps + 6.02 T^3 2^-s + 2 T 2^-s <= failure."""
    rest = failure - 6 * x.T**2 * x.e * 2.0**-x.g
    return ceil(log2(6.02 * x.T**3 + 2 * x.T) - log2(rest))
