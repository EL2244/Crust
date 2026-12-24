"""Gyre on an untrusted log: one honest party with a wrong matrix A and the right challenge gives the key to f corrupt parties.

Run: python3 randomness-gyre-wrong-matrix.py
Models: the openings of D = x - R (step 4) and of psi and psi' (step 13, one attempt to a set) from Shamir shares of
degree f, by O1 of specs/gyre-async.md and in the order of Table A3 of specs/gyre-async-bytes.md, with no echo of the
matrix. All other steps are ideal. Party i sends each party k the sum over g of k^g v_g for each column of f + 1 of its
points. It holds a matrix A' that the attacker can compute, from rho with one bit flipped. The attacker holds f parties
and knows the opened values, so it knows what i should have sent. It uses linear algebra,
and LLL in one play. A line that begins with count is no control: s1 is short, so fewer equations than values can serve.
Three faults: A' serves the preparing of one attempt alone, which is then accepted, the whole session, or step 13 alone.
Control: party i holds the true matrix.
"""
import numba

from _gyre_model import *
from _linear_mod_q import reduce, solve_all, times, without

ROWS = K * N


class Session:
    """Attempts 0 to count - 1. wrong names the attempts that party i prepares on A', and late says whether step 13 reads A' too."""

    def __init__(self, f, count, wrong, late, seed, accepted=None):
        rng = self.rng = np.random.default_rng(seed)
        key = self.key = Key(rng)
        self.f, self.corrupt, self.i = f, list(range(1, f + 1)), f + 1
        self.V = np.array([[pow(k, g, Q) for g in range(f + 1)] for k in self.corrupt])
        other = expand_a(bytes([key.rho[0] ^ 1]) + key.rho[1:])
        self.delta, self.S, self.runs, self.Y, self.e13, opened, points = (other - key.A) % Q, self.share(key.s1), [], [], [], [], []
        for a in range(count):
            t = Attempt(key, rng)
            while a == accepted and not t.run(b"approved")[3]:
                t = Attempt(key, rng)
            c, psi, psi2, sig = t.run(b"approved")
            y, R = t.xi // 8 - 523776 - t.m, rng.integers(0, Q, (K, N))
            Y, rest, RS, XI = self.share(y), self.share(t.x - 16 * apply(key.A, y)), self.share(R), self.share(t.xi)
            x = {j: 16 * apply(other if j == self.i and a in wrong else key.A, Y[j]) + rest[j] for j in Y}
            last = {j: np.r_[XI[j] + 8 * mul(c, self.S[j]), x[j] - 16 * mul(c, key.t - apply(other if j == self.i and late else key.A, self.S[j]))] for j in Y}
            opened.append(t.x - R), points.append({j: x[j] - RS[j] for j in Y})
            self.runs.append((c, sig)), self.Y.append({j: Y[j] for j in self.corrupt})
            self.e13.append(self.error(np.r_[psi, psi2], last)[L * N // (f + 1):])
        self.e4 = self.error(np.concatenate(opened), {j: np.concatenate([x[j] for x in points]) for j in self.S})

    def share(self, v):
        co = [v % Q] + [self.rng.integers(0, Q, v.shape) for _ in range(self.f)]
        return {x: sum(pow(x, d, Q) * co[d] % Q for d in range(self.f + 1)) % Q for x in self.corrupt + [self.i]}

    def sums(self, v, before=0):
        """What the corrupt parties get of the lists in the rows of v, each after so many places of its first column."""
        v = np.pad(v % Q, [(0, 0), (before, -(before + v.shape[1]) % (self.f + 1))])
        return v.reshape(len(v), -1, self.f + 1) @ self.V.T % Q

    def error(self, opened, points):
        """What party i sent, less what the opened values and the corrupt points fix."""
        true = interpolate([0] + self.corrupt, [opened % Q] + [points[k] % Q for k in self.corrupt], self.i)
        return (self.sums(points[self.i].reshape(1, -1)) - self.sums(true.reshape(1, -1)))[0] % Q


UNIT = np.eye(L * N, dtype=np.int64).reshape(-1, L, N)


def images(D):
    return np.concatenate([apply(D, part) for part in np.split(UNIT, 20)]).reshape(L * N, ROWS)


def solved(M, y):
    """The count of distinct equations, and the solution if they fix it."""
    both = np.unique(np.c_[M, y][M.any(1)], axis=0)
    if len(both) < L * N:
        return len(both), None
    x = solve_all(both[:, :-1], both[:, -1:])
    return len(both), None if x is None else x[0]


@numba.njit
def lll(B):
    """Reduces the rows of B in place, until one has entries in [-4, 4] and a last entry that is not 0. Gives its place, or -1."""
    d, k = len(B), 1
    mu, r = np.zeros((d, d)), np.zeros((d, d))
    r[0, 0] = float((B[0] * B[0]).sum())
    while k < d:
        for _ in range(60):
            for j in range(k + 1):
                r[k, j] = float((B[k] * B[j]).sum()) - (mu[j, :j] * r[k, :j]).sum()
                mu[k, j] = r[k, j] / r[j, j] if j < k else 1.0
            moved = False
            for j in range(k - 1, -1, -1):
                if abs(mu[k, j]) > 0.51:
                    c, moved = np.rint(mu[k, j]), True
                    B[k] -= np.int64(c) * B[j]
                    mu[k, :j] -= c * mu[j, :j]
            if not moved:
                break
        if np.abs(B[k]).max() <= 4 and B[k, -1] != 0:
            return k
        if 0.99 * r[k - 1, k - 1] > r[k, k] + mu[k, k - 1] ** 2 * r[k - 1, k - 1]:
            row = B[k].copy()
            B[k] = B[k - 1]
            B[k - 1] = row
            r[0, 0] = float((B[0] * B[0]).sum())
            k = max(k - 1, 1)
        else:
            k += 1
    return -1


def short_solution(M, y, m=40):
    """The solution of M s = y with entries in [-4, 4], from a lattice on the columns with no pivot and m of the others."""
    rank, W = reduce(np.c_[M, y], M.shape[1])
    pivot = np.array([np.flatnonzero(row)[0] for row in W[:rank]])
    free = np.setdiff1d(np.arange(M.shape[1]), pivot)
    F, rhs, n = W[:rank, free], W[:rank, -1], len(free)
    B = np.zeros((m + n + 1, m + n + 1), np.int64)
    B[:m, :m], B[m:-1, :m], B[m:-1, m:-1] = Q * np.eye(m, dtype=np.int64), centre(-F[-m:].T), np.eye(n, dtype=np.int64)
    B[-1, :m], B[-1, -1] = centre(rhs[-m:]), 3
    k = lll(B)
    if k < 0:
        return None
    s = np.zeros(M.shape[1], np.int64)
    s[free] = B[k, m:-1] * np.sign(B[k, -1])
    s[pivot] = centre(rhs - (F * (s[free] % Q) % Q).sum(1))
    return s.reshape(L, N)


def one_attempt(f, place, both, fault=True, lattice=False):
    """The errors are linear in i's point of the nonce y. The signature then gives c s1 = z - y."""
    s = Session(f, place + 2, [place] * fault, False, 1, accepted=place)
    U, first = 16 * images(s.delta), ROWS * place // (f + 1)
    M = s.sums(U, ROWS * place % (f + 1))
    M, y = M.reshape(L * N, -1).T, s.e4[first:first + M.shape[1]].reshape(-1)
    if both:
        M, y = np.r_[M, s.sums(U, L * N % (f + 1)).reshape(L * N, -1).T], np.r_[y, s.e13[place].reshape(-1)]
    count, mine = solved(M, y)
    c, sig = s.runs[place]
    if lattice:
        w = lagrange(s.corrupt + [s.i], 0)
        rest = (sig_decode(sig)[1] - sum(a * v % Q for a, v in zip(w, s.Y[place].values()))) % Q
        C = np.concatenate([mul(c, part) for part in np.split(UNIT, 20)]).reshape(L * N, L * N)
        s1 = short_solution(times(M, C.T), (times(M, rest.reshape(-1, 1))[:, 0] - w[-1] * y) % Q)
        return count, s1 is not None and bool((s1 == s.key.s1).all()) and forges(s.key.pk, s1, s.rng)
    if mine is None:
        return count, False
    s1 = divide(sig_decode(sig)[1] - interpolate(s.corrupt + [s.i], [*s.Y[place].values(), mine.reshape(L, N)], 0), c)
    return count, bool((s1 == s.key.s1).all()) and forges(s.key.pk, s1, s.rng)


def outside(D):
    """For each place of the transform, a row h with h D = 0."""
    W = np.concatenate([D, np.eye(K, dtype=np.int64)[:, :, None] + np.zeros(N, np.int64)], 1)
    for c in range(L):
        W[c] = W[c] * inverse(W[c, c]) % Q
        W[c + 1:] = (W[c + 1:] - W[c + 1:, c, None] * W[c]) % Q
    return W[L, L:]


def on_share(s, a):
    """Equations on i's point of s1 from attempt a. Its error u at step 4 is 16 (A' - A) y, and at step 13 it is u + 16 c (A' - A) s1.
    Step 4 fixes u up to one multiple of the product of X - k in each whole column, and u lies in the image of A' - A."""
    f = s.f
    lead = -ROWS * a % (f + 1)
    whole, first = (ROWS - lead) // (f + 1), (ROWS * a + lead) // (f + 1)
    back = np.array([solve(s.V[:, :f], e)[0] for e in np.eye(f, dtype=np.int64)])
    kernel = np.r_[-(s.V[:, f] @ back) % Q, 1]
    known, free = np.zeros(ROWS, np.int64), []
    known[lead:lead + whole * (f + 1)] = np.pad(s.e4[first:first + whole] @ back % Q, [(0, 0), (0, 1)]).reshape(-1)
    for at, v in [(x, [1]) for x in [*range(lead), *range(lead + whole * (f + 1), ROWS)]] + [(lead + x * (f + 1), kernel) for x in range(whole)]:
        free.append(np.pad(v, (at, ROWS - at - len(v))))
    rows = np.array(free + [known])
    image = (ntt(rows.reshape(-1, K, N)) * outside(s.delta) % Q).sum(1).T % Q
    later = s.sums(rows, L * N % (f + 1)).reshape(len(rows), -1).T
    key = s.sums(16 * images(s.delta * ntt(s.runs[a][0]) % Q), L * N % (f + 1)).reshape(L * N, -1).T
    W = np.r_[np.c_[image[:, :-1], np.zeros((N, L * N), np.int64), -image[:, -1] % Q], np.c_[later[:, :-1], key, (s.e13[a].reshape(-1) - later[:, -1]) % Q]]
    return without(W, len(free))


def whole_session(f, count, early=True, late=True):
    """No signature is read, so rejected attempts serve too."""
    s = Session(f, count, range(count * early), late, 1)
    W = np.concatenate([on_share(s, a) for a in range(count)])
    n, mine = solved(W[:, :-1], W[:, -1])
    if mine is None:
        return n, False
    s1 = centre(interpolate(s.corrupt + [s.i], [s.S[k] for k in s.corrupt] + [mine.reshape(L, N)], 0))
    return n, bool((s1 == s.key.s1).all()) and forges(s.key.pk, s1, s.rng)


def show(wins, text, count, got):
    if wins:
        report("event", text % count, got)
    else:
        assert count < L * N and not got
        print(f"count   | {text % count} | too few for linear algebra", flush=True)


for f, place, both, wins in ((4, 0, False, False), (5, 0, False, True), (8, 0, False, True), (1, 0, True, False), (2, 0, True, True), (3, 0, True, False), (4, 1, True, True)):
    show(wins, f"A' in preparing attempt {place}, f = {f}, step 4{' and step 13' * both}, one accepted signature: %d distinct equations on the nonce", *one_attempt(f, place, both))
report("event", "A' in preparing attempt 0, f = 4, step 4, one accepted signature, with LLL", one_attempt(4, 0, False, lattice=True)[1])
report("control", "the true matrix, f = 4, step 4, with LLL", one_attempt(4, 0, False, False, True)[1])
report("control", "the true matrix, f = 5, step 4", one_attempt(5, 0, False, False)[1])
for f, attempts, wins in ((1, 1, False), (1, 2, True), (2, 2, True), (3, 2, True), (4, 2, True), (5, 1, True)):
    show(wins, f"A' in the whole session, f = {f}, {attempts} attempt{'s' * (attempts > 1)}, no signature: %d distinct equations on the share", *whole_session(f, attempts))
report("event", "A' in step 13 alone, f = 1, 2 attempts, no signature", whole_session(1, 2, False)[1])
report("control", "the true matrix, f = 1, 2 attempts", whole_session(1, 2, False, False)[1])
