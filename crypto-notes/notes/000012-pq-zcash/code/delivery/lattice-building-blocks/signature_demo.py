#!/usr/bin/env python3
"""The tree and ladder signatures at toy size, to check the algebra of the constructions.

The PRF keys have four bits, so each circuit is evaluated on its full decision tree, backward, as in the proof
of Theorem (polynomial SIS bound). Nothing here is secure: the point is that the equations hold, that the
openings stay short, and that the attacks in the text work when a rule is dropped."""
import hashlib
import itertools
import numpy as np

rng = np.random.default_rng(1)
KAPPA, D = 4, 3
TAGS = list(itertools.product((0, 1), repeat=D))


class Ring:
    """The modulus, the gadget and the key equation."""
    def __init__(self, n, q):
        self.n, self.q, self.k = n, q, q.bit_length()
        self.w = n * self.k
        self.G = np.kron(np.eye(n, dtype=object), np.array([[1 << i for i in range(self.k)]], dtype=object))

    def uniform(self, cols):
        return np.array(rng.integers(0, self.q, (self.n, cols)), dtype=object)

    def bits(self, u):
        """G^{-1}, column by column."""
        u = u % self.q
        return np.vstack([(u[r:r + 1] >> i) & 1 for r in range(self.n) for i in range(self.k)])

    def ev(self, blocks, f, x=None, prefix=()):
        """Ev(C, f), and for an input x the vector H with (C - x (x) G) H = Ev - f(x)."""
        i = len(prefix)
        if i == len(blocks):
            return f(prefix) % self.q, []
        (a0, h0), (a1, h1) = (self.ev(blocks, f, x, prefix + (b,)) for b in (0, 1))
        z = self.bits(a1 - a0)
        return (a0 + blocks[i].dot(z)) % self.q, [z] + ((h1 if x[i] else h0) if x else [])

    def commit(self, B, K):
        R = np.array(rng.integers(0, 2, (B.shape[1], KAPPA * self.w)), dtype=object)
        E = (B.dot(R) + np.hstack([b * self.G for b in K])) % self.q
        return R, [E[:, i * self.w:(i + 1) * self.w] for i in range(KAPPA)]


def pads(key, node, rows, cols, radius):
    """Two pads from the PRF, uniform in the box of this radius."""
    raw = hashlib.shake_256(repr((key, node)).encode()).digest(8 * rows * cols)
    x = np.frombuffer(raw, dtype='<u4').astype(np.int64) % (2 * radius) - radius
    return np.array(x, dtype=object).reshape(2, rows, cols)


def norm(x):
    return int(np.abs(x).max())


def check(what, ok):
    print('  %-86s %s' % (what, 'yes' if ok else 'NO'))
    assert ok


# ---- the tree
T = Ring(2, 2 ** 31 - 1)
w, m, S, S_LAST = T.w, 2 * T.w + 8, 2 ** 12, 2 ** 18
B, A = T.uniform(m), [T.uniform(w) for _ in range(D)]


def M(v):
    return np.hstack([B] + [A[j] - b * T.G for j, b in enumerate(v)]) % T.q


def grow(x, rows):
    return np.vstack([x, np.zeros((rows - x.shape[0], 1), dtype=object)])


def node(key, v):
    """S_v and the openings O_0, O_1 (steps 2 and 3)."""
    j = len(v)
    Q = pads(key, v, m + (j + 1) * w, 1, S_LAST if j == D - 1 else S)
    U = [M(v + (b,)).dot(Q[b]) % T.q for b in (0, 1)]
    Z = T.bits(U[1] - U[0])
    lift = np.vstack([np.zeros((m + j * w, 1), dtype=object), Z])
    return (U[0] + A[j].dot(Z)) % T.q, [Q[0] + lift, Q[1] + lift]


class Tree:
    def __init__(self, seed):
        self.seed = seed
        self.K = [tuple(int(b) for b in rng.integers(0, 2, KAPPA)) for _ in range(D - 1)]
        self.RE = [T.commit(B, K) for K in self.K]
        self.r0 = np.array(rng.integers(0, 2, (m, 1)), dtype=object)
        self.c = (node(seed, ())[0] + sum(self.edge(j)[0] for j in range(D - 1)) + B.dot(self.r0)) % T.q

    def edge(self, j, path=None):
        return T.ev(self.RE[j][1] + A[:j + 1], lambda x: node(x[:KAPPA], x[KAPPA:])[0],
                    None if path is None else self.K[j] + path)

    def sign(self, mu):
        pi = grow(self.r0, m + D * w)
        for j in range(D):
            W = node(self.seed if j == 0 else self.K[j - 1], mu[:j])[1][mu[j]]
            if j < D - 1:
                H = self.edge(j, mu[:j + 1])[1]
                W = W + np.vstack([self.RE[j][0].dot(np.vstack(H[:KAPPA]))] + H[KAPPA:])
            pi = pi + grow(W, m + D * w)
        return pi


def opens(mu, sigma, c, bound):
    return ((M(mu).dot(sigma) - c) % T.q == 0).all() and norm(sigma) <= bound


b1 = 2 * S_LAST
print('Tree: n = %d, q = 2^31 - 1, D = %d, last radius 2^18' % (T.n, D))
k1, k2 = Tree('one'), Tree('two')
p1, p2 = {mu: k1.sign(mu) for mu in TAGS}, {mu: k2.sign(mu) for mu in TAGS}
check('each key opens at all %d tags within b_1' % len(TAGS),
      all(opens(mu, p[mu], k.c, b1) for k, p in ((k1, p1), (k2, p2)) for mu in TAGS))
check('an opening fails at every other tag', not any(opens(nu, p1[mu], k1.c, b1) for mu in TAGS for nu in TAGS if nu != mu))
mu = TAGS[5]
check('a weighted sum opens the weighted sum of the keys', opens(mu, 3 * p1[mu] - p2[mu], 3 * k1.c - k2.c, 4 * b1))
r1, r2 = (np.array(rng.integers(0, 2, (m, 1)), dtype=object) for _ in range(2))
check('a shifted key opens', opens(mu, p1[mu] + grow(r1, m + D * w), k1.c + B.dot(r1), b1 + 1))
check('attack: two shifts of one key at weights 1 and -1 accept (r_1 - r_2; 0) at every tag',
      all(opens(nu, grow(r1 - r2, m + D * w), B.dot(r1 - r2), 1) for nu in TAGS))
rogue = lambda x: -k1.c if x == mu else 0 * k1.c
c2 = T.ev(A, rogue)[0]
H = {nu: np.vstack([np.zeros((m, 1), dtype=object)] + T.ev(A, rogue, nu)[1]) for nu in TAGS}
check('attack: a rogue key opens at every other tag, so it can sign itself',
      all(opens(nu, H[nu], c2, 1) for nu in TAGS if nu != mu))
check('attack: and its sum with the honest key opens at the chosen tag', opens(mu, H[mu], k1.c + c2, 1))
y, nu = T.uniform(1), (1 - mu[0],) + mu[1:]
z = np.zeros((m + D * w, 1), dtype=object)
z[m:m + w] = (nu[0] - mu[0]) * T.bits(y)
check('attack: anyone opens any target under the matrices of two tags side by side',
      ((M(mu).dot(z) - M(nu).dot(z) - y) % T.q == 0).all())

# ---- the ladder, with one row so that a rung of 4 w^3 columns stays small
L = Ring(1, 2 ** 19 - 1)
w, m, S = L.w, 2 * L.w + 8, 2 ** 7
B = L.uniform(m)
A = [[L.uniform(w) for _ in range(2 * w * w)] for _ in range(D)]
V = [L.bits(L.uniform(2 * w)) for _ in range(D)]
UP = [np.vstack([a.dot(V[j]) for a in A[j]]) % L.q for j in range(D)]      # row i, column c: A_i v_c
DOWN = np.zeros((2 * w * w, 2 * w), dtype=object)                         # bit i is digit t of column c
for c, t in itertools.product(range(2 * w), range(w)):
    DOWN[c * w + t, c] = -L.G[0, t]


def lnode(key, v):
    Q = pads(key, v, m, w, S)
    x = L.bits(np.hstack([B.dot(Q[0]), B.dot(Q[1])])).T.reshape(-1)
    return sum(a for a, b in zip(A[len(v)], x) if b) % L.q, x, Q


def weights(mu):
    u = [None] * D + [np.eye(w, dtype=object)[:, :1]]
    for j in reversed(range(D)):
        u[j] = V[j][:, mu[j] * w:(mu[j] + 1) * w].dot(u[j + 1])
    return u


class Ladder:
    def __init__(self, seed):
        self.seed = seed
        self.K = [tuple(int(b) for b in rng.integers(0, 2, KAPPA)) for _ in range(D - 1)]
        self.RE = [L.commit(B, K) for K in self.K]
        self.root = lnode(seed, ())[0]

    def edge(self, j, v, x=None):
        return L.ev(self.RE[j][1], lambda K: lnode(K, v)[0], x)

    def target(self, mu):
        u = weights(mu)
        t = [self.root.dot(u[0])] + [self.edge(j, mu[:j + 1])[0].dot(u[j + 1]) for j in range(D - 1)]
        return np.array([int(e[0, 0]) for e in t] + [0], dtype=object)

    def sign(self, mu):
        u, rungs, edges = weights(mu), [], []
        for j in range(D):
            _, x, Q = lnode(self.seed if j == 0 else self.K[j - 1], mu[:j])
            z = np.zeros((2 * w * w, 2 * w), dtype=object)
            z[:, mu[j] * w:(mu[j] + 1) * w] = np.outer(x, u[j + 1])
            W = Q[mu[j]]
            if j < D - 1:
                W = W + self.RE[j][0].dot(np.vstack(self.edge(j, mu[:j + 1], self.K[j])[1]))
            rungs.append(z)
            edges.append(W.dot(u[j + 1]))
        return np.concatenate([z.reshape(-1) for z in rungs] + [e.reshape(-1) for e in edges])


def apply(pi):
    """The one matrix of the ladder, applied to pi."""
    size, out = 4 * w ** 3, [0] * (D + 1)
    for j in range(D):
        z = pi[j * size:(j + 1) * size].reshape(2 * w * w, 2 * w)
        out[j] += (UP[j] * z).sum()
        out[j + 1] += (DOWN * z).sum() + B.dot(pi[D * size + j * m:D * size + (j + 1) * m])[0]
    return np.array(out, dtype=object)


print('Ladder: n = 1, q = 2^19 - 1, D = %d, radius 2^7' % D)
l1, l2 = Ladder('one'), Ladder('two')
s1, s2 = {mu: l1.sign(mu) for mu in TAGS}, {mu: l2.sign(mu) for mu in TAGS}
t1, t2 = {mu: l1.target(mu) for mu in TAGS}, {mu: l2.target(mu) for mu in TAGS}
same = lambda a, b: ((a - b) % L.q == 0).all()
check('each key opens at all %d tags, with norm below q/4' % len(TAGS),
      all(same(apply(s[mu]), t[mu]) and norm(s[mu]) < L.q / 4 for s, t in ((s1, t1), (s2, t2)) for mu in TAGS))
check('an opening fails at every other tag', not any(same(apply(s1[a]), t1[b]) for a in TAGS for b in TAGS if a != b))
a, b, c = TAGS[1], TAGS[4], TAGS[6]
total = s1[a] + s1[b] + s2[c]
check('signatures of two keys on three messages add', same(apply(total), t1[a] + t1[b] + t2[c]))
check('and one of them comes out by subtraction', same(apply(total - s1[b]), t1[a] + t2[c]))
