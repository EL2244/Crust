"""A comb for P-384 in eight lanes, with a tree in each lane or with one doubling done as two sums, run on points and counted in vector multiplications.

Lane j holds the eight entries of column j. A point at scale f is (x f^2, 2 y f^3). All results end at one scale."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../programs")
from curves import P384 as curve


class Lanes:
    def __init__(self, p): self.p, self.products = p, 0

    def mul(self, a, b):
        self.products += 1
        return [x * y % self.p for x, y in zip(a, b)]

    def lin(self, *terms): return [sum(c * v[i] for c, v in terms) % self.p for i in range(8)]

    def open(self, P, Q, l, W):
        """x of P + Q at the scale times 2 h l, and 2y as a function of C; h is the difference of the x-coordinates, W = (2 h l)^2 and C = W h l"""
        m, w = self.mul(self.lin((1, Q[1]), (-1, P[1])), l), self.mul(W, self.lin((1, P[0]), (1, Q[0])))
        x = self.lin((1, self.mul(m, m)), (-1, w))
        return x, lambda C: self.lin((-1, self.mul(m, self.lin((2, x), (-1, w)))), (-1, self.mul(C, self.lin((1, P[1]), (1, Q[1])))))

    def sum(self, P, Q, l, W, C):
        x, n = self.open(P, Q, l, W)
        return x, n(C)

    def dx(self, P, Q): return self.lin((1, Q[0]), (-1, P[0]))

    def powers(self, q):
        W = self.lin((4, self.mul(q, q)))
        return W, self.mul(W, q)


def turn(a, k): return [a[i ^ k] for i in range(8)]
def mix(odd, even): return [(odd if i % 2 else even)[i] for i in range(8)]
def odd(a): return mix(a, turn(a, 1))
def even(a): return mix(turn(a, 1), a)


def first(L, E):
    """E[r] = (x, 2y) of entry r in each lane. The four sums of pairs, and half their scale."""
    h = [L.dx(E[i], E[i + 1]) for i in (0, 2, 4, 6)]
    a, b = L.mul(h[0], h[1]), L.mul(h[2], h[3])
    G = L.mul(a, b)
    W, C = L.powers(G)
    return [L.sum(E[2 * i], E[2 * i + 1], L.mul(h[i ^ 1], b if i < 2 else a), W, C) for i in range(4)], G


def tree(L, E):
    """Returns X, N and the scale; lane i holds its sum A_i. The idle lanes of the products across lanes make the cube of the second level."""
    M, dx = L.mul, L.dx
    S, G = first(L, E)
    h = [dx(S[0], S[1]), dx(S[2], S[3])]
    Q = M(*h)
    W = L.lin((4, M(Q, Q)))
    U, V = L.open(S[0], S[1], h[1], W), L.open(S[2], S[3], h[0], W)
    d = dx(U, V)
    g = M(M(G, Q), d)                               # the lane's own factor
    s = M(mix(W, g), mix(Q, turn(g, 1)))            # odd: cubes of the odd lanes; even: the product over a pair
    t = M(mix(turn(W, 1), s), mix(turn(Q, 1), turn(s, 2)))       # odd: cubes of the even lanes; even: over four lanes
    u = M(mix(turn(even(s), 2), t), turn(even(t), 4))            # odd: over the other pairs; even: over all
    C, l = mix(s, turn(t, 1)), M(turn(g, 1), odd(u))
    return *L.sum((U[0], U[1](C)), (V[0], V[1](C)), l, *L.powers(M(d, l))), L.lin((8, even(u)))


def pairs(L, E):
    """Each odd lane sums its column to R, each even lane to two halves A and B. The two lanes of a pair form R + A and R + B, and share the
    multiplications of the last sum. Returns X, N and the scale; lanes 2j and 2j + 1 both hold 2 A_(2j+1) + A_(2j)."""
    M, lin, dx = L.mul, L.lin, L.dx
    S, G = first(L, E)
    h = [dx(S[0], S[1]), dx(S[2], S[3])]
    Q = M(*h)
    W, C = L.powers(Q)
    U, V = L.sum(S[0], S[1], h[1], W, C), L.sum(S[2], S[3], h[0], W, C)
    f = M(G, Q)                                     # the scale is 4 f
    # odd lanes: R = U + V over the neighbour's scale; even lanes: A = U and B = V times the neighbour's factor, in the same multiplications
    d = odd(dx(U, V))
    q = M(d, turn(f, 1))
    W, C = L.powers(q)
    m = M(mix(lin((1, V[1]), (-1, U[1])), U[0]), mix(turn(f, 1), W))
    w = M(mix(lin((1, U[0]), (1, V[0])), V[0]), W)
    s = M(mix(m, U[1]), mix(m, C))
    x = lin((1, s), (-1, w))
    t = M(mix(m, V[1]), mix(lin((2, x), (-1, w)), C))
    n = lin((-1, t), (-1, M(C, lin((1, U[1]), (1, V[1])))))
    R, T = (odd(x), odd(n)), (mix(turn(m, 1), w), lin((2, mix(turn(s, 1), t))))
    h = dx(R, T)
    Q4 = M(h, turn(h, 1))
    S = L.sum(R, T, turn(h, 1), *L.powers(Q4))
    # the last sum, in both lanes of a pair: eight multiplications in four
    U, V = (odd(S[0]), odd(S[1])), (even(S[0]), even(S[1]))
    h = dx(U, V)
    g = M(mix(q, Q4), mix(f, h))
    g = M(g, turn(g, 1))
    A = M(g, turn(g, 2))
    t = M(mix(turn(g, 2), A), turn(A, 4))           # odd: the product over the other pairs; even: over all
    l, scale = odd(t), lin((32, even(t)))
    t = M(mix(lin((1, V[1]), (-1, U[1])), h), l)
    m, q = odd(t), even(t)
    t = M(t, t)
    W = lin((4, even(t)))
    u = M(mix(lin((1, U[0]), (1, V[0])), q), W)
    x = lin((1, odd(t)), (-1, odd(u)))
    t = M(mix(m, even(u)), mix(lin((2, x), (-1, odd(u))), lin((1, U[1]), (1, V[1]))))
    return x, lin((-1, odd(t)), (-1, even(t))), scale


def run(program, seed=1):
    """The number of vector multiplications; every lane is compared with the multiple of G that it should hold."""
    rnd, p = random.Random(seed), curve.p
    k = [[rnd.randrange(1, curve.n) for _ in range(8)] for _ in range(8)]
    pts = [[curve.multiple(v) for v in row] for row in k]
    L = Lanes(p)
    X, N, s = program(L, [([q[0] for q in row], [2 * q[1] % p for q in row]) for row in pts])
    assert len(set(s)) == 1
    for i in range(8):
        x, y = curve.multiple(sum(row[i] if program is tree else 2 * row[i | 1] + row[i & 6] for row in k))
        assert (X[i], N[i]) == (x * s[i]**2 % p, 2 * y * s[i]**3 % p)
    return L.products
