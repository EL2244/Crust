"""Majority Moulin's check with hashed coins does not bear resets (security/randomness-stateless.md; Algorithm 2 of specs/moulin-majority.md).

Run: python3 randomness-stateless-moulin-coins.py        (about two minutes on four cores)
Models: steps 2 to 6 for a batch of four attempts, among three parties at degree 1, over the field of degree 8 over P. Each coin is a hash of the view, which holds all sums returned so far.
The right factors hold the mask of an ML-DSA-65 key at the places of section 7.1, and the key less this mask has opened in the true run. All other factors are random values.
Ideal: the rest of the batch, and the padded products of steps 2 and 4, which the play does not read. Nobody is corrupt. The coordinator resets all parties and returns false sums, for which a number in the view stands.
"""
from numba import njit, prange, uint64

from _mldsa65 import *

P, E = 240 * Q * 8192 + 1, 8
draw = lambda *label: np.random.default_rng(list(shake256(repr(label).encode(), 32)))
coin = lambda view: draw("coin", view).integers(0, P, E)


@njit(inline="always")
def times(a, b):  # a b mod P, with the quotient in floating point
    r = np.int64(uint64(a) * uint64(b) - uint64(float(a) * float(b) / P) * uint64(P))
    return r + P if r < 0 else r - P if r >= P else r


@njit
def over(a):
    r, e = 1, P - 2
    while e:
        r, a, e = times(r, a) if e & 1 else r, times(a, a), e >> 1
    return r


@njit
def mul8(a, b):  # the product modulo Z^8 - 7
    low, high = np.zeros(E, np.int64), np.zeros(E, np.int64)
    for i in range(E):
        for j in range(E):
            if i + j < E:
                low[i + j] += times(a[i], b[j])
            else:
                high[i + j - E] += times(a[i], b[j])
    return (low + 7 * high) % P


@njit
def reduce_rows(M, unknowns):  # Gauss-Jordan elimination mod P, in place. It gives the rank.
    rank = 0
    for c in range(unknowns):
        p = rank
        while p < len(M) and M[p, c] == 0:
            p += 1
        if p == len(M):
            continue
        row = M[p].copy()
        M[p] = M[rank]
        inv = over(row[c])
        for k in range(c, len(row)):
            row[k] = times(row[k], inv)
        M[rank] = row
        for r in range(len(M)):
            f = M[r, c]
            if r != rank and f:
                for k in range(c, len(row)):
                    M[r, k] = (M[r, k] - times(f, row[k])) % P
        rank += 1
    return rank


@njit
def inverse8(a):
    M = np.zeros((E, E + 1), np.int64)
    for j in range(E):
        unit = np.zeros(E, np.int64)
        unit[j] = 1
        M[:, j] = mul8(a, unit)
    M[0, E] = 1
    reduce_rows(M, E)
    return M[:, E].copy()


@njit
def others(points, at):  # for each j, the product of at - points[i] over i other than j
    out, acc = np.zeros_like(points), np.zeros(E, np.int64)
    acc[0] = 1
    for j in range(len(points)):
        out[j] = acc
        acc = mul8(acc, (at - points[j]) % P)
    acc = np.zeros(E, np.int64)
    acc[0] = 1
    for j in range(len(points) - 1, -1, -1):
        out[j] = mul8(out[j], acc)
        acc = mul8(acc, (at - points[j]) % P)
    return out


@njit(parallel=True)
def scales(points):  # the inverses of the denominators of the Lagrange weights
    out = np.zeros_like(points)
    for j in prange(len(points)):
        out[j] = inverse8(others(points, points[j])[j])
    return out


@njit(parallel=True)
def evaluate(points, scale, values, ats):  # values[v, j] are the values at points[j]. It gives each polynomial v at each point of ats.
    out = np.zeros((len(values), len(ats), E), np.int64)
    for t in prange(len(ats)):
        w = others(points, ats[t])
        for j in range(len(points)):
            w[j] = mul8(w[j], scale[j])
            for v in range(len(values)):
                out[v, t] = (out[v, t] + mul8(w[j], values[v, j])) % P
    return out


@njit(parallel=True)
def fold(weights, factors):  # the sum over the pieces j of weights[j, i] times factors[j, i]
    out = np.zeros((factors.shape[1], E), np.int64)
    for i in prange(factors.shape[1]):
        for j in range(len(factors)):
            for c in range(E):
                out[i, c] = (out[i, c] + times(weights[j, i, c], factors[j, i])) % P
    return out


@njit(parallel=True)
def scaled(weights, powers):
    out = np.zeros_like(powers)
    for j in prange(len(powers)):
        for i in range(powers.shape[1]):
            out[j, i] = mul8(weights[j], powers[j, i])
    return out


@njit
def powers_of(g, relation):  # g to the number of the relation of each product
    out, acc, at = np.zeros((len(relation), E), np.int64), g.copy(), 1
    for n in range(len(relation)):
        while at < relation[n]:
            acc, at = mul8(acc, g), at + 1
        out[n] = acc
    return out


lift = lambda xs: np.concatenate([np.array(xs, np.int64)[:, None], np.zeros((len(xs), E - 1), np.int64)], 1)
product = lambda A, B: np.array((A.astype(object) @ B.astype(object)) % P, dtype=np.int64)


class Check:
    """The honest parties, as functions of their shares and of the view."""

    def __init__(s, m1, m2, x, y, relation):
        rng, root = draw("shares", m1), pow(7, (P - 1) // m1, P)
        share = lambda v, slope: [(v + i * slope) % P for i in (1, 2, 3)]
        s.x, s.y = (share(v.reshape(m1, m2), rng.integers(0, P, (m1, m2))) for v in (x, y))
        s.pair = share(rng.integers(0, P, (2, 1, E)), rng.integers(0, P, (2, 1, E)))
        s.roots, s.places = lift([pow(root, j, P) for j in range(m1)]), lift(range(m2 + 1))
        s.scale, s.powers = (scales(s.roots), scales(s.places)), powers_of(coin("start"), relation).reshape(m1, m2, E)

    def weights(s, view):  # public: the weights of the pieces at the first coin, for the left and the right factors
        w = np.array([mul8(a, b) for a, b in zip(others(s.roots, coin(view)), s.scale[0])])
        return scaled(w, s.powers), np.broadcast_to(w[:, None], s.powers.shape)

    def lists(s, view, last_views, parties):
        """Steps 3 to 6 at these parties: one view after the sums of step 2, and one reset for each view after the sums of step 4. It gives the listed shares of x and y."""
        w, out = s.weights(view), []
        for i in parties:
            out += [np.concatenate([s.pair[i][k], fold(w[k], v[i])]) for k, v in enumerate((s.x, s.y))]
        return evaluate(s.places, s.scale[1], np.array(out), np.array([coin(v) for v in last_views]))


def attack(check, m1, m2, firsts, moves=True):
    """Gives the resets, the rank, all right factors, and the left factors at eight places of each piece."""
    rows, left, resets = [], [], 0
    for u in range(firsts):
        views = [("first sums", u, "last sums", t * moves) for t in range(m2 + 1)]
        x1, y1, x2, y2 = check.lists(("first sums", u), views, (0, 1))
        resets, coins = resets + len(views), np.array([coin(v) for v in views])
        if len({c.tobytes() for c in coins}) <= m2:
            return resets, None, None, None
        x, y = evaluate(coins, scales(coins), np.array([(2 * x1 - x2) % P, (2 * y1 - y2) % P]), check.places[1:])
        wx, wy = check.weights(("first sums", u))
        rows += [np.concatenate([wy[:, 0, c], y[:, c]]) for c in range(E)]
        left += [[np.append(wx[:, i, c], x[i, c]) for i in range(8)] for c in range(E)]
    rows, left = np.array(rows), np.array(left).swapaxes(0, 1).copy()
    rank = reduce_rows(rows, m1)
    if rank < m1 or min(reduce_rows(M, m1) for M in left) < m1:
        return resets, rank, None, None
    return resets, rank, rows[:m1, m1:], left[:, :m1, m1].T


def small(m1, m2, firsts, moves=True):
    x, y = draw("factors", m1).integers(0, P, (2, m1 * m2))
    resets, rank, right, left = attack(Check(m1, m2, x, y, np.arange(1, m1 * m2 + 1)), m1, m2, firsts, moves)
    won = right is not None and (right.ravel() == y).all() and (left == x.reshape(m1, m2)[:, :8]).all()
    return f"{m1} pieces of {m2}, {firsts} first coins: {resets} resets, " + (f"rank {rank} of {m1}" if rank else "one point for a polynomial"), won


for m1, m2 in ((16, 20), (64, 70)):
    report("event", *small(m1, m2, m1 // E))
    report("control", *small(m1, m2, m1 // E - 1))
text, won = small(16, 20, 2, moves=False)
report("control", "the last coin does not move, " + text, won)

rng, total, before, m1, m2 = draw("key"), 4 * 72329, 4 * 69020, 512, 566
key, mask, psi = Key(rng), rng.integers(0, P, (11, N)), pow(7, (P - 1) // 512, P)
slots = np.array([[pow(psi, (2 * k + 1) * i % 512, P) for k in range(N)] for i in range(N)])
back = np.array([[pow(psi, -(2 * k + 1) * i % 512, P) * pow(N, -1, P) % P for i in range(N)] for k in range(N)])
opened = (np.concatenate([key.s1, key.s2]) - mask) % P
x, y = rng.integers(1, P, (2, m1 * m2))
x[total:], y[total:] = 0, 0
y[before:before + 4 * 2816] = np.tile(product(mask, slots)[:, ::-1].T.ravel(), 4)
steps = np.ones(m1 * m2, np.int64)
steps[before:before + 4 * 2816] = np.arange(4 * 2816) % 11 == 0  # relations of eleven products
resets, rank, right, left = attack(Check(m1, m2, x, y, np.cumsum(steps)), m1, m2, m1 // E)
print(f"full size: {resets} resets, rank {rank} of {m1}; right factors found {(right.ravel() == y)[:total].sum()} of {total}; left factors found {(left == x.reshape(m1, m2)[:, :8]).sum()} of {left.size} tried")
found = right.ravel()[before:before + 2816].reshape(N, 11).T[:, ::-1]
s = centre((opened + product(found, back)) % P, P)
report("event", "the mask of the key, beside the key less the mask from the true run", forges(key.pk, s[:L], rng))
