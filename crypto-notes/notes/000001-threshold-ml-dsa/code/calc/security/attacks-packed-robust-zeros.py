"""The packed robust signer: one corrupt dealer stalls a batch, or shifts its packed values, and nobody is named.

Run: python3 attacks-packed-robust-zeros.py
The steps. N parties bear f corrupt ones. A polynomial packs k values at the points -1, ..., -k, and Z is the product
of X + 1, ..., X + k. Put t = N - f and t' = N - 2f. To take a polynomial is to find one on which t points agree.
  Deal: a dealer shares polynomials g of degree t' - 1 - k, and Z g is a zero. The first t' - k parties after the dealer
    draw their points from seeds, and the others get theirs as items. The dealer hashes a header, the hash gives 12
    rows of weights, and it publishes for each row a mask polynomial plus the weighted sum of the g. A party whose
    points miss these responses, or the header, names the dealer. The zeros of all dealers add up.
  Open: products of degree 2 (f + k - 1) lie in a column of t' rows with f zeros. Party i sends king j the value at j
    of the polynomial through its t' points, plus the sum of j^a times its point of zero a. King j takes the result at
    degree t' - 1 and sends each party its point of the polynomial through the k values. Each party takes over the
    kings at degree t' - 1. No other check of products runs.
The rule: the header holds a hash of each party's points of the g. Without the rule it covers the masks alone.
The move: the dealer reads the weights and picks a vector alpha that all 12 rows send to zero, which exists once a
dealing holds more than 12 polynomials g. It adds alpha times an offset to the items of each party l. With random offsets no king finds t agreeing points. With the offsets D(l) / Z(l),
for a D of degree t' - 1 that is zero at the parties with seeds, all points lie on a new polynomial, and D has k free
coefficients, so the dealer chooses the shift of each of the k values.
Ideal: channels, and signatures on items. The field is that of q, and nothing in the move reads its size.
Controls: the same moves under the rule, with the items changed after the header or before it.
"""
import numpy as np

from _mldsa65 import Q, inverse, power, report, shake256, solve

FORMS = 12


def powers(xs, count):
    return np.stack([power(np.asarray(xs) % Q, e) for e in range(count)], 1)


def dot(a, b):
    """A matrix product modulo q, on halves of a, so that no sum passes 63 bits."""
    return ((a >> 12) @ b % Q * 4096 + (a & 4095) @ b) % Q


def kernel(M):
    """A nonzero vector that M sends to zero, or None."""
    for size in range(1, M.shape[1]):
        x, fits = solve(M[:, :size], -M[:, size])
        if x is not None and fits:
            return np.concatenate([x, [1], np.zeros(M.shape[1] - size - 1, dtype=np.int64)])
    return None


def through(xs, ys):
    """Coefficients of the least polynomials through the columns of ys."""
    V = powers(xs, len(xs))
    return np.stack([solve(V, y)[0] for y in ys.T], 1)


def take(xs, y, degree, agree):
    """Berlekamp and Welch: a polynomial of this degree through 'agree' of the points, or None."""
    for errors in range(len(xs) - agree + 1):
        V = powers(xs, degree + errors + 1)
        x, fits = solve(np.concatenate([V, -y[:, None] * V[:, :errors] % Q], 1), y * V[:, errors] % Q)
        if x is not None and fits:
            locator = (dot(V[:, :errors], x[degree + errors + 1:]) + V[:, errors]) % Q
            good = np.flatnonzero(locator)[:degree + 1]
            found = through(xs[good], y[good, None])[:, 0]
            if (dot(V[:, :degree + 1], found) == y).sum() >= agree:
                return found
    return None


class Setting:
    def __init__(self, n, f, k):
        self.n, self.f, self.k, self.t, self.rows = n, f, k, n - f, n - 2 * f
        self.x, self.slots = np.arange(1, n + 1), -np.arange(1, k + 1)
        self.Z = np.ones(n, dtype=np.int64)
        for s in self.slots:
            self.Z = self.Z * (self.x - s) % Q


def header(points, rule, f):
    """One hash for each party: of its points of the masks, and under the rule of its points of the g."""
    return [shake256((p if rule else p[f:]).tobytes(), 32) for p in points]


def weights(hashes, f):
    return np.random.default_rng(list(shake256(b"".join(hashes), 16))).integers(0, Q, (FORMS, f))


def deal(S, dealer, rng, rule, move=None, early=False, goal=None):
    """Gives each party's points of the g and the masks, the header and the responses."""
    free = S.rows - S.k
    seeded = (dealer + np.arange(free)) % S.n  # the places of the parties after the dealer
    coefficients = through(S.x[seeded], rng.integers(0, Q, (free, S.f + FORMS)))
    points = dot(powers(S.x, free), coefficients)
    hashes, alpha = header(points, rule, S.f), None
    if move:
        alpha, offset = kernel(weights(hashes, S.f)), rng.integers(1, Q, S.n)
        if move == "shift":
            D = through(np.concatenate([S.x[seeded], S.slots]), np.concatenate([np.zeros(free, dtype=np.int64), goal])[:, None])
            offset = dot(powers(S.x, S.rows), D)[:, 0] * inverse(S.Z) % Q
        offset[seeded] = 0
        points[:, :S.f] = (points[:, :S.f] + offset[:, None] * alpha) % Q
        if early:
            hashes = header(points, rule, S.f)
    responses = (dot(coefficients[:, :S.f], weights(hashes, S.f).T) + coefficients[:, S.f:]) % Q
    return points, hashes, responses, alpha


def complains(S, place, points, hashes, responses, rule):
    """The test of one party on its own points."""
    fold = (dot(weights(hashes, S.f), points[:S.f]) + points[S.f:]) % Q
    return header([points], rule, S.f)[0] != hashes[place] or bool((fold != dot(powers([S.x[place]], len(responses)), responses)[0]).any())


def batch(S, seed, rule, move=None, early=False):
    """Gives the number of parties that name party 1, the opened values less the true ones or None, and the dealer's aim."""
    rng = np.random.default_rng(seed)
    goal, zeros, naming, aim = rng.integers(1, Q, S.k), np.zeros((S.n, S.f), dtype=np.int64), 0, None
    for dealer in (1, 2, 3):  # the first is corrupt
        points, hashes, responses, alpha = deal(S, dealer, rng, rule, *((move, early, goal) if dealer == 1 else ()))
        named = sum(complains(S, l, points[l], hashes, responses, rule) for l in range(S.n) if l != dealer - 1)
        if named:
            naming += named
            continue  # a dealing with a true complaint leaves the batch
        zeros = (zeros + S.Z[:, None] * points[:, :S.f]) % Q
        if alpha is not None:
            aim = dot(powers(S.x[:S.rows], S.f), alpha)[:, None] * goal % Q
    a, b = rng.integers(0, Q, (2, S.f + S.k, S.rows))
    V, W = powers(S.x, S.f + S.k), powers(S.slots, S.f + S.k)
    held, true = dot(V, a) * dot(V, b) % Q, dot(W, a) * dot(W, b) % Q
    symbols = dot(powers(S.x, S.rows), through(S.x[:S.rows], held.T))  # king by party
    vectors = (symbols + dot(powers(S.x, S.f), zeros.T)) % Q
    replies = []
    for vector in vectors:
        taken = take(S.x, vector, S.rows - 1, S.t)
        if taken is None:
            return naming, None, aim
        values = dot(powers(S.slots, S.rows), taken)
        replies.append(dot(powers(S.x, S.k), through(S.slots, values[:, None]))[:, 0])
    fragments = [take(S.x, column, S.rows - 1, S.t) for column in np.array(replies).T[:S.k]]  # k parties fix the result
    fragments = dot(powers(S.x[:S.rows], S.rows), np.array(fragments).T)
    opened = dot(powers(S.slots, S.k), through(S.x[:S.k], fragments.T))
    return naming, (opened - true).T % Q, aim


for n, f, k in ((100, 20, 10), (100, 16, 18)):
    S, name = Setting(n, f, k), f"N = {n}, f = {f}, k = {k}"
    naming, error, _ = batch(S, 1, False)
    print(f"honest  | {name}: {naming} complaints, {int((error != 0).sum())} of {error.size} opened values false")
    naming, error, _ = batch(S, 2, False, "stall")
    report("event", f"{name}, random offsets: {naming} complaints", error is None and not naming, ("no king takes", "opened"))
    naming, error, aim = batch(S, 3, False, "shift")
    report("event", f"{name}, chosen shift: {naming} complaints, {int((error != 0).sum())} of {error.size} opened values false",
           not naming and error.any() and (error == aim).all(), ("shifted as the dealer chose", "not so"))
    for move in ("stall", "shift"):
        for early in (False, True):
            naming, error, _ = batch(S, 4, True, move, early)
            report("control", f"{name}, {move} under the rule, items changed {'before' if early else 'after'} the header: {naming} complaints",
                   error is None or error.any() or not naming, ("harm", "dealer named, values true"))
