"""How a reader of Rime's messages finds pieces modulo small numbers. The reader's functions take public values and
messages, and held_by gives the pieces of the corrupt parties. right and right_up_to_ones serve the judge, who holds the true pieces."""
from _rime_play import *


@contextmanager
def changed_in(module, name, new):
    """As changed(), for a name that other modules use for another function."""
    old = getattr(module, name)
    setattr(module, name, lambda *a, **k: new(old, *a, **k))
    try:
        yield
    finally:
        setattr(module, name, old)


def lift(g, z, w, terms):
    """z is the first part of y + sum of c s mod q, over the pairs (c, L times the image of s) in terms, and w lies near
    the image of y. Gives L y + sum of c L s over the integers in the first part, and in the second part the same less
    L times the small error of w. Modulo L only the sum of c L s is left."""
    P = g.P
    one = P.L * z % q
    image = core.image(P, g.rho, np.concatenate([one, np.zeros(P.n2, np.int64)]))
    return core.centred(np.concatenate([one, (P.L * w + sum(core.times(c, t) for c, t in terms) - image) % q]))


def is_short(x):
    """Values under a uniform mask have a root mean square of q / 3.46, and those under no mask stay below q / 10."""
    return float(np.sqrt(np.mean(x.astype(float)**2))) < q / 7


def centre(co, i, k):
    """The centre of the cells that party i opened for attempt k."""
    return core.opened(Record(T=1, cells=True, n2=co.P.n2), co.m[i].sw, [co.m[i].pad])[k]


def share_image(g, i, S): return core.share_image(g.P, g.images, i, S)


def held_by(key, corrupt): return {U: s for i in corrupt for U, s in key.shares[i].pieces.items()}


def hidden_part(P, i, S, known, d, x):
    """x is d times L times the share of i, modulo L. Takes the known pieces out. Gives {U: weight} of the other pieces
    with a weight below L, and d times their weighted sum modulo L."""
    weights = {U: core.weight(P, i, S, U) for U in core.held(P, i)}
    x = x - core.times(d, sum((w * known[U] for U, w in weights.items() if U in known), np.zeros(len(x), np.int64)))
    return {U: w for U, w in weights.items() if U not in known and w % P.L}, x % P.L


def matrix(d):
    """The matrix of the product by d."""
    return np.array([core.rotate(d, e) for e in range(256)]).T


def solve_bits(rows):
    """rows holds pairs (M, x) with M s = x modulo 2 for each polynomial. Gives one solution and the rank, or None."""
    M = np.concatenate([np.concatenate([m, x.reshape(-1, len(m)).T], 1) for m, x in rows]).astype(np.uint8) % 2
    pivots = []
    for col in range(256):
        live = len(pivots) + np.flatnonzero(M[len(pivots):, col])
        if len(live):
            M[[len(pivots), live[0]]] = M[[live[0], len(pivots)]]
            others = np.flatnonzero(M[:, col])
            M[others[others != len(pivots)]] ^= M[len(pivots)]
            pivots.append(col)
    if M[len(pivots):].any():
        return None
    s = np.zeros((256, M.shape[1] - 256), np.int64)
    s[pivots] = M[:len(pivots), 256:]
    return s.T.flatten(), len(pivots)


def rank_mod_q(M):
    M, rank = M % q, 0
    for col in range(M.shape[1]):
        live = rank + np.flatnonzero(M[rank:, col])
        if len(live):
            M[[rank, live[0]]] = M[[live[0], rank]]
            M[rank] = M[rank] * pow(int(M[rank, col]), -1, q) % q
            M[rank + 1:] = (M[rank + 1:] - np.outer(M[rank + 1:, col], M[rank])) % q
            rank += 1
            if rank == len(M):
                break
    return rank


def right(guess, true, m): return "none" if guess is None else f"{int((guess % m == true % m).sum())} of {len(true)}"


def right_up_to_ones(guess, true):
    """The polynomials that are right modulo 2, as they stand or after each coefficient is flipped."""
    same = (guess % 2 == true % 2).reshape(-1, 256)
    return int((same.all(1) | ~same.any(1)).sum())
