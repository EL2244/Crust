"""Feldman's check on ML-DSA-65: what each of the two images of a share hides and binds (ideas/across/keys.md and cheaters.md).

Run: python3 attacks-images-of-shares.py      (under a minute)
Real: the ring, the matrix and the sizes of ML-DSA-65, and the verifier of the package cryptography as the judge of a key.
A dealer shares a stock key among N parties at threshold T, over ideal private channels, and publishes the images of the
coefficients of its polynomial. A party takes its share if the image of the share equals the published polynomial at its point.
The bare image of x is A x. The full image of (x1, x2) is A x1 + x2, and then both parts of the key are shared.
In the last part a dealer hands out one piece in [-4, 4] with its image, and the holder may also test that the piece is short.
"""
from _mldsa65 import *
from _stock_judge import stock_takes

SEEDS = range(5)


def at(coefficients, x):
    """A polynomial with vector coefficients at the point x."""
    return sum(c * pow(x, j, Q) % Q for j, c in enumerate(coefficients)) % Q


def preimage(A, u):
    """The x with A x = u on the first five rows, one small system for each root, and whether the sixth row agrees."""
    uh, x, fits = ntt(u), np.zeros((L, N), dtype=np.int64), True
    for r in range(N):
        x[:, r], ok = solve(A[:, :, r], uh[:, r])
        fits &= ok
    return intt(x), fits


class Deal:
    def __init__(self, seed, T, n, full):
        self.rng, self.T, self.full = np.random.default_rng(seed), T, full
        self.key = Key(self.rng)
        self.f1 = [self.key.s1 % Q] + [self.rng.integers(0, Q, (L, N)) for _ in range(T - 1)]
        self.f2 = [self.key.s2 % Q] + [self.rng.integers(0, Q, (K, N)) for _ in range(T - 1)]
        self.public = [self.image(a, b) for a, b in zip(self.f1, self.f2)]
        self.shares = {i: (at(self.f1, i), at(self.f2, i)) for i in range(1, n + 1)}

    def image(self, x1, x2):
        return (apply(self.key.A, x1) + x2 * self.full) % Q

    def takes(self, i, share):
        """Feldman's check at party i."""
        return bool((self.image(*share) == at(self.public, i)).all())


def outsider(seed, T, n, full):
    """Nobody is corrupt. A reader solves the images of the shares of T parties and interpolates."""
    d = Deal(seed, T, n, full)
    S = list(range(n - T + 1, n + 1))
    read = [preimage(d.key.A, at(d.public, i))[0] for i in S]
    shares = sum(bool((x == d.shares[i][0]).all()) for i, x in zip(S, read))
    return shares, stock_takes(d.key.pk, centre(interpolate(S, read, 0)))


def false_share(seed, T, n, full):
    """A corrupt dealer hands party 1 another first part, and under the full image a second part that keeps the image."""
    d = Deal(seed, T, n, full)
    S = list(range(1, T + 1))
    holds = lambda: stock_takes(d.key.pk, centre(interpolate(S, [d.shares[i][0] for i in S], 0)))
    honest = all(d.takes(i, share) for i, share in d.shares.items()) and holds()
    x1 = d.rng.integers(0, Q, (L, N))
    d.shares[1] = x1, (at(d.public, 1) - apply(d.key.A, x1)) % Q
    return honest, d.takes(1, d.shares[1]), holds()


def same_image(seed, T, n, rows):
    """Under bare images on the first rows of A, a corrupt dealer looks for another share with the image of the true one.
    At each root it fixes the last entry of a difference to 1 and solves for the others, and takes 0 where nothing fits."""
    d = Deal(seed, T, n, 0)
    A, gap = d.key.A[:rows], np.zeros((L, N), dtype=np.int64)
    for r in range(N):
        x, fits = solve(A[:, :L - 1, r], -A[:, L - 1, r])
        gap[:, r] = np.append(x, 1) * fits
    false = (d.shares[1][0] + intt(gap)) % Q
    return bool(gap.any() and (apply(A, false) == at(d.public, 1)[:rows]).all())


def moved_piece(seed, moved, tested):
    """The dealer moves one coefficient of the first part inside [-4, 4] and keeps the full image. Whether the holder takes it."""
    piece = Key(np.random.default_rng(seed))
    x1 = piece.s1.copy()
    x1[0, 0] += moved * (1 if x1[0, 0] < ETA else -1)
    x2 = centre(piece.t - apply(piece.A, x1))
    short = max(np.abs(x1).max(), np.abs(x2).max()) <= ETA
    return bool(((apply(piece.A, x1) + x2) % Q == piece.t).all() and (short or not tested))


def read_piece(seed, full):
    """An outsider solves the image of a short piece."""
    piece = Key(np.random.default_rng(seed))
    return bool((centre(preimage(piece.A, (piece.t - piece.s2 * (1 - full)) % Q)[0]) == piece.s1).all())


def line(kind, text, results, want):
    assert all(r == want for r in results), (text, results)
    print(f"{kind:7} | {text} | {len(results)} of {len(results)} keys")


for T, n in ((3, 5), (17, 25)):
    seeds = SEEDS if T == 3 else SEEDS[:2]
    line("event", f"{T} of {n}, bare images: an outsider reads all {T} shares that it tries, and forges", [outsider(s, T, n, 0) for s in seeds], (T, True))
    line("control", f"{T} of {n}, full images: the same steps give no share and no forgery", [outsider(s, T, n, 1) for s in seeds], (0, False))
    line("event", f"{T} of {n}, full images: true shares pass and give the key, a false share passes too, and with it the first {T} shares do not give the key", [false_share(s, T, n, 1) for s in seeds], (True, True, False))
    line("control", f"{T} of {n}, bare images: true shares pass and give the key, and the same false first part is refused", [false_share(s, T, n, 0)[:2] for s in seeds], (True, False))
line("control", "bare images: the dealer finds no other share with the image of the true one", [same_image(s, 3, 5, K) for s in SEEDS], False)
line("event", "the same search on an image of four rows, which has a kernel: a false share passes", [same_image(s, 3, 5, 4) for s in SEEDS], True)
line("event", "a short piece under its bare image: an outsider reads it", [read_piece(s, 0) for s in SEEDS], True)
line("control", "under its full image: the same steps do not give it", [read_piece(s, 1) for s in SEEDS], False)
line("event", "a short piece under its full image, no test of length: a moved first part is taken", [moved_piece(s, 1, False) for s in SEEDS], True)
line("control", "the holder tests the length of both parts: it is refused", [moved_piece(s, 1, True) for s in SEEDS], False)
line("honest", "the true piece is taken under this test", [moved_piece(s, 0, True) for s in SEEDS], True)
