"""The second nonce on a grid (proofs/glaze-grid-nonce.md): rows, the leaves of the tree, the leaf condition of the key check and its tail."""
from _glaze_joined import *

CAP, TRIES = LN2, 9 / 4  # the bound of the leaf condition, and M
STEPS_OF_Q = [n for n in range(256, 8200) if (Q - 1) % n == 0]


class Grid(Row):
    """A row of the joined form whose images lie on a grid: no variance is kept back for the rounding of cells."""
    @property
    def variances(r):
        return tuple(Fraction(d ** 2, r.signers) - 256 for d in (r.dev1, r.dev2, r.dev0))


class Coarse(Row):
    """A rival: plain rounding, with cells of 9 bits on the centred row."""
    @property
    def variances(r):
        a, b, _ = Row.variances.fget(r)
        return a, b, Fraction(r.dev0 ** 2, r.signers) - Fraction(16368 ** 2, 12) - 256


class Coarser(Coarse):
    """The same with 1,536 cells on the plain rows."""
    @property
    def variances(r):
        a, _, c = Coarse.variances.fget(r)
        return a, Fraction(r.dev2 ** 2, r.signers) - Fraction(5456 ** 2, 12) - 256, c


def leaves(f):
    """The variances at the leaves, from the values at the 128 roots in the upper half plane, by rising angle. Each leaf stands for two places."""
    f = f[..., None, :]
    while f.shape[-1] > 1:
        h = f.shape[-1] // 2
        a, b = f[..., :h], f[..., :h - 1:-1]
        m = (a + b) / 2
        f = np.concatenate([m, a * b / m], -2)
    return f[..., 0]


def spectra(g, r):
    """g: values |x_j|^2 / sigma_j^2 at the roots, the first part summed, then the plain rows, then the centred row. It gives the variance
    of each row of the second part given all that was drawn before, at the least kappa that the check allows."""
    s = np.cumsum(g, -2)
    s = s / s[..., -1:, :] * (1 - float(r.omega2))
    v = np.array([float(r.variances[1])] * (r.fmt.k - 1) + [float(r.variances[2])])
    return (1 - s[..., 1:, :]) / (1 - s[..., :-1, :]) * v[:, None]


def cap(s):
    """ln(1 + theta(s)) for theta(s) = 2 sum exp(-2 pi^2 k^2 s)."""
    e = np.exp(-2 * math.pi ** 2 * s)
    return np.log1p(2 * (e + e ** 4 + e ** 9 / (1 - e ** 7)))


def third(v, cells):
    return 2 * cap(v * (np.array(cells, float)[:, None] / (Q - 1)) ** 2).sum((-1, -2))


def values(z, r):
    (l, w1), (_, w2), (_, w0) = gamma_weights(r)
    e = (z * z).sum(-3, dtype=float) / 2
    return np.concatenate([w1 * e[:, :l].sum(1, keepdims=True), w2 * e[:, l:-1], w0 * e[:, -1:]], 1)


def plain(r, count, seed=1):
    rng = np.random.default_rng(seed)
    return leaves(spectra(values(rng.standard_normal((count, 2, r.fmt.l + r.fmt.k, 128), np.float32), r), r))


def tail(r, cells, level=CAP, count=1000, keep=0.2, steps=10, seed=1, least=1e-14):
    """The chance that one rest passes the level, by multilevel splitting with moves that keep the normal distribution."""
    rng, shape = np.random.default_rng(seed), (count, 2, r.fmt.l + r.fmt.k, 128)
    score = lambda z: third(leaves(spectra(values(z, r), r)), cells)
    z = rng.standard_normal(shape, np.float32)
    f, chance, beta, seen = score(z), 1.0, 0.35, []
    while chance > least:
        edge = np.quantile(f, 1 - keep)
        if edge >= level:
            return chance * float((f > level).mean()), seen
        chance *= keep
        seen.append((chance, float(edge)))
        pick = rng.choice(np.flatnonzero(f >= edge), count)
        z, f = z[pick], f[pick]
        for _ in range(steps):
            y = np.float32(sqrt(1 - beta * beta)) * z + np.float32(beta) * rng.standard_normal(shape, np.float32)
            g = score(y)
            ok = g >= edge
            z[ok], f[ok] = y[ok], g[ok]
            beta = min(0.6, beta * exp(0.8 * (ok.mean() - 0.35)))
    return chance, seen


row_bytes = lambda cells: sum(((n ** 256 - 1).bit_length() + 7) // 8 for n in cells)

# Joined row: B, m_1, slack in millions, D_0, level, chain, block size, and the counts N_j in the order of drawing, the centred row last.
FITTED = {
    201: (4615, 159, 907, 164, 1134, 9, 3, (682, 682, 682, 704, 768, 992, 1364, 496)),
    202: (6419, 158, 1156, 162, 2170, 12, 9, (992, 992, 992, 992, 1056, 1056, 1408, 682)),
    203: (7328, 155, 1289, 160, 2841, 14, 18, (992, 992, 1024, 1056, 1056, 1364, 1488, 528)),
    204: (3232, 66, 738, 0, 1327, 10, 4, (1056, 1056, 1364, 1364, 1364, 1408, 1536, 528)),
    205: (3571, 60, 776, 0, 1687, 11, 6, (1364, 1364, 1364, 1364, 1364, 1488, 1984, 682)),
    206: (4936, 104, 948, 161, 1916, 11, 7, (1024, 1024, 1056, 1056, 1056, 1364, 1488, 682)),
    207: (3133, 128, 729, 163, 645, 8, 2, (682, 682, 682, 682, 682, 768, 1056, 496)),
    211: (9200, 319, 1573, 163, 2256, 13, 10, (682, 682, 682, 744, 992, 372)),
    212: (12837, 319, 2137, 260, 4315, 18, 77, (768, 768, 992, 992, 1364, 496)),
    213: (14750, 313, 2437, 0, 5663, 22, 297, (768, 992, 992, 1056, 1364, 528)),
    214: (7259, 125, 1278, 0, 3404, 16, 31, (1056, 1056, 1364, 1364, 1364, 682)),
    221: (5394, 113, 1010, 161, 2095, 12, 9, (1024, 1024, 1056, 1056, 1364, 1364, 1536, 528)),
    222: (4687, 115, 915, 162, 1586, 10, 5, (992, 992, 992, 992, 1056, 1364, 1408, 528)),
    223: (3407, 117, 758, 163, 837, 8, 2, (704, 704, 744, 744, 768, 992, 1364, 496)),
    225: (2485, 43, 664, 0, 1179, 9, 3, (1364, 1364, 1364, 1364, 1364, 1488, 1984, 682)),
}
JOINED = {r.no: r for r in ROWS + NARROWER}
GRID = {n: Grid(*JOINED[n])._replace(b5=x[0], m1=x[1], slack=x[2] * 10 ** 6, d0=x[3], level=x[4], chain=x[5], k=x[6]) for n, x in FITTED.items()}
CELLS = {n: x[7] for n, x in FITTED.items()}
