"""Mixing matrices with test lines (section 1 of proofs/robust-lots.md). A letter names a lot, upper case is the sign -1, and 0 is no lot."""
import numpy as np
from _mixed_lots import build, check, necklaces


def matrix(n, r, d, text):
    """Shape (dealer, row, lot): the k lines for nonces, then r test lines. Test line y takes lot y - a of dealer a, modulo d, in blocks of d lots."""
    g = np.array([max(0, ord(x.lower()) - 97) for x in text]).reshape(-1, n)
    e = np.array([0 if x == "0" else 1 - 2 * x.isupper() for x in text]).reshape(-1, n)
    t = np.zeros((n, r, r), np.int64)
    for a in range(n):
        for y in range(r):
            t[a, y, y // d * d + (y - a) % d] = 1
    return np.concatenate([build(g, e, r), t], axis=1)


def leaks(m, sets, k):
    """For each set H the eigenvalues of the block for nonces of (M_H M_H^T)^-1, and the largest entry on a diagonal."""
    g, out, top = np.einsum("akr,alr->akl", m, m).astype(float), [], 0.0
    for s in np.array_split(sets, -(-len(sets) // 400)):
        q = np.linalg.inv(sum(g[s[:, c]] for c in range(s.shape[1])))[:, :k, :k]
        out.append(np.linalg.eigvalsh(q))
        top = max(top, np.einsum("sii->si", q).max())
    return np.concatenate(out), top


def count(mu, batches, bits=168):
    """Second condition of section 1: the least over theta of (175 ln 2 - batches min_H sum_i ln(1 - 49 theta mu_i(H))) / theta, divided by 49, with one line of mu for each set H. The condition holds if this is at most (1/hat sigma_p^2 - 1/sigma_s,p^2)/49."""
    th = np.linspace(0.2, 0.98, 40) / mu.max()
    worst = np.max([(-np.log1p(-th[:, None, None] * x[None])).sum(2).max(1) for x in np.array_split(mu, -(-len(mu) // 2000))], axis=0)
    return float(((np.log(128) + bits * np.log(2) + batches * worst) / th).min())


# (dealers, f): lots per dealer, period d of the test lines, pattern, most batches
ROWS = {
    (7, 3): (7, 7, "DCgBA0FDBCEa0g", 40),
    (9, 3): (9, 9, "aeFCbiD0g0CFHiEdbGBiAdc0HF0", 27),
    (10, 3): (5, 5, "aDecaE0bBd0ceDBAacbd", 50),
    (17, 8): (17, 17, "laoHi0KjnDFMB0ECQ0jhK0qPDeiGNFLcbOAKbfjhIQgNO0dcLMpLOdjMF0nCbQa0GhKPdKhAeFpQbCJiloMn0", 8),
    (25, 8): (5, 5, "AbdEeBce0CeCBdbeAaCDacaDbdEbA0cecdCEBaEBC0cbBdDaaa", 20),
    (25, 12): (10, 5, "BaEJ0DCa0FHDCDgBHeBJceGiijcBdhAE0GiCAagi0ebhfddcFJ0AiDBJdgBEIFACjecehCBhdFa", 13),
}
# N: slots, widths of a lot, kept and spare lots of a dealer, bits of a body, rows in order of choice
SETS = {
    10: (3, 7400, 1720, 250, 48, 13, [(10, 3), (9, 3), (7, 3)]),
    25: (5, 5800, 1480, 102, 20, 13, [(25, 8), (17, 8)]),
    37: (5, 5800, 1480, 90, 18, 13, [(25, 12)]),
}
