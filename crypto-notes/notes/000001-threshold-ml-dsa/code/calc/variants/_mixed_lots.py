"""Mixing matrices for packed Nilas on mixed lots: building, spectra, kernels and the counted budget."""
import numpy as np
from numba import njit


@njit(cache=True)
def _least(t, h):
    out, m = [], (1 << h) - 1
    while m < 1 << t:
        least = True
        for j in range(1, t):
            least = least and m <= ((m << j) | (m >> (t - j))) & ((1 << t) - 1)
        if least:
            out.append(m)
        low = m & -m
        m = (((m + low) ^ m) >> 2) // low | (m + low)
    return np.array(out)


def necklaces(t, h):
    """One set of h among t parties from each orbit of the cyclic shift."""
    return np.nonzero(_least(t, h)[:, None] >> np.arange(t) & 1)[1].reshape(-1, h)


def build(g, e, r):
    """Row (o, y) takes lot g[o][y - a] of dealer a with sign e[o][y - a]. The result has shape (dealer, row, lot)."""
    g, e = np.array(g), np.array(e)
    o, t = g.shape
    m, y = np.zeros((t, o * t, r), np.int64), np.arange(t)
    for a in range(t):
        for x in range(o):
            m[a, x * t + y, g[x, (y - a) % t]] = e[x, (y - a) % t]
    return m


def spectra(m, sets):
    """Eigenvalues of M_H M_H^T for each set H, rising."""
    g = np.einsum("akr,alr->akl", m, m).astype(float)
    return np.concatenate([np.linalg.eigvalsh(sum(g[s[:, c]] for c in range(s.shape[1]))) for s in np.array_split(sets, -(-len(sets) // 500))])


def counted(eig, batches, ln=166.0):
    """Chernoff bound, in units of tau, on the sum over the batches of c^* Q c, at the worst set. eig holds the eigenvalues of 1/Q."""
    worst = 0.0
    for e in np.array_split(eig, -(-len(eig) // 2000)):
        th = np.linspace(0.3, 0.98, 24)[None] * e[:, :1]
        worst = max(worst, ((ln - batches * np.log1p(-th[:, :, None] / e[:, None, :]).sum(2)) / th).min(1).max())
    return float(worst)


@njit(cache=True)
def _lll(b, n, delta):
    mu, star, norm, k = np.zeros((n, n)), np.zeros((n, b.shape[1])), np.zeros(n), 1
    star[0] = b[0]
    norm[0] = star[0] @ star[0]
    while k < n:
        for _ in range(2):
            for j in range(k):
                mu[k, j] = (b[k] @ star[j]) / norm[j]
            for j in range(k - 1, -1, -1):
                q = np.rint(mu[k, j])
                if q != 0:
                    b[k] -= q * b[j]
                    mu[k, :j] -= q * mu[j, :j]
                    mu[k, j] -= q
        star[k] = b[k]
        for j in range(k):
            star[k] -= mu[k, j] * star[j]
        norm[k] = star[k] @ star[k]
        if norm[k] < (delta - mu[k, k - 1] ** 2) * norm[k - 1]:
            b[k], b[k - 1] = b[k - 1].copy(), b[k].copy()
            k = max(k - 1, 1)
            if k == 1:
                star[0] = b[0]
                norm[0] = star[0] @ star[0]
        else:
            k += 1


@njit(cache=True)
def kernel(m):
    """The index of M Z^n in Z^k (0 if the rank is short) and a short basis of the integer kernel, as rows."""
    k, n = m.shape
    b, left, index = np.eye(n), n, 1.0
    for i in range(k):
        v = b[:left] @ m[i]
        while True:
            p = -1
            for j in range(left):
                if v[j] != 0 and (p < 0 or abs(v[j]) < abs(v[p])):
                    p = j
            if p < 0:
                return 0.0, b[:left]
            more = False
            for j in range(left):
                if j != p and v[j] != 0:
                    q = np.rint(v[j] / v[p])
                    b[j] -= q * b[p]
                    v[j] -= q * v[p]
                    more = more or v[j] != 0
            if not more:
                break
        index *= abs(v[p])
        left -= 1
        b[p:left] = b[p + 1 : left + 1].copy()
        if left > 1 and (i % 8 == 7 or i >= k - 1 or np.abs(b[:left]).max() > 2000):
            _lll(b, left, 0.9 if i == k - 1 else 0.5)
    return index, b[:left]


def check(m, sets):
    """The largest index over the sets, and the largest singular value of a kernel basis."""
    worst, top = 1.0, 0.0
    for s in sets:
        mh = np.ascontiguousarray(np.concatenate([m[a] for a in s], axis=1).astype(float))
        index, b = kernel(mh)
        if index == 0:
            return float("inf"), float("inf")
        assert np.abs(b).max() < 2**40 and not (b @ mh.T).any()
        worst, top = max(worst, index), max(top, np.linalg.norm(b, 2))
    return worst, top


def _row(n, t, f, text, r, batches, bw, p, us, uy):
    """A letter names a lot, upper case is the sign -1, and 0 is no lot. Widths are 12.8 |u| as in Nilas's sampler."""
    g = np.array([max(0, ord(x.lower()) - 97) for x in text]).reshape(-1, n)
    e = np.array([0 if x == "0" else 1 - 2 * x.isupper() for x in text]).reshape(-1, n)
    s, y, nu = 12.8 * np.hypot(1, us), 12.8 * (2451 + uy * uy) ** 0.5, int((e != 0).sum(1).max())
    z = (nu * y * y + 49 * (f + 1) * s * s) ** 0.5
    gap = (z * z + nu / 12 * (8380417 / 2**bw) ** 2) ** 0.5
    return dict(g=g, e=e, r=r, batches=batches, bw=bw, p=p, us=us, uy=uy, s=s, y=y, nu=nu, z=z, gap=gap, radius=round(2.4 * (gap**2 + 49 * 2**26 / 12) ** 0.5))


_M25 = "D0BDDdcaDaCbcCaCabbcdcBaDaaBBaCdDAAaDdDABcbcbBC0BA"
ROWS = {k[:3]: _row(*k) for k in (
    (5, 5, 2, "EbcfBgdcFGdhdHAaaBeC", 8, 75, 9, 65521, 4, 211),
    (7, 7, 3, "GEfEggBcdaAABcEdcFDbF", 7, 70, 9, 65521, 3, 156),
    (9, 9, 4, "jefiFABAgbGHhgJDiACEDddfBfJEHcceacbi", 10, 45, 10, 65521, 4, 175),
    (10, 7, 3, "bBeaFAEaccdDfcDAfcFBEAefBdEcbd", 6, 50, 10, 65521, 3, 126),
    (17, 17, 8, "AbfAGcEAhCDCdggFBEedhhcEaahfcCbADhBheDfgDbfbGgaBeFC", 8, 29, 10, 131071, 4, 147),
    (25, 17, 8, _M25, 4, 30, 11, 131071, 4, 129),
    (25, 25, 8, _M25, 4, 30, 11, 131071, 3, 130),
    (25, 25, 12, "d0cEfcfbEFdeBaABCFaFCeDaaBCDeBCbFeDbAFD0ECBFAedDCb", 6, 30, 11, 131071, 3, 134),
)}
