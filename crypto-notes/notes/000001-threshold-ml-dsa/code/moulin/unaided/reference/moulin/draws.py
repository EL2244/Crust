"""Table 3 of moulin-unaided-engine.md: a party's draws, the distributions Small, Chain and interval masks,
and the streams G(draw, dk, name, number)."""
import functools
import numpy as np
import mpmath
from . import ring as r
from .encoding import G


@functools.lru_cache(maxsize=4)
def table(width, top):
    """tail_k = M_k + ... + M_top for k = 1 .. top, with M_k = floor(2^128 rho_k / (1 + 2 sum rho_j))."""
    mpmath.mp.dps = 160
    s2 = mpmath.mpf(width[0]) ** 2 / width[1] ** 2          # width as an exact fraction
    rho = [mpmath.exp(-mpmath.mpf(k * k) / (2 * s2)) for k in range(1, top + 1)]
    z = 1 + 2 * mpmath.fsum(rho)
    M = [int(mpmath.floor(2**128 * x / z)) for x in rho]
    return [sum(M[k:]) for k in range(top)]


WIDE = (66, 5)          # 13.2 = 66/5
SMALL = (21, 5)         # 4.2 = 21/5


def gauss(data, tab):
    """Gauss on each 16 bytes: count the k with tail_k > floor(x/2), negated if x is odd. Not constant time."""
    x = np.frombuffer(data, dtype="<u8").reshape(-1, 2)
    hi = x[:, 1] >> np.uint64(1)
    th = np.array([t >> 64 for t in tab][::-1], dtype=np.uint64)
    at = np.searchsorted(th, hi, side="right")
    n = len(tab) - at
    for i in np.flatnonzero((at > 0) & (th[at - 1] == hi)):
        v = int.from_bytes(data[16 * i:16 * i + 16], "little") // 2
        n[i] = sum(1 for t in tab if t > v)
    return np.where(x[:, 0] & np.uint64(1), -n, n)


def weights(m, a=None):
    w = [1, 6]
    while len(w) < m:
        w.append(7 * w[-1] - w[-2])
    return w[:m] + ([a] if a is not None else [])


def a_(i):
    return weights(i)[i - 1]


def gauss_vector(dk, name, number, n, ws, tab):
    """Coefficient i reads stream 4 number + (i mod 4), with one call of Gauss for each weight in order."""
    wide = sum(ws) * len(tab) >= 2**62
    limbs = [[(w >> (42 * k)) & (2**42 - 1) for w in ws] for k in range(-(-max(ws).bit_length() // 42))] if wide else [ws]
    out = np.zeros(n, dtype=object if wide else np.int64)
    for s in range(4):
        cnt = len(range(s, n, 4))
        g = gauss(G("draw", dk, name, 4 * number + s).read(16 * cnt * len(ws)), tab).reshape(cnt, len(ws))
        parts = [g @ np.array(l, dtype=np.int64) for l in limbs]
        out[s::4] = sum(p.astype(object) * 2**(42 * k) for k, p in enumerate(parts)) if wide else parts[0]
    return out


def small(dk, name, number, n):
    return gauss_vector(dk, name, number, n, [1], small_table())


def small_table():
    return table(SMALL, 48)


def wide_table():
    return table(WIDE, 155)


def chain(dk, name, number, n, m, a=None):
    return gauss_vector(dk, name, number, n, weights(m, a), wide_table())


def uniform(dk, name, number, n, m):
    return G("draw", dk, name, 4 * number).uniform(n, m)


def uniform_rns(dk, name, number, n, iota):
    """Uniform modulo Q_iota: stream 4 number by rejection, prime after prime."""
    s = G("draw", dk, name, 4 * number)
    return r.R(iota, np.stack([s.uniform(n, r.PRIMES[k]).astype(np.uint64) for k in r.MODULI[iota]]))


def interval(dk, name, number, n, h):
    """Uniform modulo 2h, less h, by rejection on stream 4 number."""
    s = G("draw", dk, name, 4 * number)
    if 2 * h < 2**62:
        return s.uniform(n, 2 * h) - h
    return np.array(uniform_big(s, n, 2 * h), dtype=object) - h


def uniform_big(s, n, m):
    w = (m - 1).bit_length()
    size, out = (w + 7) // 8, []
    while len(out) < n:
        v = int.from_bytes(s.read(size), "little") & ((1 << w) - 1)
        if v < m:
            out.append(v)
    return out
