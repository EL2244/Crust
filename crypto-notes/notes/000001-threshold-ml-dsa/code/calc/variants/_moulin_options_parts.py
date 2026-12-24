"""Fields, lists, the deal and the ideal rest of a batch for moulin_options_faults_inputs.py."""
import functools

from _inputs_kit import xor
from _two_nonces_parties import (CELL, DITHER, GS, KEY, SET, VAR, H, Net, Offsets, P, Party, Q, Refused, centre, controls, deal, flow, gauss, gen, lagrange, noise, np, pick, rd, rising,
                                 rotations, step, times)

ROOT, DEG = {P: 7, Q: 5}, {P: 8, Q: 16}
GAMMA = 25 * KEY.gamma % P
values = lambda x, shape, m: isinstance(x, np.ndarray) and x.shape == shape and x.dtype == np.int64 and (x.size == 0 or x.min() >= 0 and x.max() < m)


def mul(a, b, m):
    a, b = np.asarray(a, np.int64) % m, np.asarray(b, np.int64) % m
    if m == Q:
        return a * b % m
    out = a * (b >> 30) % m
    out = ((out << 15) + a * (b >> 15 & 32767)) % m
    return ((out << 15) + a * (b & 32767)) % m


def emul(a, b, m):
    n = a.shape[-1]
    return sum(mul(a[..., i:i + 1], np.concatenate([ROOT[m] * b[..., n - i:], b[..., :n - i]], -1), m) for i in range(n)) % m


@functools.lru_cache(64)
def powers(seed, n, m, base=False):
    """The powers 1 to n of the element of the field of the check that seed gives, or of its first coordinate alone."""
    out = gen("coin", seed, m).integers(0, m, (1, DEG[m])) * (np.arange(DEG[m]) < (1 if base else DEG[m]))
    while len(out) < n:
        out = np.concatenate([out, emul(out, out[-1:], m)])
    return out[:n]


def comb(x, seed, m, base=False): return mul(powers(seed, len(x), m, base), np.asarray(x)[:, None], m).sum(0) % m
def divide(x, c): return np.rint(np.linalg.solve(rotations(c), centre(x, Q).reshape(-1, 256).T)).astype(np.int64).T.ravel()
def at(pts, x, m): return sum(mul(v, lagrange(j, list(pts), m, x), m) for j, v in pts.items()) % m
def some(pts, d): return dict(list(pts.items())[:d + 1])
def fits(pts, d, m): return all(np.array_equal(at(some(pts, d), j, m), v) for j, v in list(pts.items())[d + 1:])
def groups(x, f): return np.concatenate([x, np.zeros(-len(x) % (f + 1), np.int64)]).reshape(-1, f + 1)
def symbols(x, j, f, m): return (groups(x, f) * j ** np.arange(f + 1)).sum(1) % m


def unknowns(rows, m):
    """A nonzero vector e with rows.T e = 0 modulo m, for more rows than columns."""
    a = [[int(v) for v in r] for r in np.asarray(rows).T]
    lead = []
    for c in range(len(a[0])):
        r = next((r for r in range(len(lead), len(a)) if a[r][c]), None)
        if r is None:
            e = [0] * len(a[0])
            e[c] = 1
            for k, p in enumerate(lead):
                e[p] = -a[k][c] % m
            return np.array(e, np.int64)
        k = len(lead)
        a[k], a[r] = a[r], a[k]
        a[k] = [v * pow(a[k][c], -1, m) % m for v in a[k]]
        a = [x if i == k else [(v - x[c] * w) % m for v, w in zip(x, a[k])] for i, x in enumerate(a)]
        lead.append(c)


def coefficients(pts, f, m, n):
    """The vector that the symbols of the first f + 1 parties give."""
    pts = some(pts, f)
    basis = {}
    for j in pts:
        poly = [1]
        for l in pts:
            if l != j:
                inv = pow(j - l, -1, m)
                poly = [(a - l * b) * inv % m for a, b in zip([0] + poly, poly + [0])]
        basis[j] = np.array(poly, np.int64)
    return (sum(mul(v[:, None], basis[j][None], m) for j, v in pts.items()) % m).ravel()[:n]


def admitted(v):
    lo = np.arange(120) * CELL
    up, dn = (v - lo) % P, (v - np.minimum(lo + CELL, P) + 1) % P
    return ((SET["window"][0] <= dn) & (dn <= up) & (up < SET["window"][1])).astype(np.int64)


def factors(c, auto, s):
    """The factors of v on u', x and Gamma."""
    return np.concatenate([-12 * c % P, mul(times(c, s), -12 * GS, P), -12 * auto[:1] % P, -24 * auto[1:] % P])


def seeded(i, S, f, d):
    D = S[:2 * f + 1]
    return [D[(D.index(i) + 1 + k) % len(D)] for k in range(d + 1)]


def dealing(i, S, f, d, m, count, name, key):
    """Steps 1 and 2 of the deal: the own point and the messages of dealer i."""
    n = -(-count // (f + 1))
    pts = {j: gen(key[j], "point", i, j, name, m).integers(0, m, 3000)[:n] for j in seeded(i, S, f, d)}
    return at(pts, i, m), {j: (at(pts, j, m) + gen(key[j], "deal", i, j, name, m).integers(0, m, 3000)[:n]) % m for j in S if j != i and j not in pts}


def received(j, S, f, d, m, count, name, key, own, got):
    """Step 3: the shares of receiver j."""
    n, pts = -(-count // (f + 1)), {}
    for i in S[:2 * f + 1]:
        label = "point" if j in seeded(i, S, f, d) else "deal"
        x = None if i == j else gen(key[i], label, i, j, name, m).integers(0, m, 3000)[:n]
        pts[i] = own if i == j else x if label == "point" else (got[i] - x) % m
    return np.stack([sum(mul(p, i**h, m) for i, p in pts.items()) % m for h in range(f + 1)], 1).ravel()[:count]


class Engine:
    """The ideal part of a batch: nonces, noise, masks and cells on true sharings, the products with the dealt mask of the key, and the coins of the check.
    Attempt 0 takes the dealt mask of the nonce."""

    def __init__(e, net, S, f, n):
        g = e.g = np.random.default_rng(net.rng.integers(2**62))
        word = lambda k: int(g.integers(2**k))
        e.x, E = gauss(g, VAR**0.5, (n, 2816)), [noise(word) for _ in range(n)]
        r = [next(r for r in iter(lambda: word(44), None) if r < P) for _ in range(n)]
        y = np.rint(e.x / (2 * GS) + g.normal(0, 1, (n, 2816)) * DITHER * ((2 * f + 1) / (f + 1)) ** 0.5).astype(np.int64)
        e.hat, e.er = g.integers(0, Q, (n, 2816)), (np.array(E) + r) % P
        e.pub, e.cells = (y - e.hat) % Q, np.array([np.arange(120) == z >> 37 for z in r], np.int64)
        e.wpub, e.coin, e.S, e.f, e.n, e.masks, e.part = KEY.image(e.pub), g.bytes(32), S, f, n, {}, None
        e.cover = g.integers(0, P, (n, 160, 8))

    def post(e, j, mask, pair): e.masks[j] = mask, pair

    def take(e, j):
        if e.part is None:
            hat, first = (at(some({i: x[k] for i, x in e.masks.items()}, e.f), 0, m) for k, m in enumerate((P, Q)))
            e.pub[0], e.hat[0] = (e.pub[0] + e.hat[0] - first) % Q, first
            e.wpub[0] = KEY.image(e.pub[0])
            half = lambda h: sum((GS * e.x).reshape(e.n, 11, 256)[:, k] @ rotations(p) for k, p in enumerate(h.reshape(11, 256))) % P
            u = (mul(half(hat >> 22), 2**22, P) + half(hat & 2**22 - 1)) % P
            true = dict(x=e.x % P, u=u, er=e.er, cells=e.cells, cover=e.cover)
            pts = {k: deal(e.g, v, e.f, e.S, P) for k, v in true.items()} | dict(hat=deal(e.g, e.hat, e.f, e.S, Q))
            for i in e.S:
                pts["hat"][i][0] = e.masks[i][1]
            e.part = {i: {k: v[i] for k, v in pts.items()} | dict(wpub=e.wpub) for i in e.S}
        return e.part[j]

    def true(e, a, m):
        """The pick, the bit and the scalar of attempt a on the true values."""
        c = pick(KEY.mu(m), rd((KEY.image(e.hat[a]) + e.wpub[a]) % Q), KEY.offsets)
        if not c:
            return None, None, None
        cs = times(c[3], KEY.s)
        v = (-12 * int((GS * e.x[a].astype(object) * cs).sum() + (GS * GS * cs * cs).sum()) + int(e.er[a])) % P
        return c, int(e.cells[a] @ admitted(v)), v

    def z(e, a, c): return (e.hat[a, :1280] + times(c, KEY.s[:1280])) % Q
