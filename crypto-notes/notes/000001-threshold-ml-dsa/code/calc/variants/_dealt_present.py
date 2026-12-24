"""The dealt check of proofs/pingo-wider-check.md on the base's integer programs: constants, Entries, rows, the relation, and the counts of a proof."""
from math import ceil, comb, isqrt, log2

import numpy as np
from numba import njit

import _shared_fixed as F
from _dealt_proof import P, ext, fill, lift, rows_term, three_squares
from _shared_fixed import HIGH, LAM, TAILS, UNIT, down, mpf, near, obj, real

LIMB, ROT, CUT, LOW, GAP, ROWS, TESTS, MOST = 2**17, 22, 36, 19, 25, 96, 160, 0.056
B0, BK = 2**24, 1100000  # the bounds of rows on the entries of a call and on kappa
FIRST = [int(LIMB * t) for t in TAILS[:13]] + [2, 2, 2]  # the limits of the two limbs in each shell
SECOND = [LIMB] * 13 + [2**16, 2**10, 2]
TRIES = dict(norm=(20, 32), limb=(34, 51), radius=(34, 34), pad=(24, 43), gap=(30, 71))  # dealt_programs_bounds.py and shared_fixed_squares.py prove these counts
PLACE, at = {}, 0
for name, n in dict(direction=257, rank=2, radius=1, pad=1, product=1, high=1, low=1, squares=27, wrap=2, shell=15, carry=1, rows=ROWS).items():
    PLACE[name], at = slice(at, at + n), at + n
ENTRIES, SHORT, EARLY, PLACES = at, 291, 259, 437
CENTRE = np.zeros(SHORT, dtype=object)
CENTRE[PLACE["rank"]], CENTRE[PLACE["radius"]], CENTRE[PLACE["high"]], CENTRE[PLACE["low"]] = 2**16, 2**16, 2**16, 2**18
tolerance = lambda b: LAM + 232 * b / 10**4 + mpf(12) / 10**6
margin = lambda b: float(LAM) + 0.0247 * b + 2.1e-5


def row(b):
    """The integers that a row fixes from its B, a fraction: the bound on the scale of kappa, the constant of the gap and Theta."""
    bi = down(real(b) * UNIT)
    return bi, near(bi * bi * LAM / 16), down(2**GAP * tolerance(bi / UNIT) / LAM)


shell = lambda r: sum(r[0] < a and r[1] < b for a, b in zip(FIRST[1:], SECOND[1:]))


@njit
def root(n):
    s = int(n**0.5)
    while s * s > n:
        s -= 1
    while (s + 1) * (s + 1) <= n:
        s += 1
    return s


@njit
def scan(n, b, J):
    """Scan of proofs/pingo-fixed.md, line by line."""
    s, found, out = root(n), False, (0, 0, 0)
    for j in range(J):
        y = max(s - j, 0)
        m = n - y * y
        u, v = 0, root(m)
        for _ in range(root(2 * (j + 1) << b // 2) + 1):
            e = u * u + v * v - m
            if e == 0 and not found:
                out, found = (y, u, v), True
            if e <= 0:
                u += 1
            else:
                v -= 1
    return out


three = lambda n, kind: list(map(int, scan(int(n), *TRIES[kind])))


def matrix(rot, bits=ROT):
    """Glaze's second program, rounded to 22 bits. Words of 64 bits hold all values once an inner product is cut in two."""
    cols = np.zeros((257, 257), dtype=np.int64)
    cols[range(257), range(257)] = [-s << 40 for s in rot[1]]
    for t in range(256, -1, -1):
        w = (rot[0][t] + 4 >> 3).astype(np.int64)
        ww = int(obj(w) @ obj(w))
        a = np.array([F.quot((int(x) << 20) + int(y) << 21, ww) for x, y in zip(w @ (cols[t:, t:] >> 20), w @ (cols[t:, t:] & 2**20 - 1))], dtype=np.int64)
        cols[t:, t:] -= np.outer(w, a) + 2**19 >> 20
    return (cols + 2**(39 - bits) >> 40 - bits).astype(object)


def entries(a, u, rho, n, kc, O, shift, carry, consts, lie={}):
    """The entries after the leaf, without row masks, or None if the test of line 4 fails. lie names values that a cheater sets, and a false range gets zeros."""
    (bi, half, theta), r, get = consts, (u + shift) % LIMB, lie.get
    l, rad, room, x1 = get("shell", shell(r)), get("radius", rho + 2**99 >> 100), bi * bi - kc @ kc, 8200**2 - a @ a
    e = obj(get("flags", [int(j == l) for j in range(1, 16)]))
    first, second, end = (np.append(1 - e.sum(), e) @ obj(x) for x in (FIRST, SECOND, HIGH))
    pad = get("sign", 1) * isqrt(room) + get("longer", 0)
    inner = np.append(kc, pad) @ (O @ a) + 2**(CUT - 1)
    psi = (inner >> CUT) + get("product", 0)
    rest = inner - (psi << CUT)
    high, low = (rest >> LOW, rest % 2**LOW) if "split" not in lie else lie["split"](rest)
    gap = 2**GAP * n + half + rad * psi
    if not lie and not (0 <= x1 < 2**18 and abs(gap) <= theta):
        return None
    ranges = [(x1, "norm"), (r[0] * (first - 1 - r[0]), "limb"), (r[1] * (second - 1 - r[1]), "limb"), (rad * (end - rad), "radius"), (room - pad * pad, "pad"),
              (2 * pad - room + pad * pad, "pad"), (high * (LIMB - 1 - high), "limb"), (theta - gap, "gap"), (theta + gap, "gap")]
    roots = [y for k, (x, kind) in enumerate(ranges) for y in get("roots", lambda k, x: None)(k, x) or ([0, 0, 0] if x < 0 else three_squares(int(4 * x + 1), np.random.default_rng(k)) if lie else three(4 * x + 1, kind))]
    return [rad, pad, psi, high, low] + roots + list(get("wrap", (u + shift) >> 17)) + list(e) + [carry]


NAMES = "norm first second radius pad1 pad2 split high up down".split()
star = lambda c: np.concatenate([c[:1], -c[:0:-1]])


def times(full, c):
    """The product of an element with 256 coefficients and a sparse public one."""
    return sum(int(c[e]) * np.concatenate([-full[256 - e:], full[:256 - e]]) for e in np.flatnonzero(c))


def claim(x, kappa, twin, x0, pub, h, R, z, drop=()):
    """All 125 equations as one claim <X, Y> = Z in 437 places. It is affine in x, kappa, the twins and x0, values or points alike."""
    g, w = (lambda name: x[PLACE[name]]), ext(("weights", h), 29 + len(z))
    b = {name: w[:, n:n + 1] * (name not in drop) for n, name in enumerate(NAMES)}
    bits = w[:, 10:29] * obj([int("shell" not in drop)] * 16 + [int("wrap" not in drop)] * 2 + [int("carry" not in drop)])
    a, (rad,), (pad,), (psi,), (high,), (low,) = map(g, ("direction", "radius", "pad", "product", "high", "low"))
    kc = times(F.whole(kappa), pub["c"])
    f = times(kc, star(pub["c"]))[:128] * obj([1] + [2] * 127) % P
    e = np.concatenate([[1 - g("shell").sum()], g("shell")])
    r, flags = g("rank") + pub["shift"] - LIMB * g("wrap"), np.concatenate([e, g("wrap"), g("carry")])
    n = pub["o"] + sum(m + d - 2 * d * m << l for l, (m, d) in enumerate(zip(twin, pub["chi"]))) - 2**13 * g("carry")[0] - 2**12
    order = [k for k in NAMES if k != "split"]
    sign = np.concatenate([np.repeat(b[k] * (1 if k in ("norm", "pad1") else -1), 3, axis=1) for k in order], axis=1)
    X = lift(np.concatenate([a, kappa, [pad], g("squares"), flags, r, [rad, high]]) % P)
    Y = np.concatenate([4 * b["norm"] * a + b["split"] * (np.append(kc, pad) @ pub["O"] % P), 4 * (b["pad1"] + b["pad2"]) * np.append(f, pad), sign * g("squares"), bits * flags,
                        4 * b["first"] * (e @ obj(FIRST) - 1 - r[0]), 4 * b["second"] * (e @ obj(SECOND) - 1 - r[1]), 4 * b["radius"] * (e @ obj(HIGH) - rad) + 4 * (b["down"] - b["up"]) * psi,
                        4 * b["high"] * (LIMB - 1 - high)], axis=1) % P
    assert X.shape[1] + 1 == PLACES
    (bi, half, theta) = pub["consts"]
    known = 2**GAP * n + half
    Z = (b["norm"] * (4 * 8200**2 + 1) - b["first"] - b["second"] - b["radius"] - b["high"] + b["pad1"] * (4 * bi * bi + 1) + b["pad2"] * (4 * bi * bi - 8 * pad - 1)
         + b["split"] * ((psi << CUT) + (high << LOW) + low - 2**(CUT - 1)) + b["up"] * (4 * known - 4 * theta - 1) - b["down"] * (4 * known + 4 * theta + 1) + (bits * flags).sum(axis=1, keepdims=True))
    if "rows" not in drop:
        Z = Z - rows_term(w[:, 29:], R, x[:SHORT] - CENTRE, g("rows")[:len(z)], z)
    return *fill(X, Y, x0), Z % P
