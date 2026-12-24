"""Section 8 of specs/pingo.md (the relation and its folding), with the word chi and the value one that section 6 of
specs/glaze-helped-ahead.md adds."""
from math import isqrt

import numpy as np
from base import H, le
from attempt import TAIL, whole
from names import signed
from values import P, fe

M = 2**32
obj = lambda *parts: np.array([int(v) for p in parts for v in p], object)
TAIL = obj(TAIL[:16])
HIGH = obj([63636, 65579, 66504, 67542, 68525, 69432, 70491, 71416, 72454, 73427, 74743, 76474, 78477, 81068, 84377, 98377])
times = lambda v, c: sum(int(c[t]) * np.concatenate([-v[256 - t:], v[:256 - t]]) for t in range(256) if c[t])


class Statement:
    """The public values that a proof reads on the row r."""

    def __init__(s, r, c, sigma, Ot, o, chi=0):
        s.Bt, s.half, s.Theta = r.Bt, r.half, r.Theta
        s.c, s.sigma, s.Ot, s.o, s.chi = obj(c), sigma, np.asarray(Ot).reshape(257, 257).astype(object), int(o), chi

    def n(s, beta, carry): return s.o + sum((b + (s.chi >> l & 1) * (1 - 2 * b)) * 2**l for l, b in enumerate(beta)) - 2**13 * carry


def Scan(n, b, J):
    s = isqrt(n)
    for j in range(J):
        y = max(s - j, 0)
        m = n - y * y
        u, v = 0, isqrt(m)
        for _ in range(isqrt(2 * (j + 1) << b // 2) + 1):
            e = u * u + v * v - m
            if e == 0:
                break
            u, v = u + (e < 0), v - (e > 0)
        if u * u + v * v == m:
            return y, u, v
    raise AssertionError("(E): no three squares")


def Four(n):
    y = isqrt(n) & ~1
    return y, *Scan(n - y * y, 34, 98)


def Rest(x):
    y = isqrt(x)
    return y, isqrt(x - y * y), x - y * y - isqrt(x - y * y) ** 2


def Entries(st, a, u, l, rad, kappa, n, rho, sums):
    """The 311 entries for the shell l, the score n with its mask rho, and the 13 sums."""
    a, sums, kc = obj(a), obj(sums), times(whole(kappa), st.c)
    w, r, radius, room = u + st.sigma >> 32, (u + st.sigma) % M, rad + 2**99 >> 100, st.Bt**2 - kc @ kc
    pad = isqrt(room)
    psi = obj(kc, [pad]) @ st.Ot @ a
    eta, carry, x1 = 2**63 * n + st.half + radius * psi, st.o + rho - n >> 13, 8200**2 - a @ a
    assert 0 <= x1 < 2**18 and abs(eta) <= st.Theta and n == st.n(sums % 2, carry), "(E)"
    roots = (Scan(4 * x1 + 1, 20, 32), Four(4 * r * (TAIL[l] - 1 - r) + 1), Scan(4 * radius * (HIGH[l] - radius) + 1, 34, 34),
             Scan(4 * (room - pad**2) + 1, 24, 43), Scan(4 * (2 * pad - room + pad**2) + 1, 24, 43), Rest(st.Theta**2 - eta**2))
    return obj(a, [u, w], [t == l for t in range(1, 16)], [radius, pad, psi, eta], sums >> 1, [carry], *roots)


def weights(name, o, masked):
    """h_0 and the 37 weights."""
    s = H("fold", b"\0", name, le(o, 2), signed(masked))
    return s.read(64), obj([fe(s) for _ in range(37)])


def Claim(st, g, x, kappa, sums, star):
    """X and Y on 437 positions, and Z, modulo P. The inputs are values or points, and star is the last field mask."""
    x, kappa, (g1, g3, g4, g5, g6, g7, g8, g9) = obj(x), obj(kappa[:128]), g[:8]
    a, (radius, pad, psi, eta), kc = x[:257], x[274:278], times(whole(kappa), st.c)
    f = times(kc, obj(st.c[:1], -st.c[:0:-1]))[:128] * obj([1], [2] * 127)
    e, beta, r = obj([1 - sum(x[259:274])], x[259:274]), obj(sums) - 2 * x[278:291], x[257] + st.sigma - M * x[258]
    roots, by = obj(x[292:308], [eta], x[308:310]), np.repeat(obj([g1, -g3, -g4, g5, -g6, g9]), [3, 4, 3, 3, 3, 3])
    X = obj(a, kappa, [pad], roots, e, beta, [r, radius, star])
    Y = obj(4 * g1 * a + g7 * (obj(kc, [pad]) @ st.Ot), 4 * (g5 + g6) * obj(f, [pad]), by * roots, g[8:24] * e, g[24:] * beta,
            [4 * g3 * (e @ (TAIL - 1) - r), 4 * g4 * (e @ HIGH - radius) + g8 * psi, 0])
    Z = (g1 * (4 * 8200**2 + 1) - g3 - g4 + g5 * (4 * st.Bt**2 + 1) + g6 * (4 * st.Bt**2 - 8 * pad - 1) + g7 * psi
         + g8 * (eta - 2**63 * st.n(beta, x[291]) - st.half) + g9 * (st.Theta**2 - x[310]) + g[8:24] @ e + g[24:] @ beta)
    return X % P, Y % P, Z % P


def coin(l, h, F0, F1):
    s = H("fold", bytes([l + 1]), h, le(F0, 32), le(F1, 32))
    return s.read(64), fe(s)


halves = lambda V: (V[:len(V) // 2], V[len(V) // 2:])
filled = lambda V: obj(V, [0] * ((1 << (len(V) - 1).bit_length()) - len(V)))


def Fold(X, Y, h, mu):
    """The values F, on X and Y filled with zeros up to a power of two."""
    X, Y, F = filled(X), filled(Y), []
    for l in range(len(X).bit_length() - 1):
        (X0, X1), (Y0, Y1) = halves(X), halves(Y)
        F += [(X0 @ Y0 - mu[2 * l]) % P, ((2 * X1 - X0) @ (2 * Y1 - Y0) - mu[2 * l + 1]) % P]
        h, s = coin(l, h, *F[-2:])
        X, Y = (X0 + s * (X1 - X0)) % P, (Y0 + s * (Y1 - Y0)) % P
    return F + [X[0]]


def Point(X, Y, Z, h, F, mu, one=1):
    """Point of the base at one = 1, and Check of the ahead file otherwise."""
    X, Y = filled(X), filled(Y)
    for l in range(len(F) // 2):
        h, s = coin(l, h, F[2 * l], F[2 * l + 1])
        G0, G2 = one * F[2 * l] + mu[2 * l], one * F[2 * l + 1] + mu[2 * l + 1]
        Z = (((s - 1) * (s - 2) * G0 + s * (s - 1) * G2) * (P + 1 >> 1) - s * (s - 2) * (Z - G0)) % P
        X, Y = ((V0 + s * (V1 - V0)) % P for V0, V1 in map(halves, (X, Y)))
    gamma = fe(H("fold", b"\x0a", h, le(F[-1], 32)))
    return (gamma * (X[0] - one * F[-1]) + F[-1] * Y[0] - Z) % P
