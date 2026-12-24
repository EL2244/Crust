"""Section 7 of specs/glaze-helped-dealt.md from Table 3 on: Entries, Rows, the claim, Fold, Point and the body of a proof.
Shared values are arrays with one row for each value and one column for each point. The prover has one column."""
from math import isqrt

import numpy as np

from attempt import LIMITS, cyclic
from base import H, bits, le, pack, unpack
from prime import K, array, dec, enc, p, times
from relation import HIGH, Scan

M = array(LIMITS).T
CENTRES = [0] * 257 + [2**16] * 3 + [0, 0, 2**16, 2**18] + [0] * 27
SCANS = [(20, 32), (34, 51), (34, 51), (34, 34), (24, 43), (24, 43), (34, 51), (30, 71), (30, 71)]
B0, E, BODY = 2**24, 30, 4980
WHOLE = np.array([[(i == t) - (i == 256 - t) for t in range(128)] for i in range(256)])  # from 128 coefficients of kappa to 256


def Entries(row, a, u, sigma, l, rad, kappa, c, Ot, o, n, rho, chi, twins):
    """The first 309 entries of Table 3. u and sigma are pairs, kappa has 128 coefficients, and twins are 13 bits."""
    Bt, half, Theta = row.Bt, row.half, row.Theta
    a, kc = array([int(v) for v in a]), array((cyclic(c) @ WHOLE @ np.array(kappa, np.int64)).tolist())
    w, r = [x + s >> 17 for x, s in zip(u, sigma)], [(x + s) % 2**17 for x, s in zip(u, sigma)]
    radius, room = rad + 2**99 >> 100, Bt**2 - kc @ kc
    pad = isqrt(room)
    y = np.append(kc, pad) @ (array(np.asarray(Ot).tolist()) @ a) + 2**35
    psi, psi1, psi2, carry = y >> 36, (y >> 19) % 2**17, y % 2**19, o + rho - n - 2**12 >> 13
    eta = 2**25 * n + half + radius * psi
    ranges = [8200**2 - a @ a, *(r[t] * (M[t][l] - 1 - r[t]) for t in (0, 1)), radius * (HIGH[l] - radius),
              room - pad**2, 2 * pad - room + pad**2, psi1 * (2**17 - 1 - psi1), Theta - eta, Theta + eta]
    assert min(ranges) >= 0 and ranges[0] < 2**18 and chi == rho ^ sum(b << i for i, b in enumerate(twins)), "(E)"
    assert carry in (0, 1) and n == o + rho - 2**13 * carry - 2**12, "(E)"
    roots = [v for x, scan in zip(ranges, SCANS) for v in Scan(4 * x + 1, *scan)]
    return [*a, *u, radius, pad, psi, psi1, psi2, *roots, *w, *(int(i == l) for i in range(1, 16)), carry]


def matrix(label, parts, masked, width):
    """Line 2 of Rows: h_0 and R."""
    s, b = H(label, *parts, masked), np.empty(0, np.uint8)
    h = s.read(64)
    while len(b) < 96 * width:
        more = np.frombuffer(s.read(96 * width - len(b)), np.uint8)
        b = np.append(b, more[more < 255])
    return h, b.reshape(96, width).astype(np.int64) % 5 - 2


def Rows(label, parts, x, b0, e, masks, draws):
    """The row masks y, h_0, R and the sums z."""
    for _ in range(2**13):
        y = []
        while len(y) < 96:
            if (v := bits(draws, e)) <= 48 * b0:
                y.append(v - 24 * b0)
        h, R = matrix(label, parts, enc(array(y) - masks), len(x))
        z = np.array(y) + R @ np.array(x, np.int64)
        if np.abs(z).max() <= 23 * b0:
            return y, h, R, z.tolist()
    raise AssertionError("(D3)")


def pack_sums(z, b0, e): return pack([v + 23 * b0 for v in z], e)


def unpack_sums(data, b0, e):
    z = [v - 23 * b0 for v in unpack(data, e, 96)]
    assert max(z) <= 23 * b0
    return z


def rows_term(g, y, R, x, z):
    """The weighted y_t + <R_t, x> - z_t."""
    return (g[:, None] * (y + times(R, x) - array(z)[:, None])).sum()


def fill(X, levels): return K.join([X, array([[0] * len(X[0])] * (2**levels - len(X)))])
def halves(X): return X[:len(X) // 2], X[len(X) // 2:]


def Fold(label, h, X, Y, mu):
    """The values F. X and Y have 2^n positions, and mu has the 2n masks."""
    F = []
    while len(X) > 1:
        (X0, X1), (Y0, Y1) = halves(X), halves(Y)
        F += [(X0 * Y0).sum() - mu[len(F)], ((2 * X1 - X0) * (2 * Y1 - Y0)).sum() - mu[len(F) + 1]]
        t = H(label, bytes([len(F) // 2]), h, bytes(F[-2]), bytes(F[-1]))
        h, s = t.read(64), K.read(t)
        X, Y = X0 + s * (X1 - X0), Y0 + s * (Y1 - Y0)
    return K.join(F + [X[0]])


def Point(label, h, X, Y, Z, mu, F):
    """The check value of a proof at each point."""
    l, half = 0, pow(2, -1, p)
    while len(X) > 1:
        (X0, X1), (Y0, Y1) = halves(X), halves(Y)
        t = H(label, bytes([l + 1]), h, bytes(F[2 * l]), bytes(F[2 * l + 1]))
        h, s = t.read(64), K.read(t)
        G0, G2 = F[2 * l] + mu[2 * l], F[2 * l + 1] + mu[2 * l + 1]
        Z = (s - 1) * (s - 2) * half * G0 - s * (s - 2) * (Z - G0) + s * (s - 1) * half * G2
        X, Y, l = X0 + s * (X1 - X0), Y0 + s * (Y1 - Y0), l + 1
    gamma = K.read(H(label, bytes([l + 1]), h, bytes(F[2 * l])))
    return gamma * (X[0] - F[2 * l]) + F[2 * l] * Y[0] - Z


def claim(row, h0, R, z, x, last, kappa, twins, c, sigma, Ot, o, chi):
    """h'_0, X, Y and Z, from the 405 entries x, the element x_*, kappa and the twins of the block."""
    Bt, Theta, s = row.Bt, row.Theta, H("dealt-sums", h0, pack_sums(z, B0, E))
    h, g = s.read(64), K.many(s, 125)
    g1, g31, g32, g4, g5, g6, g7, g7r, g8, g9 = (g[i] for i in range(10))
    a, (radius, pad, psi, psi1, psi2), roots = x[:257], x[259:264], x[264:291]
    e = np.concatenate([1 - x[293:308].sum(axis=0, keepdims=True), x[293:308]])
    every = np.concatenate([e, x[291:293], x[308:309]])
    r = [x[257 + t] + sigma[t] - 2**17 * x[291 + t] for t in (0, 1)]
    C = cyclic(c)
    k = np.concatenate([times(C @ WHOLE, kappa), [pad]])
    f = times((C.T @ C @ WHOLE)[:128], kappa) * array([[1]] + [[2]] * 127)
    n = o + sum((b + (chi >> l & 1) * (1 - 2 * b)) * 2**l for l, b in enumerate(twins)) - 2**13 * x[308] - 2**12
    eta0 = 2**25 * n + row.half
    signed = [g1, -g31, -g32, -g4, g5, -g6, -g7r, -g8, -g9]
    X = np.concatenate([a, kappa, [pad], roots, every, r, [radius, psi1]])
    Y = K.join([4 * g1 * a + g7 * times(np.asarray(Ot).T, k), 4 * (g5 + g6) * np.concatenate([f, [pad]]),
                *(w * roots[3 * i:3 * i + 3] for i, w in enumerate(signed)), g[10:29, None] * every,
                *(w[None] for w in (4 * g31 * ((M[0] - 1) @ e - r[0]), 4 * g32 * ((M[1] - 1) @ e - r[1]),
                                    4 * g4 * (HIGH @ e - radius) + 4 * (g9 - g8) * psi, 4 * g7r * (2**17 - 1 - psi1)))])
    Z = (g1 * (4 * 8200**2 + 1) - g31 - g32 - g4 - g7r + g5 * (4 * Bt**2 + 1) + g6 * (4 * Bt**2 - 8 * pad - 1)
         + g7 * (2**36 * psi + 2**19 * psi1 + psi2 - 2**35) + g8 * (4 * eta0 - 4 * Theta - 1) - g9 * (4 * eta0 + 4 * Theta + 1)
         + (g[10:29, None] * every).sum() - rows_term(g[29:], x[309:], R, x[:291] - array(CENTRES)[:, None], z))
    return h, fill(K.join([X, last[None]]), 9), fill(Y, 9), Z


def prove(row, name, o, chi, entries, kappa, twins, c, sigma, Ot, masks, draws):
    """The body. entries come from Entries, and masks are the values r(0) of the first 462 sharings of the block's deal."""
    masks, column = array(masks), lambda v: array([[int(t) % p] for t in v])
    masked, mu = enc(array(entries) - masks[:309]), K.rows(masks[405:462, None])
    x = [v - m for v, m in zip(entries[:291], CENTRES)]
    y, h0, R, z = Rows("dealt-rows", [name, le(o, 2), le(chi, 2), masked], x, B0, E, masks[309:405], draws)
    h, X, Y, Z = claim(row, h0, R, z, column(entries + y), mu[18], column(kappa), column(twins), c, sigma, Ot, o, chi)
    assert (X * Y).sum() == Z, "(E): the equations hold, here in their weighted sum"
    return masked + enc(array(y) - masks[309:405]) + pack_sums(z, B0, E) + bytes(Fold("dealt-fold", h, X, Y, mu))


def point(row, name, o, chi, body, kappa, twins, c, sigma, Ot, masks):
    """Point of the proof with this body, on the checkers' points of kappa, of the twins and of the 462 masks."""
    assert len(body) == BODY and chi < 2**13
    x, z, mu = array(dec(body[:4050]))[:, None] + masks[:405], unpack_sums(body[4050:4410], B0, E), K.rows(masks[405:462])
    h0, R = matrix("dealt-rows", [name, le(o, 2), le(chi, 2), body[:3090]], body[3090:4050], 291)
    return Point("dealt-fold", *claim(row, h0, R, z, x % p, mu[18], kappa, twins, c, sigma, Ot, o, chi), mu, K.dec(body[4410:]))
