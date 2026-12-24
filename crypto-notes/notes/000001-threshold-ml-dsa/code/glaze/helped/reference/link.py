"""Section 8 of specs/glaze-helped-dealt.md: the link, for the prover and for checkers on their points."""
import numpy as np

from base import H, le, pack, unpack
from dealt_relation import Fold, Point, Rows, fill, matrix, pack_sums, rows_term, unpack_sums
from prime import K, array, dec, enc, p, times

B0, E = 1100000, 26


def sizes(m):
    """n_h, n' and n_L."""
    nh = (m + 1).bit_length() - 1
    return nh, m + 160 + 160 * nh, (m + 160 + 160 * nh).bit_length()


def count(m): return 160 * sizes(m)[0] + 96 + 3 * (2 * sizes(m)[2] + 1)
def length(m): return 20 + 1600 * sizes(m)[0] + 960 + 312 + 30 * (2 * sizes(m)[2] + 1)
def parities(body): return unpack(body[:20], 1, 160)


def tests(tr, i, m):
    """The matrix R^L."""
    b = np.frombuffer(H("dealt-tests", tr, le(i, 2)).read(160 * -(-m // 8)), np.uint8).reshape(160, -1)
    return np.unpackbits(b, axis=1, bitorder="little")[:, :m].astype(np.int64)


def claim(tr, i, h0, R, z, pi, kappa, b, nu, h, y, last):
    """h'_0, X, Y and Z."""
    (nh, n, levels), s = sizes(len(b)), H("dealt-link-sums", h0, pack_sums(z, B0, E))
    digest, g = s.read(64), K.many(s, n + 160 + 96)
    x = np.concatenate([b, nu, h])
    Y = g[:n, None] * x
    high = sum(h[u::nh] * 2**u for u in range(nh))
    odd = nu + times(tests(tr, i, len(b)), b) - array(pi)[:, None] - 2 * high
    Z = Y.sum() - (g[n:n + 160, None] * odd).sum() - rows_term(g[n + 160:], y, R, kappa, z)
    return digest, fill(K.join([x, last[None]]), levels), fill(Y, levels), Z


def prove(tr, i, root, sent, kappa, b, nu, masks, draws):
    """The body. sent holds the masked kappa and twins of Roots, and masks are the values r(0) of the link's deal."""
    nh, masks, column = sizes(len(b))[0], array(masks), lambda v: array([[int(t) % p] for t in v])
    S = (np.array(nu, np.int64) + tests(tr, i, len(b)) @ np.array(b, np.int64)).tolist()
    pi, h, at = [v & 1 for v in S], [v >> u + 1 & 1 for v in S for u in range(nh)], 160 * nh
    head, mu = [pack(pi, 1), enc(array(h) - masks[:at])], K.rows(masks[at + 96:, None])
    y, h0, R, z = Rows("dealt-link-rows", [tr, le(i, 2), root, sent, *head], kappa, B0, E, masks[at:at + 96], draws)
    digest, X, Y, Z = claim(tr, i, h0, R, z, pi, *map(column, (kappa, b, nu, h, y)), mu[len(mu) - 1])
    assert (X * Y).sum() == Z
    return b"".join(head) + enc(array(y) - masks[at:at + 96]) + pack_sums(z, B0, E) + bytes(Fold("dealt-link-fold", digest, X, Y, mu))


def point(tr, i, root, sent, body, kappa, b, nu, masks):
    """Point of the link with this body, on the checkers' points of kappa, of the twins and of the masks."""
    at = 160 * sizes(len(b))[0]
    end = 20 + 10 * (at + 96)
    assert len(body) == length(len(b))
    x, mu = (array(dec(body[20:end]))[:, None] + masks[:at + 96]) % p, K.rows(masks[at + 96:])
    h0, R = matrix("dealt-link-rows", [tr, le(i, 2), root, sent, body[:20], body[20:end - 960]], body[end - 960:end], 128)
    z = unpack_sums(body[end:end + 312], B0, E)
    made = claim(tr, i, h0, R, z, parities(body), kappa, b, nu, x[:at], x[at:], mu[len(mu) - 1])
    return Point("dealt-link-fold", *made, mu, K.dec(body[end + 312:]))
