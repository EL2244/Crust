"""Sections 4 and 6 of specs/glaze-helped-ahead.md: shared values, places and deposits, the first level under the secret coin, and Apply.
Arrays of points, terms and values go by place."""
from functools import cache, reduce
from types import SimpleNamespace as Named

import numpy as np

from base import H, le, numbers
from names import CENTRES, LEAF, SIZES
from powers import Powers
from relation import Claim, Fold, Point, obj
from values import L, MUL, P, Shared, Signers, elements, els, fes, fmul, octets, wire

FP = Named(name="p", weights="p", modulus=P, read=fes, shared=Signers.fields, points=lambda v: v.points, wire=wire,
           sum=lambda *x: sum(x) % P, less=lambda x, y: (x - y) % P, times=lambda x, y: x * y % P, scale=lambda w, x: w * x % P)
FL = Named(name="l", weights="k", modulus=None, read=els, shared=Signers.elements, points=lambda v: v.kpoints, wire=octets,
           sum=lambda *x: reduce(np.bitwise_xor, x), less=np.bitwise_xor, times=fmul, scale=lambda w, x: MUL[w][x])
FIELDS = FP, FL


def bits(x):
    """bits(x_0, ..., x_f) for words that are given by their 13 bits, on the last two axes."""
    x = np.asarray(x, np.uint8).reshape(*np.shape(x)[:-2], -1)
    whole = np.pad(x, [(0, 0)] * (x.ndim - 1) + [(0, 256 - x.shape[-1])])
    return elements(np.packbits(whole, -1, "little").tobytes()).reshape(*x.shape[:-1], 32)


def basis(points):
    """For each point the coefficients of the polynomial with the value 1 there and 0 at the other points."""
    line = lambda i, j: obj([-j, 1]) * pow(i - j, -1, P)
    return np.array([reduce(lambda a, b: np.convolve(a, b) % P, (line(i, j) for j in points if j != i)) for i in points])


ELL, ELG, SENT = basis(range(16)), basis(range(31)), [*range(15), *range(16, 31)]
W = np.array([ELG[i] - ELG[15] * (i < 15) for i in SENT])
at = lambda polynomials, zeta: polynomials @ obj(pow(zeta, u, P) for u in range(polynomials.shape[-1])) % P
Rows = lambda V, zeta: obj(V[:257], [0] * 15, V[257:436], [0] * 13).reshape(29, 16) @ at(ELL, zeta) % P
narrow = lambda X, Y, z: (obj(Rows(X, z), X[436:], [0, 0]), obj(Rows(Y, z), [0, 0, 0]))
start = lambda vw1, z, i: H("fold", b"\x0b", vw1, le(z, 32), le(i, 2)).read(64)


def first_part(X, Y, masks): return [(Rows(X, i) @ Rows(Y, i) - masks[j]) % P for j, i in enumerate(SENT)]
def second_part(X, Y, masks, vw1, z, i): return Fold(*narrow(X, Y, z), start(vw1, z, i), masks[30:40])


def Scaled(proof, one, x, kappa, sums, star):
    zero = Claim(proof.st, proof.g, 0 * x, 0 * kappa, 0 * sums, 0)
    return [(a + (one - 1) * b) % P for a, b in zip(Claim(proof.st, proof.g, x, kappa, sums, star), zero)]


def Apply(proof, one, ukappa, u, coin=None):
    """proof holds what is public of one prover. coin is None in the plain form, and else vw_1, z' and the party of the prover."""
    x, kappa = one * (proof.masked + obj(CENTRES)), one * proof.kappa - ukappa
    if coin is None:
        return Point(*Scaled(proof, one, x - u[:311], kappa, u[330:343], u[329]), proof.h0, proof.F, u[311:329], one)
    x[257:] -= u[17:71]
    X, Y, Z = Scaled(proof, one, x, kappa, u[83:96], u[82])
    X, Y = narrow(X, Y, coin[1])
    X[:17] -= u[:17]
    Y[:17] -= 4 * proof.g[0] * u[:17]
    Z = one * (at(W, coin[1]) @ obj(proof.F)) + u[71] + at(ELG[15], coin[1]) * Z
    return Point(X, Y, Z, start(*coin), proof.second, u[72:82], one)


class Values:
    """The shared values of a pool on the holders S, and its places. coin tells the form, and p, j and l are places."""

    def __init__(v, S, pid, coin, n, m, K):
        v.S, v.pid, v.coin, v.K, v.signers, v.helpers = S, pid, coin, K, range(S.f + 1), range(S.f + 1, S.T)
        v.places = [(kind, number, F.name) for kind, count in enumerate((1, n, n * m)) for number in range(count) for F in FIELDS]
        v.lam = {F.name: v.points(F.name, "blind") for F in FIELDS}
        v.z = np.hstack([S.fields("helped-first-coin", pid + le(s, 2), 1).points for s in range(n)])
        v.powers = Powers(S, pid, v.lam["p"][:, 0], v.z)

    @cache
    def points(v, field, label, s=None, count=1):
        F = FIELDS[field == "l"]
        return F.points(F.shared(v.S, f"helped-{label}-{field}", v.pid + (b"" if s is None else le(s, 2)), count))

    @cache
    def kappa(v, p): return v.S.masks("kappa", v.pid + numbers(0, v.S.places[p]), [14] * 128, 0, p)
    @cache
    def early(v, s, p): return v.S.masks("early", v.pid + numbers(s, v.S.places[p]), SIZES[:LEAF], 0, p)
    @cache
    def late(v, s, p): return v.S.masks("late", v.pid + numbers(s, v.S.places[p]), SIZES[LEAF:], 41 if v.coin else 19, p)
    @cache
    def series(v, s): return v.S.bits("helped-series", v.pid + le(s, 2), 1, v.signers)
    @cache
    def block(v, b): return v.S.bits("bit", v.pid + le(b, 2), v.K, v.signers)

    def Y(v, words): return Shared(words.T, words.sets, bits(words.pieces)).kpoints
    def mu(v, s): return np.array([x[:, s] for x in v.powers.mu])

    def prover(v, s, p):
        """The products of points at the places of the prover p."""
        lam, masks, sums = v.lam["p"], np.hstack([v.early(s, p).points, v.late(s, p).points]), v.series(s).points[:, 0, p]
        if not v.coin:
            return lam * np.hstack([masks, sums])
        cells = np.hstack([masks[:, :257], 0 * masks[:, :15]]).reshape(-1, 17, 16)
        rows = (cells * (ELL @ v.mu(s)[:16] % P).T[:, None]).sum(2)
        G = (masks[:, 311:341] * (W @ v.mu(s) % P).T).sum(1)
        return np.hstack([rows, lam * masks[:, 257:311], G[:, None], lam * masks[:, 341:], lam * sums])

    @cache
    def terms(v, kind, number, field):
        F, lam = FIELDS[field == "l"], v.lam[field]
        if kind == 0:
            parts = [lam] + [lam * v.kappa(p).points for p in v.signers if F is FP]
        elif kind == 1:
            parts = [v.prover(number, p) for p in v.signers] if F is FP else [fmul(lam, v.Y(v.series(number)))]
            parts.append(F.times(v.points(field, "factor", number, len(v.signers)), v.points(field, "screen", number)))
        else:
            parts = [lam[:, :0] if F is FP else fmul(lam, v.Y(v.block(number)))]
        return [F.scale(L(F.weights, j, v.S.T), x) for j, x in enumerate(np.concatenate(parts, 1))]

    @cache
    def hand(v, j, l, kind, number, field):
        name = v.pid + numbers(v.S.places[j], v.S.places[l]) + bytes([kind]) + le(number, 2)
        return FIELDS[field == "l"].read(len(v.terms(kind, number, field)[j]))(v.S.under("helped-hand-" + field, (j, l), name))

    def deposit(v, j, *place): return FIELDS[place[2] == "l"].sum(v.terms(*place)[j], *(v.hand(j, l, *place) for l in v.signers))
    def deposits(v, j): return b"".join(FIELDS[x[2] == "l"].wire(v.deposit(j, *x)) for x in v.places)

    @cache
    def values(v, l, *place):
        """The values of the signer l, or of the coordinator at l = None."""
        F = FIELDS[place[2] == "l"]
        if l is None:
            return F.sum(*(v.deposit(j, *place) for j in v.helpers))
        return F.less(v.terms(*place)[l], F.sum(*(v.hand(j, l, *place) for j in v.helpers)))
