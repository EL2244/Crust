"""Arithmetic for moulin_tracked_inputs_toy.py: fields modulo P, the signing layer at full and at small size, and an ideal engine."""
import hashlib
import importlib
import sys
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _inputs_kit import H, flow

sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "moulin"))
SL, PK, ML = (importlib.import_module(m) for m in ("_moulin", "_pick", "_mldsa"))      # Moulin's shared modules lie in a folder of their own
P, Q = SL.P, SL.Q
assert pow(7, (P - 1) // 3, P) != 1 and pow(7, (P - 1) // 5, P) != 1      # X^3 - 7 and X^5 - 7 have no factor
I = lambda x: np.asarray(x, dtype=np.int64)
centre = lambda x, m: (x + m // 2) % m - m // 2


def times(a, b):
    a, b = I(a) % P, I(b) % P
    return (((a * (b >> 30) % P << 15) + a * (b >> 15 & 32767)) % P * 32768 + a * (b & 32767)) % P


def mul(a, b, m): return times(a, b) if m == P else I(a) % m * (I(b) % m) % m
def dot(rows, v, m=P): return mul(rows.reshape(rows.shape + (1,) * (I(v).ndim - 1)), I(v)[None], m).sum(1) % m
def F(key, *label, n=48): return flow(n, "F", key, label)
def draw(m, shape, key, *label): return I(np.frombuffer(flow(8 * int(np.prod(shape)), "draw", key, label), "<u8") % np.uint64(m)).reshape(shape)
def add(xs, m=P): return sum(I(x) % m for x in xs) % m
def rng(*label): return np.random.default_rng(list(H(*label)))


def ext(a, b):
    """The product in the field with P^d elements, on the last axis."""
    a, b = np.broadcast_arrays(I(a), I(b))
    d, out = a.shape[-1], np.zeros(a.shape, np.int64)
    for i in range(d):
        for j in range(d):
            out[..., (i + j) % d] += times(a[..., i], b[..., j]) * (7 if i + j >= d else 1) % P
    return out % P


def solve(A, b, m):
    """One solution x of A x = b modulo a prime, and a basis of the kernel. Lists of integers."""
    A, piv, n = [[int(v) % m for v in r] + [int(y) % m] for r, y in zip(A, b)], [], len(A[0])
    for c in range(n):
        r = next((i for i in range(len(piv), len(A)) if A[i][c]), None)
        if r is not None:
            k = len(piv)
            A[k], A[r] = A[r], A[k]
            A[k] = [v * pow(A[k][c], -1, m) % m for v in A[k]]
            A = [row if i == k else [(x - row[c] * y) % m for x, y in zip(row, A[k])] for i, row in enumerate(A)]
            piv.append(c)
    x, ker = [0] * n, []
    for k, c in enumerate(piv):
        x[c] = A[k][n]
    for c in (c for c in range(n) if c not in piv):
        ker.append([1 if i == c else -A[piv.index(i)][c] % m if i in piv else 0 for i in range(n)])
    return I(x), [I(v) for v in ker]


def over(a, b):
    """a / b in the field with P^d elements."""
    d = len(b)
    return solve(np.array([ext(b, np.eye(d, dtype=np.int64)[i]) for i in range(d)]).T, a, P)[0]


def weight(S, i, m, at=0):
    w = 1
    for j in set(S) - {i}:
        w = w * (at - j) * pow(i - j, -1, m) % m
    return w


def conv(a, b, m=P):
    """The product in Z_m[X]/(X^n + 1), by one product of integers."""
    big = lambda v: int.from_bytes(np.stack([I(v) % m, 0 * I(v)], 1).astype("<i8").tobytes(), "little")
    f = np.frombuffer((big(a) * big(b)).to_bytes(32 * len(a), "little"), "<u8").reshape(-1, 2) % np.uint64(m)
    f = (I(f[:, 0]) + mul(f[:, 1], 2 ** 64 % m, m)) % m
    return (f[:len(a)] - f[len(a):]) % m


def conj(a): return np.r_[a[:1], -a[:0:-1]]


class Layer:
    """The signing layer on a stock key. n = 256 is ML-DSA-65. A small n keeps all moduli, scales, noise and the window, with 12 cells."""

    def __init__(L, n, l, k, caps, cells, attempts, audited, rows):
        L.n, L.l, L.k, L.n1, L.ns, L.ng, L.caps, L.cells, L.full = n, l, k, n * l, n * (l + k), n // 2, caps, cells, n == 256
        L.attempts, L.audited, L.rows, L.width, L.nf = attempts, audited, rows, SL.CELL if n == 256 else -(-P // cells), cells + 13
        L.sets = {a: dict(g=SL.SETS[a]["g"], window=SL.SETS[a]["window"], dither=SL.dither_width(a), bound=b) for a, b in (("small", 40), ("large", 128))}
        L.memo = {}

    def part(L, ab): return np.r_[np.full(L.n1, ab[0]), np.full(L.ns - L.n1, ab[1])]
    def polys(L, v): return I(v).reshape(-1, L.n)
    def star(L, g, x, s): return add(conv(times(a, w), conj(b)) for a, b, w in zip(L.polys(x), L.polys(s), [g[0]] * L.l + [g[1]] * L.k))
    def gamma(L, s): return L.star((1, 16), s, s)[:L.ng]
    def bits(L, s): return (lambda G: I([G[0] <= L.caps[0], int((G[1:].astype(object) ** 2).sum()) <= L.caps[1]]))(centre(L.gamma(s), P))

    def matrix(L, rho):
        if rho not in L.memo:
            a = ML.expand_a(rho) if L.full else draw(Q, (L.k, L.l, L.n), rho)
            L.memo[rho] = (a, ML.Matrix(a), PK.Offsets(a)) if L.full else (a,)
        return L.memo[rho]

    def image(L, rho, y):
        y, a = I(y) % Q, L.matrix(rho)
        top = a[1].times(y[:L.n1]) if L.full else np.concatenate([add((conv(u, v, Q) for u, v in zip(row, L.polys(y[:L.n1]))), Q) for row in a[0]])
        return (top + y[L.n1:]) % Q

    def lift(L, par, x, seed=None):
        big = times(L.part([(P - 1) // (2 * g * Q) for g in par["g"]]), x)
        e = [0] * L.ns if seed is None else [int(round(v * P)) for v in rng("dither", seed).standard_normal(L.ns) * L.part(par["dither"])]
        return I([(2 * (Q * int(v) + d) + P) // (2 * P) % Q for v, d in zip(big, e)])

    def public(L, rho, t): return rho + ML.pack(ML.power2round(t)[0], 10) if L.full else H("pk", rho, t)
    def mu(L, pk, ctx, msg): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, len(ctx)]) + ctx + msg).digest(64)

    def pick(L, rho, mu, w):
        if L.full:
            out = PK.pick(mu, PK.rd(w), L.matrix(rho)[2])
            return out and dict(k=out[0], w1=out[1], ct=out[2], c=out[3], auto=out[4])
        ct = H("challenge", mu, w >> 19)
        c = draw(2, L.n, ct) * 2 - 1
        return dict(k=0, w1=w >> 19, ct=ct, c=c, auto=centre(conv(c, conj(c))[:L.ng], P))

    def form(L, pick, u, G):
        """Y_c(u, Gamma), on scalars or on the coordinates of a MAC."""
        co = np.r_[pick["c"], pick["auto"][:1], 2 * pick["auto"][1:]]
        return times(-12, dot(co[None], np.concatenate([u, G]))[0])

    def admitted(L, par, v):
        lo = np.arange(L.cells) * L.width
        dn, up = (v - np.minimum(lo + L.width, P) + 1) % P, (v - lo) % P
        return I((par["window"][0] <= dn) & (dn <= up) & (up < par["window"][1]))

    def verdict(L, par, v, vh):
        """The coefficients in K3 of the masked verdict on f: cells, kappa, kappa Delta, kappa phi, phi and 1."""
        e, C = np.eye(3, dtype=np.int64), np.zeros((L.nf, 3), np.int64)
        C[:L.cells, 0] = L.admitted(par, v)
        C[L.cells:L.cells + 9] = np.r_[ext(e, vh), times(e, -v), -e % P]
        return C

    def times_c(L, c, s1): return np.concatenate([conv(c, u, Q) for u in L.polys(s1)])

    def assemble(L, rho, t, pick, z, ctx, msg):
        """A signature that the verifier accepts, or None. The small size tests only that z and the gap to w1 are short."""
        if not L.full:
            gap = (L.image(rho, np.r_[z, np.zeros(L.ns - L.n1, np.int64)]) - L.times_c(pick["c"], t) - (pick["w1"] << 19) - 2 ** 18) % Q
            return H("sig", pick["ct"], z) if max(abs(centre(z, Q))) < 2 ** 19 and max(abs(centre(gap, Q))) < 2 ** 19 else None
        z, t1 = centre(z + PK.Offsets.vector(pick["k"]), Q), ML.power2round(t)[0]
        r = (L.matrix(rho)[1].times(z) - L.times_c(pick["c"], t1 << 13)) % Q
        h = I(ML.decompose(r)[0] != pick["w1"])
        if h.sum() > 55 or max(z) >= 2 ** 19 or min(z) <= -2 ** 19:
            return None
        sig = ML.encode_signature(pick["ct"], z, h)
        try:
            mldsa.MLDSA65PublicKey.from_public_bytes(L.public(rho, t)).verify(sig, msg, ctx)
            return sig
        except InvalidSignature:
            return None

    def program(L, kind):
        """Values of the engine: name, shape, and whether it is random, opens under a mask with a check, or is a last product with a carry."""
        R, A = L.rows, L.attempts
        if kind == "key":
            return dict(s=(L.ns, "open"), G=(L.ng, "open"), om=(L.ns, "free"), mG=(L.ng, "free"), mu=(R, "free"))
        return dict(D=(3, "free"), rs=(L.ns, "free"), rG=(L.ng, "free"), mu=(R, "free"), ka=((A, 3), "free"), ph=((A, 3), "free"), m=((A, 11), "free"),
                    x=((A, L.ns), "open"), er=(A, "open"), cell=((A, L.cells), "open"), kD=((A, 3), "open"), kp=((A, 3), "open"), u=((A, L.n), "open"),
                    Mx=((A, L.ns, 3), "carry"), Mer=((A, 3), "carry"), MrG=((L.ng, 3), "carry"), Mu=((A, L.n, 3), "carry"), Mm=((A, 6, 3), "carry"))


class Engine:
    """The ideal engine of one list of uploads. All values follow from the seeds behind them. A share is a stream of its holder, and the first party adds what opens."""

    def __init__(E, L, kind, par, S, seeds):
        E.L, E.S, E.seeds, E.prog, all_ = L, S, seeds, dict(L.program(kind)), H("all", seeds)
        E.sum = lambda name, shape: add(draw(P, shape, e, name) for e in seeds)
        v = E.val = {a: E.sum(a, sh) for a, (sh, how) in E.prog.items() if how == "free"}
        if kind == "key":
            v["s"] = draw(9, L.ns, all_, "s") - 4
            v["G"], v["bits"] = L.gamma(v["s"]), L.bits(v["s"])
            return
        A, g = L.attempts, rng(all_)
        v["x"] = I(np.rint(g.standard_normal((A, L.ns)) * SL.VAR ** .5)) % P
        v["E"], v["r"] = I([PK.noise(lambda b: int(g.integers(2 ** b))) for _ in range(A)]), draw(P, A, all_, "r")
        v["bits"] = I(g.random(A) > (0.004 if L.full else 0.1))
        v["er"], v["cell"] = (v["E"] + v["r"]) % P, I(v["r"][:, None] // L.width == np.arange(L.cells))
        v["kD"], v["kp"], v["u"] = ext(v["ka"], v["D"]), ext(v["ka"], v["ph"]), I([L.star(par["g"], x, v["rs"]) for x in v["x"]])
        mac = lambda y: times(I(y)[..., None], v["D"])
        v.update(Mx=mac(v["x"]), Mer=mac(v["er"]), MrG=mac(v["rG"]), Mu=mac(E.sum("u", (A, L.n))), Mm=mac(v["m"][:, :6]))
        f = np.concatenate([E.sum("cell", (A, L.cells)), v["ka"], E.sum("kD", (A, 3)), E.sum("kp", (A, 3)), v["ph"], np.ones((A, 1), np.int64), v["m"][:, 6:]], 1)
        for i in S:      # tags on f and on the five masks of its rows; where a value opens under a mask, the tag is on the mask
            E.prog["K%d" % i], E.prog["g%d" % i] = (5, "free"), ((A, L.nf + 5, 5), "carry")
            v["K%d" % i] = E.sum("K%d" % i, 5)
            v["g%d" % i] = times(f[..., None], v["K%d" % i])

    def opened(E): return {"bits": E.val["bits"]} | {a: (E.val[a] - E.sum(a, sh)) % P for a, (sh, how) in E.prog.items() if how != "free"}
    def checked(E): return ["bits"] + [a for a, (sh, how) in E.prog.items() if how == "open"]


FULL = Layer(256, 5, 6, SL.CAPS, 120, 30, 8, 5)
SMALL = Layer(8, 1, 1, (1150, 450000), 12, 6, 2, 3)
