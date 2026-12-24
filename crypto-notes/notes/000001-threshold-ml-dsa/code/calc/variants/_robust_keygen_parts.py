"""Constants, rows and the ideal box for robust_keygen_inputs.py."""
import functools
import itertools

import numpy as np

from _inputs_kit import H, Net, Party, Refused, flow, rising, step
from _smooth_keygen_table import below, centred, digits, gauss, solve, turns, uniform, width

MOD = dict(m=1125899882987521, q=8380417, a=4398046504961, b=8796093008897)      # the prime of the box, q, M1 and M2
PM, q, PR, ZERO = MOD["m"], MOD["q"], (67104769, 67090433), bytes(32)
AT = dict(sk=slice(0, 64), sk2=slice(64, 128), ok=slice(128, 192), s=slice(192, 208))
NX, KR, ROWS = 208, 32, (("sk", "sk2"), ("ok", "sk"), ("sk", "s"))      # a row has a key and a payload, which is 0 at the second prime
CLAIMS = [("rows", p) for p in PR for _ in range(2)] + [(F, MOD[F]) for F in "qab" for _ in range(2)]
CUT = np.cumsum([0] + [width(p) for _, p in CLAIMS])
SIG, MASK, W, W2 = 25.92**0.5, 2.0**24, 32.0, 2.0**14
K1 = 8 * KR * (32 * SIG**2 + W**2)
A_, M_, M2_, N_ = slice(0, NX), slice(NX, NX + 3 * KR), slice(NX + 3 * KR, NX + 4 * KR), slice(NX + 4 * KR, NX + 4 * KR + CUT[-1])
KEYCAP, NORMCAP = 140, 450
big = lambda x: np.array([int(y) for y in x], object)
small = lambda x: np.array(x, np.int64)
join = lambda d: sum(3**k * int(x) for k, x in enumerate(d))
same = lambda a, b: H(a) == H(b)


def at(xs, ys, x):
    """The value at x of the polynomials through the vectors ys at the points xs, field by field."""
    out = {}
    for F in ys[0]:
        p, acc = MOD[F], 0
        for i, xi in enumerate(xs):
            w = 1
            for j, xj in enumerate(xs):
                w = w * (x - xj) * pow(xi - xj, -1, p) % p if j != i else w
            acc = acc + ys[i][F] * w
        out[F] = acc % p
    return out


def decode(pts, f, need):
    """f + 1 points whose polynomials pass through need whole vectors, or None."""
    for base in itertools.combinations(pts, f + 1):
        xs, ys = [x for x, _ in base], [y for _, y in base]
        if sum(x in xs or same(at(xs, ys, x), y) for x, y in pts) >= need:
            return xs, ys


@functools.lru_cache(4)
def halves(seed): return {(r, p): turns(below(p, 64, "half", seed, r, p)) % p for r in range(3) for p in PR}
def matrix(rho, build=None): return np.c_[turns(below(q, 8, "A", rho, build)) % q, np.eye(8, dtype=np.int64)]
def payload(r, x): return x[AT[ROWS[r][1]]] if r < 2 else (lambda y: (y.__setitem__(slice(0, 64, 4), x[AT["s"]]), y)[1])(np.zeros(64, np.int64))
def phi(M, r, p, x): return ((PR[1] % p) * (payload(r, x) % p) - M[r, p] @ (x[AT[ROWS[r][0]]] % p)) % p
def table(M, x): return np.array([[phi(M, r, p, x) for p in PR] for r in range(3)])
def errors(seed, tab, x): return centred(tab - table(halves(seed), x), np.array(PR)[:, None])


def phi_back(M, r, p, g):
    """The weights on the secrets of the inner product of g with phi."""
    out = np.zeros(NX, np.int64)
    out[AT[ROWS[r][1]]] += (PR[1] % p) * (g if r < 2 else g[::4]) % p
    out[AT[ROWS[r][0]]] -= g @ M[r, p] % p
    return out % p


@functools.lru_cache(8)
def projection(sid, coin): return (lambda b: b[0] * (1 - 2 * b[1]))(np.unpackbits(np.frombuffer(flow(KR * 3 * KR // 4, "projection", sid, coin), np.uint8)).reshape(2, KR, 3 * KR).astype(np.int64))


def shuffle(net, sid, coin, j):
    """Places and signs of the signed permutations of uploader j, group after group."""
    if not net.uses("permutation"):
        return np.arange(3 * KR), np.ones(3 * KR, np.int64)
    g = [np.random.default_rng(list(flow(16, "shuffle", sid, coin, j if net.uses("uploader in the permutation") else 0, b))) for b in range(3)]
    return np.concatenate([KR * b + x.permutation(KR) for b, x in enumerate(g)]), np.concatenate([2 * x.integers(0, 2, KR) - 1 for x in g])


def beta(sid, coin, c): return uniform(CLAIMS[c][1], 80, "claim", sid, coin, c)


def weights(net, sid, coin, M, tab, pr, Pi):
    """The digits of all claims on the secrets and masks, the totals of claims on rows, and the weights of claims across fields."""
    V, rest = [], []
    for c, (kind, p) in enumerate(CLAIMS):
        w, draw = np.zeros(NX + 3 * KR, np.int64), beta(sid, coin, c)
        if kind == "rows":
            b, total = draw[3:3 + KR], 0
            for r in range(len(pr)):
                g = b @ Pi[:, :64] % p * draw[r] % p
                total += int(draw[r]) * int((b * (pr[r] % p) % p).sum()) - int((g * tab[r][PR.index(p)] % p).sum())
                w[:NX] -= phi_back(M, r, p, g)
                w[NX + r * KR:NX + r * KR + KR] += draw[r] * b % p
            rest.append(total % p)
        else:
            draw[64:] *= kind == "q" and net.uses("s in the claims")
            w[128:208] = draw
            rest.append(big(draw[:80 if kind == "q" else 64]))
        V.append(digits(centred(w, p), width(p)))
    return np.concatenate(V), rest


def draw_inputs(net, key):
    """The integers of an uploader, and its inputs in four fields."""
    a, m, m2 = gauss(MASK, NX, key, 1), np.concatenate([gauss(W, KR, key, 3, b) for b in range(3)]), gauss(W2, KR, key, 5)
    n = [gauss(MASK, width(p), key, 6, c if net.uses("a stream for each claim") else 0) if net.uses("a stream for each claim") else gauss(MASK, 28, key, 6)[:width(p)] for c, (_, p) in enumerate(CLAIMS)]
    for c, (kind, p) in enumerate(CLAIMS):
        if kind == "rows" or not net.uses("digit masks as drawn"):
            n[c] = n[c] - digits(np.array(centred(join(n[c]), p)), width(p))
    return fields(np.r_[a, m, m2, np.concatenate(n)])


def fields(x):
    nu = lambda F: [join(x[N_][CUT[c]:CUT[c + 1]]) for c, (kind, _) in enumerate(CLAIMS) if kind == F]
    return {F: big(list(x if F == "m" else x[128:208 if F == "q" else 192]) + nu(F)) % p for F, p in MOD.items()}


purpose_of = lambda r: H("purpose", r["label"], r["old"], r["T"], r["f"], r["vks"])
base_of = lambda x: H("made", x["task"], x["sid"], x["V"], x["pk"], x["t"], x["table"])
entry_of = lambda x: H("entry", base_of(x), x["i"], x["salt"], x["pts"])
name_of = lambda x: H("name", base_of(x), x["entries"])


class World(Net):
    """Dealing, products and their check are ideal. truth is read only by the last test of a play."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.dealt, n.polys, n.runs, n.truth, n.bits = {}, {}, {}, {}, (1, 1)

    def uses(n, rule):
        """A rule that all parties keep or drop together."""
        n.met.add(rule)
        return rule not in n.drop

    def poly(n, v, f): return {F: [x] + [big(n.rng.integers(0, MOD[F], len(x))) for _ in range(f)] for F, x in v.items()}
    def point(n, P, i): return {F: sum(c * i**k for k, c in enumerate(cf)) % MOD[F] for F, cf in P.items()}

    def points(n, sid, D, f, i):
        """The points of i on the secrets, both bits and three coins, and on the inputs of each dealer of D. The first call fixes all inputs."""
        if (sid, tuple(D)) not in n.runs:
            g = n.rng
            while True:
                sk, ok, s = g.integers(0, 2, 64) * g.integers(-1, 2, 64) * g.integers(0, 2, 64), g.integers(0, 2, 64) - g.integers(0, 2, 64), g.integers(-4, 5, 16)
                x = np.r_[sk, turns(sk) @ sk, ok, s]
                if (int(s @ s <= KEYCAP), int(x[AT["sk2"]] @ x[AT["sk2"]] <= NORMCAP)) == n.bits:
                    break
            coins = g.integers(0, PM, 9) if n.uses("a place for each coin") else np.tile(g.integers(0, PM, 3), 3)
            n.runs[sid, tuple(D)] = n.poly(dict(m=big(np.r_[x, n.bits, coins]) % PM), f)
            n.truth[sid, tuple(D)] = x
            for j in D:
                if (sid, j) in n.dealt and (sid, j) not in n.polys:
                    n.polys[sid, j] = n.poly(n.dealt[sid, j], f)
        return n.point(n.runs[sid, tuple(D)], i)["m"], {j: n.point(n.polys[sid, j], i) for j in D if (sid, j) in n.polys}
