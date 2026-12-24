"""Parts of certificates_cheaper_inputs.py: the field of six values, polynomials, a small Winternitz tree, set-up, and the ideal engine."""
import hashlib
from functools import lru_cache

import numpy as np

from _inputs_kit import H, Net, Party, Refused, controls, flow, rising, step

Q, R, L, NI = 8380417, 6, 5, 4                       # modulus, rows of a test, polynomials of the key, indices of the small ring
ROWS = {1: 4, 2: L * NI, 3: 6 * NI, 4: 12}           # values in a row
ELS = {1: 1, 2: NI, 3: NI, 4: 2}                     # elements in a row
DIGITS, TRIES = 8, 1 << 17                           # digits of a signed digest; calls that a forger may make
LEAD = "c"


def base(ok):
    """A test of the base, which no play drops."""
    if not ok:
        raise Refused("base")


def vals(key, shape, *label):
    n = int(np.prod(shape))
    return (np.frombuffer(flow(8 * n, key, label), dtype=np.uint64) % Q).astype(np.int64).reshape(shape)


def emul(a, b):
    """The product in F_q[Z]/(Z^6 - 10), on the last axis."""
    a, b = np.broadcast_arrays(a, b)
    out = np.zeros(a.shape, np.int64)
    for i in range(6):
        t = np.roll(a[..., i:i + 1] * b % Q, i, axis=-1)
        t[..., :i] = t[..., :i] * 10 % Q
        out += t
    return out % Q


def edot(K, Y): return emul(K, Y).sum(-2) % Q
def one(): return np.eye(1, 6, dtype=np.int64)[0]


def einv(a): return solve([emul(a, u) for u in np.eye(6, dtype=np.int64)], one(), columns=True)


def els(a, v):
    """A row as elements. Row 2 holds the five values at one index and a zero, row 3 the six, and the others go in sixes."""
    if a in (2, 3):
        v = np.swapaxes(v.reshape(v.shape[:-1] + (-1, NI)), -1, -2)
        return np.concatenate([v, np.zeros(v.shape[:-1] + (6 - v.shape[-1],), np.int64)], -1)
    v = np.concatenate([v, np.zeros(v.shape[:-1] + (6 * ELS[a] - ROWS[a],), np.int64)], -1)
    return v.reshape(v.shape[:-1] + (ELS[a], 6))


def wide(e): return np.concatenate([e, np.zeros(e.shape[:-2] + (NI - e.shape[-2], 6), np.int64)], -2)


@lru_cache(None)
def lag(src, dst):
    M = np.zeros((len(dst), len(src)), np.int64)
    for a, x in enumerate(dst):
        for b, y in enumerate(src):
            num = den = 1
            for z in src:
                if z != y:
                    num, den = num * (x - z) % Q, den * (y - z) % Q
            M[a, b] = num * pow(den, -1, Q) % Q
    return M


def move(src, dst, v):
    v = np.asarray(v)
    return (lag(tuple(src), tuple(dst)) @ v.reshape(len(v), -1) % Q).reshape((len(dst),) + v.shape[1:])


def elag(nodes, z):
    """The weights of these nodes at the element z."""
    out = []
    for y in nodes:
        t = one()
        for x in nodes:
            t = t if x == y else emul(t, (z - x * one()) % Q) * pow(y - x, -1, Q) % Q
        out.append(t)
    return np.stack(out)


def at(slots): return tuple(-s % Q for s in slots)
def fits(xs, pts, deg): return bool((move(xs[:deg + 1], xs, pts[:deg + 1]) == pts % Q).all())


def share(key, label, xs, deg, shape=None, slots=(), v=None):
    """Points at xs of polynomials of this degree: random, or with the values v at the slots."""
    shape = v.shape[1:] if shape is None else shape
    free = vals(key, (deg + 1 - len(slots),) + tuple(shape), label)
    return move(at(slots) + tuple(range(1000, 1000 + len(free))), xs, free if v is None else np.concatenate([v % Q, free]))


def packed(v, k):
    """(..., NI) to (k, ..., NI / k): slot s of block b holds index bk + s."""
    return np.moveaxis(v.reshape(v.shape[:-1] + (NI // k, k)), -1, 0)


def unpacked(v): return np.moveaxis(v, 0, -1).reshape(v.shape[1:-1] + (NI,))


def solve(rows, rhs, columns=False):
    """The one solution of a linear system modulo q, or None."""
    rows = np.array(rows).T if columns else rows
    A, n, r = [[int(x) % Q for x in row] + [int(y) % Q] for row, y in zip(rows, rhs)], len(rows[0]), 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None:
            return None
        A[r], A[p] = A[p], A[r]
        inv = pow(A[r][c], -1, Q)
        A[r] = [x * inv % Q for x in A[r]]
        A = [row if i == r or not row[c] else [(x - row[c] * y) % Q for x, y in zip(row, A[r])] for i, row in enumerate(A)]
        r += 1
    return np.array([A[i][n] for i in range(n)], np.int64)


# A Winternitz tree with values of 24 bytes, on digests of 32 bits.
def G(*a): return hashlib.shake_256(b"".join(x if isinstance(x, bytes) else int(x).to_bytes(4, "little") for x in a)).digest(24)


def digits(name, root, leaf, rnd, m):
    d = [x for b in G(b"msg", name, root, leaf, rnd, m)[:DIGITS // 2] for x in (b >> 4, b & 15)]
    return d + [(15 * DIGITS - sum(d)) >> 4, (15 * DIGITS - sum(d)) & 15]


def chain(name, leaf, i, x, a, b):
    for t in range(a, b):
        x = G(b"chain", name, leaf, i, t, x)
    return x


class Tree:
    def __init__(s, key, height):
        s.sk, s.name, s.height = flow(24, key, "secret seed"), flow(36, key, "public seed and address"), height
        s.levels = [[G(b"leaf", s.name, l, *[chain(s.name, l, i, s.start(l, i), 0, 15) for i in range(DIGITS + 2)]) for l in range(1 << height)]]
        for t in range(height):
            s.levels.append([G(b"node", s.name, t, i, *s.levels[t][2 * i:2 * i + 2]) for i in range(len(s.levels[t]) // 2)])
        s.root = s.levels[-1][0]

    def start(s, leaf, i): return G(b"start", s.sk, s.name, leaf, i)
    def rnd(s, leaf): return G(b"rnd", s.sk, s.name, leaf)

    def sign(s, leaf, rnd, m):
        return dict(leaf=leaf, rnd=rnd, x=[chain(s.name, leaf, i, s.start(leaf, i), 0, d) for i, d in enumerate(digits(s.name, s.root, leaf, rnd, m))],
                    path=[s.levels[t][leaf >> t ^ 1] for t in range(s.height)])


def climbs(name, root, leaf, height, m, sig):
    if not isinstance(sig, dict) or len(sig["x"]) != DIGITS + 2 or len(sig["path"]) != height or len(sig["rnd"]) != 24 or any(len(x) != 24 for x in sig["x"] + sig["path"]):
        return False
    x = G(b"leaf", name, leaf, *[chain(name, leaf, i, sig["x"][i], d, 15) for i, d in enumerate(digits(name, root, leaf, sig["rnd"], m))])
    for t, y in enumerate(sig["path"]):
        x = G(b"node", name, t, leaf >> t + 1, *((y, x) if leaf >> t & 1 else (x, y)))
    return x == root


def forge(name, root, leaf, seen, m):
    """A signature on m from the signed pairs (message, signature) of one leaf, within TRIES calls."""
    low = [min((digits(name, root, leaf, g["rnd"], x)[i], g["x"][i]) for x, g in seen) for i in range(DIGITS + 2)]
    for t in range(TRIES):
        rnd = G(b"try", t)
        d = digits(name, root, leaf, rnd, m)
        if all(a >= b for a, (b, _) in zip(d, low)):
            return dict(seen[0][1], leaf=leaf, rnd=rnd, x=[chain(name, leaf, i, low[i][1], low[i][0], d[i]) for i in range(DIGITS + 2)])


class Shape:
    """What a party forms from file and task."""

    def __init__(p, file, task, form=None):
        p.form, p.f, p.k, p.H, p.S, p.B = form or file["form"], file["f"], file["k"], tuple(task["H"]), tuple(task["S"]), task["B"]
        p.d, p.n = p.f + p.k - 1, len(p.H)
        p.w, p.Dw = (p.n - 2 * p.f, p.n - 1 - p.f) if "wide" in p.form else (p.k, p.d)
        p.lam = dict(zip(p.S, lag(p.S, (0,))[0].tolist()))
        p.V, p.first, p.all, p.height = (LEAD,) + p.S, tuple(range(p.k)), tuple(range(p.w)), (3 * p.B - 1).bit_length()
        p.set = [tuple(a % p.w for a in range(g * p.k, g * p.k + p.k)) for g in range(p.B // p.k)]
        p.sets, p.polys = sorted(set(p.set) | {p.first}), (p.B - 1) // p.w + 1
        p.parts = sorted({(a // p.k, a // p.w) for a in range(p.B)})
        p.slots = {x: tuple(a % p.w for a in range(p.B) if (a // p.k, a // p.w) == x) for x in p.parts}

    def ok(p): return rising(p.H) and rising(p.S) and len(p.S) == p.f + 1 and set(p.S) <= set(p.H) and p.n >= 2 * p.d + 1 and p.B % p.k == 0 < p.B


class World(Net):
    """Set-up by a dealer, and the engine: random sharings, covers, coins and the circuit's rows are ideal."""

    def setup(n, N, f, k, form, NH=None, bad=()):
        n.box, xs = n.rng.bytes(32), tuple(range(1, N + 1))
        n.s = vals(n.box, (L, NI), "s")
        S = move((0,) + tuple(range(1000, 1000 + f)), xs, np.concatenate([n.s[None], vals(n.box, (f, L, NI), "top")]))
        F = {j: share(n.box, ("F", j), xs, f + k - 1, slots=range(k), v=packed(S[j - 1], k)) for j in xs}
        F2 = {j: share(n.box, ("F2", j), xs, NH - 1 - f, slots=range(NH - 2 * f), v=np.stack([S[j - 1]] * (NH - 2 * f))) for j in xs} if "wide" in form else {}
        salt, keys = {(j, h): n.rng.bytes(32) for j in xs for h in xs}, {j: n.pair("sig") for j in xs + (LEAD,)}
        pair = {(i, j): n.rng.bytes(32) for i in xs for j in xs if i < j}
        n.file = dict(form=form, N=N, f=f, k=k, NH=NH, vk={j: keys[j][1] for j in keys}, leaf={(j, h): H(F[j][h - 1], salt[j, h]) for j, h in salt},
                      leaf2={(j, h): H(F2[j][h - 1], salt[j, h], 2) for j, h in salt if F2})
        n.rec = {j: dict(me=j, sk=keys[j][0], file=n.file, S=S[j - 1], F=F[j], F2=F2.get(j), col={i: F[i][j - 1] for i in xs}, col2={i: F2[i][j - 1] for i in F2},
                         salt={i: salt[i, j] for i in xs}, pair={i: pair[min(i, j), max(i, j)] for i in xs if i != j}) for j in xs}
        n.rec[LEAD], n.bad, n.released = dict(me=LEAD, sk=keys[LEAD][0], file=n.file), set(bad), []
        return n

    def random(n, bid, xs, me, deg, shape, *label): return share(n.box, (bid, label, deg), xs, deg, shape)[xs.index(me)]
    def cover(n, bid, xs, me, zero, shape, *label): return share(n.box, (bid, "cover", label, zero), xs, len(xs) - 1, slots=zero, v=np.zeros((len(zero),) + shape, np.int64))[xs.index(me)]
    def coin(n, bid, name): return flow(32, n.box, bid, "coin", name)
    def true(n, bid, a, att): return vals(n.box, (ROWS[a],), bid, "row", a, att) % (16 ** 5 if a == 1 else Q)
    def row(n, bid, p, me, a, g): return share(n.box, (bid, "X", a, g), p.H, p.d, slots=p.set[g], v=np.stack([n.true(bid, a, g * p.k + i) for i in range(p.k)]))[p.H.index(me)]
    def psi(n, bid, att, c): return (n.true(bid, 2, att) + 8 * (c * n.s % Q).reshape(-1)) % Q
    def passes(n, bid, att, M): return public_test(n.psi(bid, att, challenge(M, n.true(bid, 1, att))), n.true(bid, 3, att))

    def verify(n, bid, att, M, c, z):
        """An ideal verifier: only the true response of an attempt that passes is a signature."""
        return (c == challenge(M, n.true(bid, 1, att))).all() and n.passes(bid, att, M) and bool((z == respond(n.psi(bid, att, c), n.true(bid, 4, att))).all())

    def is_key(n, shares):
        """True if these shares, by holder, give the key."""
        return all(x is not None for x in shares.values()) and bool((move(tuple(shares), (0,), np.stack([np.reshape(x, (L, NI)) for x in shares.values()]))[0] == n.s).all())


def challenge(M, row1): return vals(H(M, row1 % Q), (NI,), "c") % (Q - 1) + 1
def public_test(psi, x3): return (int(psi[0]) + int(x3[0])) % Q < Q // 2
def respond(psi, m): return (psi[:ROWS[4]] - m) % Q
