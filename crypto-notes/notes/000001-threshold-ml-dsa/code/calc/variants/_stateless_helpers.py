"""Values, labels and ideal parts for a toy of stateless helpers.

A vector has l polynomials for the response and then k for the low part. FULL is ML-DSA-65. SMALL keeps q and the steps, with polynomials of 8 values, narrower windows and no hints.
A field of a label that has a rule in LABELS is left out while this rule is dropped.
"""
import ast
from functools import lru_cache
from itertools import combinations, permutations

import _fips204 as FI
from _inputs_kit import *

Q, G, G1, G2, FOUR, VERSIONS = 8380417, 523776, 1 << 19, 261888, (0, 1, 2, 3), (1, 2)


class Size:
    def __init__(z, n, k, l, tau, rows, trows, low, high, omega, span):
        z.n, z.k, z.l, z.tau, z.rows, z.trows, z.low, z.high, z.omega, z.span = n, k, l, tau, rows, trows, low, high, omega, span
        z.hi, z.w, z.beta, z.top, z.bottom = l * n, (k + l) * n, 4 * tau, tuple(range(l)), tuple(range(l, l + k))

    def at(z, ps): return np.concatenate([np.arange(p * z.n, (p + 1) * z.n) for p in ps])


FULL, SMALL = Size(256, 6, 5, 49, 12, 9, 3728, (1696, 1632), 55, 4), Size(8, 2, 2, 6, 2, 2, 125000, (134000, 134000), 0, 6)
LABELS = {("nonce", "kd"): "pieces kd", ("attempt", "kd"): "pieces kd", ("kappa", "kd"): "kappa kd", ("kappa", "i"): "kappa i", ("mackey", "j"): "mac j",
          ("sigma", "c"): "stream c", ("sigma", "mu"): "stream item", ("sigma", "item"): "stream item",
          ("mask", "mu"): "mask mu", ("mask", "item"): "mask item", ("mask", "c"): "mask c", ("mask", "S"): "mask set", ("mask", "roles"): "mask roles",
          ("pad", "mu"): "pad mu", ("pad", "a"): "pad attempt", ("pad", "c"): "pad c", ("pad", "S"): "pad set", ("pad", "p"): "pad p", ("pad", "W"): "pad W",
          ("r", "V"): "r view", ("r", "entry"): "r entry", ("approve", "kind"): "kind", ("approve", "kd"): "approval kd", ("approve", "list"): "approval list", ("hash", "sender"): "sender", ("seal", "kd"): "item pad",
          ("product", "kd"): "product view", ("size", "hashes"): "size view", ("split", "l"): "owner pad"}


@lru_cache(maxsize=6000)
def _draw(seed, count, mod):
    v = (np.frombuffer(hashlib.shake_256(seed).digest(8 * count), "<u8") % mod).astype(np.int64)
    v.flags.writeable = False
    return v


def draw(key, count, mod, label): return _draw(flow(32, "F", key, label), count, mod)
def inv(x): return pow(int(x) % Q, -1, Q)
def neg(c): return np.stack([np.concatenate([-c[len(c) - j:], c[:len(c) - j]]) for j in range(len(c))])      # row j is X^j times c
def times(c, x): return (x.reshape(-1, len(c)) @ neg(c) % Q).reshape(-1)
def pack(*vs): return b"".join(np.asarray(v, "<u4").reshape(-1, 1).view(np.uint8)[:, :3].tobytes() for v in vs)
def index(X, b): return (X << b) // Q
def ranged(v, count): return isinstance(v, np.ndarray) and v.shape == (count,) and bool(((0 <= v) & (v < Q)).all())


def unpack(data, count):
    if len(data) != 3 * count:
        raise Refused("form")
    v = np.frombuffer(data, np.uint8).reshape(-1, 3).astype(np.int64) @ np.array([1, 256, 65536])
    if (v >= Q).any():
        raise Refused("form")
    return v


def weights(S):
    """Lagrange weights at 0, as a careless program forms them on any list."""
    out = []
    for i in S:
        w = 1
        for j in S:
            w = w * j * pow((j - i) % Q, Q - 2, Q) % Q if j != i else w
        out.append((i, w))
    return tuple(out)


@lru_cache(maxsize=8)
def matrix(z, rho):
    a = FI.intt(FI.expand_a(rho)) if z is FULL else draw(rho, z.k * z.l * z.n, Q, "A").reshape(z.k, z.l, z.n)
    return np.block([[neg(a[r, s]).T % Q for s in range(z.l)] for r in range(z.k)])


@lru_cache(maxsize=4000)
def ball(z, ct):
    s = hashlib.shake_256(ct).digest(1032)
    signs, st, c = int.from_bytes(s[:8], "little"), iter(s[8:]), np.zeros(z.n, np.int64)
    for i in range(z.n - z.tau, z.n):
        j = next(b & z.n - 1 for b in st if b & z.n - 1 <= i)
        c[i], c[j], signs = c[j], 1 - 2 * (signs & 1), signs >> 1
    return c


class World(Net):
    """The net, with the size, the ideal computations and a record of link pads."""

    def __init__(n, seed=0, drop=(), z=SMALL, public=False):
        super().__init__(seed, drop)
        n.z, n.public, n.box, n.pads, n.once, n.J, n.slip = z, public, {}, {}, {}, None, 0      # slip is the error of the cheater in the first product of a proof of blame

    def has(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def lab(n, name, **f): return (name, [(k, v) for k, v in f.items() if (name, k) not in LABELS or n.has(LABELS[name, k])])
    def twice(n): return any(len(v) > 1 for v in n.pads.values())

    def put(n, name, who, parts): n.box.setdefault(name, {}).setdefault(who, {})[H(parts)] = parts

    def joined(n, name, who, parts, among=FOUR):
        """An ideal computation with proofs: it runs once two others have put parts that agree with these and with each other."""
        agree = lambda x, y: all(H(x[k]) == H(y[k]) for k in x.keys() & y.keys())
        got = n.box.get(name, {})
        for a, b in combinations([x for x in among if x != who], 2):
            for x in got.get(a, {}).values():
                for y in got.get(b, {}).values() if agree(parts, x) else ():
                    if agree(parts, y) and agree(x, y):
                        return {**x, **y, **parts}
        raise Refused("ideal check")

    def seeds(n, name):
        """Part A of key generation for a purpose, and the values that part B opens."""
        if name not in n.once:
            s, rho, o = n.rng.integers(-4, 5, n.z.w), n.rng.bytes(32), {j: n.rng.bytes(32) for j in FOUR}
            n.once[name] = dict(o=o, s=s, rho=rho, t=(matrix(n.z, rho) @ (s[:n.z.hi] % Q) + s[n.z.hi:]) % Q, gap=(s[:n.z.hi] - sum(draw(k, n.z.hi, Q, "key") for k in o.values())) % Q, list=n.rng.bytes(32))
        return n.once[name]


def mu_of(tr, message): return hashlib.shake_256(tr + b"\0\0" + message).digest(64)
def rot(z, v): return np.concatenate([neg(p) % Q for p in v.reshape(-1, z.n)], 1)      # row k is X^k times v
def at_point(pieces, h): return sum((j - h) * inv(j + 1) % Q * v % Q for j, v in pieces.items()) % Q      # the point at h + 1 of the sharing of degree 1 that the pieces give
def digest(d): return H("kd", d["version"], d["rho"], d["t"], d["T"], d["N"], d["four"], d["h"])
def describe(p, rho, t, run): return dict(rho=rho, t=t, T=p["T"], N=p["N"], version=p["version"], four=H("four", p["helpers"], p["seeds"]), h=H("list", p["keys"], run))


class Group:
    """The values that a party forms from a description, under its present version."""

    def __init__(c, n, d, ver, kd=None):
        if set(d) != {"rho", "t", "T", "N", "version", "four", "h"} or not ranged(d["t"], n.z.k * n.z.n) or len(d["rho"]) != 32:
            raise Refused("form")
        c.n, c.z, c.d, c.ver, c.kd, c.T, c.N, c.t, c.A = n, n.z, d, ver, kd or digest(d), d["T"], d["N"], d["t"], matrix(n.z, d["rho"])
        c.old = d["version"] if n.has("lasting version") else ver
        c.t1, c.t0 = FI.power2round(c.t)
        c.pk = FI.pk_encode(d["rho"], c.t1)
        c.base, c.memo, c.tr = c.pk if n.public else c.kd, {}, hashlib.shake_256(c.pk).digest(64)

    def mu(c, message): return mu_of(c.tr, message)
    def x(c, s1, first=True): return np.concatenate([8 * s1, -16 * (first * c.t - c.A @ s1 % Q)]) % Q
    def nonce(c, k, mu, nu): return draw(k, c.z.hi, 8 * Q, c.n.lab("nonce", kd=c.base, ver=c.ver, mu=mu, nu=nu))
    def shift(c, g): return (16 * (c.A @ (-(2 * G * g + G) % Q) % Q) + 8 * G) % (16 * Q)
    def chi(c, k): return draw(k, c.z.rows * c.z.w, Q, ("chi", c.kd, c.old)).reshape(c.z.rows, -1)
    def kappa(c, k, i): return flow(32, k, c.n.lab("kappa", kd=c.kd, ver=c.old, i=i))
    def K(c, k, i): return draw(k, c.z.n * c.z.rows, Q, ("K", c.kd, c.old, i)).reshape(c.z.n, -1)

    def mackey(c, kappa, j):
        """The MAC key of a signer for helper j, from the keys kappa of the seeds that j holds."""
        return functools.reduce(xor, (flow(32, k, c.n.lab("mackey", kd=c.kd, ver=c.old, j=j)) for l, k in kappa.items() if l != j and (c.n.has("mac three") or l == (j + 1) % 4)))

    def approval(c, key, kind, m, i, j): return flow(32, key, c.n.lab("approve", kind=kind, kd=c.kd, ver=c.ver, m=m, i=i, j=j))
    def tagkey(c, k, W): return draw(k, c.z.trows * c.z.w, Q, ("tagkey", c.kd, c.old, W)).reshape(-1, c.z.trows, c.z.n)
    def padlab(c, at, S, p, P, W): return c.n.lab("pad", kd=c.kd, ver=c.ver, mu=at[1], nu=at[2][0], a=at[2][1], c=at[3], S=S, p=p, P=P, W=W)
    def pad(c, k, *a): return draw(k, c.z.trows, Q, c.padlab(*a))
    def masklab(c, at, S, roles): return c.n.lab("mask", kd=c.kd, ver=c.ver, kind=at[0], mu=at[1], item=at[2], c=at[3], S=S, roles=roles)
    def mask(c, k, *a): return draw(k, c.z.rows, Q, c.masklab(*a))
    def fact(c, key, mu, fact, *names): return flow(32, key, "fact", c.kd, c.ver, mu, fact, names)
    def factor(c, at): return ball(c.z, at[3]) if at[0] == "sign" else np.eye(1, c.z.n, dtype=np.int64)[0]

    def masks(c, k, mu, it):
        v = draw(k, c.z.w, 252 * 18 * 16, c.n.lab("attempt", kd=c.base, ver=c.ver, mu=mu, item=it))
        return v[:c.z.hi] % 252 - 126, v[c.z.hi:] % 18 - 9, v[c.z.hi:] // 18 % 16

    def commit(c, k, mu, it):
        if (k, mu, it) not in c.memo:
            m, m2, u2 = c.masks(k, mu, it)
            c.memo[k, mu, it] = 16 * ((c.A @ ((c.nonce(k, mu, it[0]) // 8 - m) % Q) + m2) % Q) + u2
        return c.memo[k, mu, it]

    def xi(c, k, mu, it): return np.concatenate([c.nonce(k, mu, it[0]), c.commit(k, mu, it)]) % Q

    def streamlab(c, at): return c.n.lab("sigma", kd=c.kd, ver=c.ver, kind=at[0], task=at[1] if at[0] == "task" else None, mu=at[1], item=at[2], c=at[3])

    def sigma(c, kappa, at):
        """at is ("sign", mu, item, challenge) or ("task", hash of the task, None, None)."""
        return draw(kappa, c.z.w, Q, c.streamlab(at))

    def sums(c, k, W, at):
        """The weighted stream and the weighted pad of tags of one seed, over a list of signers with weights."""
        if (k, W, at) not in c.memo:
            f = c.factor(at)
            c.memo[k, W, at] = (sum((w * c.sigma(c.kappa(k, i), at) % Q for i, w in W), np.zeros(c.z.w, np.int64)) % Q, sum((w * (f @ c.K(k, i) % Q) % Q for i, w in W), np.zeros(c.z.rows, np.int64)) % Q)
        return c.memo[k, W, at]

    def cross(c, sd, roles, W, at):
        _, E1, E2 = roles
        return (c.chi(sd[E1]) @ c.sums(sd[E2], W, at)[0] + c.chi(sd[E2]) @ c.sums(sd[E1], W, at)[0] - c.mask(sd[E1], at, tuple(i for i, _ in W), roles)) % Q

    def half(c, sd, role, roles, W, at, a, tau, d):
        D, E1, E2 = roles
        O = 6 - sum(roles)
        s, K = ({j: c.sums(k, W, at)[x] for j, k in sd.items()} for x in (0, 1))
        so, co = s[D] + s[O], c.chi(sd[D]) + c.chi(sd[O])
        if role == 1:
            return (tau - K[E2] - K[D] - K[O] - (c.chi(sd[E2]) + co) % Q @ ((a - s[E2] - so) % Q) + d) % Q
        return (K[E1] + c.chi(sd[E1]) @ ((a - s[E1] - so) % Q) - co % Q @ s[E1] - c.mask(sd[E1], at, tuple(i for i, _ in W), roles)) % Q

    def low(c, ps, w1, ct):
        """The first polynomial that fails (T1), "hints" if (T2) fails, or None."""
        for p, v in zip(c.z.bottom, ps.reshape(-1, c.z.n)):
            if v.min() < c.z.low or v.max() >= Q - c.z.low:
                return p
        Y, u = ps + w1 - 8 * G, FI.centre(times(ball(c.z, ct), c.t0 % Q))
        return "hints" if (((Y + 576) // 16 + u > G2) | (-((572 - Y) // 16) + u <= -G2)).sum() > c.z.omega else None

    def high(c, ps, among=None):
        return next((p for p, v in zip(among or c.z.top, ps.reshape(-1, c.z.n)) if v.min() < c.z.high[0] or v.max() >= Q - c.z.high[1]), None)

    def hints(c, ct, z, w1): return (FI.high_bits((c.A @ (z % Q) - times(ball(c.z, ct), (c.t1 << 13) % Q)) % Q) != w1).astype(np.int64)

    def verify(c, mu, sig):
        ct, z, h = sig
        r = (c.A @ (z % Q) - times(ball(c.z, ct), (c.t1 << 13) % Q)) % Q
        r1 = FI.high_bits(r)
        r0 = FI.centre(r - r1 * 2 * G2)
        return np.abs(z).max() < G1 - c.z.beta and h.sum() <= c.z.omega and FI.challenge(mu, (r1 + h * np.where(r0 > 0, 1, -1)) % 16) == ct

    def clear(c, sd, x, mu):
        """sig(mu), from all four seeds and the key."""
        for nu in range(1024):
            X = [c.nonce(k, mu, nu) for k in sd]
            g = (sum(index(v, 17) for v in X) + 1 >> 17) % 8
            sh = c.shift(g)
            for a in range(1024):
                w1 = (index(sh, 15) + sum(index(c.commit(k, mu, (nu, a)), 15) for k in sd) + 2 >> 15) % 16
                ct = FI.challenge(mu, w1)
                ps = (sum(c.xi(k, mu, (nu, a)) for k in sd) + times(ball(c.z, ct), x)) % Q
                if c.low((ps[c.z.hi:] + sh) % Q, w1, ct) is None:
                    break
            if c.high(ps[:c.z.hi]) is None:
                z = (ps[:c.z.hi] + g - sum(v % 8 for v in X)) // 8 - G - sum(c.masks(k, mu, (nu, a))[0] for k in sd)
                return ct, z, c.hints(ct, z, w1)


def same(s, t): return s is not None and t is not None and H(s) == H(t)


def stock(c, message, sig):
    from cryptography.hazmat.primitives.asymmetric import mldsa
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(c.pk).verify(FI.sig_encode(sig[0], sig[1], sig[2].reshape(6, 256)), message)
        return True
    except Exception:
        return False


class System:
    """Linear equations modulo q over named blocks of unknowns."""

    def __init__(s): s.at, s.size, s.rows = {}, 0, []

    def block(s, name, count):
        if name not in s.at:
            s.at[name], s.size = s.size, s.size + count
        return s.at[name]

    def add(s, terms, value):
        """terms holds pairs (name, matrix). The sum of matrix times block equals value."""
        s.rows.append(([(s.block(name, M.shape[1]), M) for name, M in terms], np.asarray(value)))

    def solve(s, name, M):
        """M times the block, or None if the equations do not fix it."""
        if name not in s.at:
            return None
        R, r = np.zeros((sum(len(v) for _, v in s.rows) + len(M), s.size + 1), np.int64), 0
        for terms, v in s.rows:
            for at, B in terms:
                R[r:r + len(v), at:at + B.shape[1]] = (R[r:r + len(v), at:at + B.shape[1]] + B) % Q
            R[r:r + len(v), -1], r = v % Q, r + len(v)
        R[r:, s.at[name]:s.at[name] + M.shape[1]], top = M % Q, 0
        for col in range(s.size):
            hit = np.flatnonzero(R[top:r, col])
            if len(hit):
                R[[top, top + hit[0]]] = R[[top + hit[0], top]]
                R[top] = R[top] * inv(R[top, col]) % Q
                below = top + 1 + np.flatnonzero(R[top + 1:, col])
                R[below] = (R[below] - R[below, col:col + 1] * R[top]) % Q
                top += 1
        return None if R[r:, :-1].any() else -R[r:, -1] % Q
