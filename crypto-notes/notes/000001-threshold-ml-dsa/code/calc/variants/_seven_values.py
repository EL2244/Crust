"""Fields, groups, adders and the signature in the clear for stateless_seven_inputs.py (proofs/stateless-seven.md).

Bits are shared over GF(16), and GF(2^16) stands for the field of the proofs. FULL is ML-DSA-65. SMALL keeps q and the steps, with four polynomials
of 8 values, wider margins, 4 attempts per nonce and short lists. A field of a label or string that has a rule is left out while this rule is dropped.
"""
from functools import lru_cache
from itertools import combinations

import _fips204 as FI
from _inputs_kit import *

Q, G, G1, G2, ORDER, KBITS = 8380417, 523776, 1 << 19, 261888, 2**61 - 1, 34
EXP, LOG = np.zeros(131072, np.int64), np.zeros(65536, np.int64)
_x = 1
for _i in range(65535):
    EXP[_i] = EXP[_i + 65535] = _x
    LOG[_x] = _i
    _x = _x << 1 ^ (0x1100B if _x >> 15 else 0)


def kmul(a, b):
    a, b = np.asarray(a), np.asarray(b)
    return np.where((a == 0) | (b == 0), 0, EXP[LOG[a] + LOG[b]])


def code(x):
    t = type(x)
    if t is np.ndarray:
        return x.shape, hashlib.blake2b(x.tobytes(), digest_size=32).digest()
    if t is dict:
        return sorted(((code(k), code(v)) for k, v in x.items()), key=repr)
    return [code(y) for y in x] if t is tuple or t is list else int(x) if isinstance(x, np.integer) else x


def H(*x): return hashlib.blake2b(repr(code(x)).encode(), digest_size=32).digest()
def kinv(a): return EXP[65535 - LOG[a]]
def total(x, axis=0): return np.bitwise_xor.reduce(np.asarray(x), axis=axis)


EMB = np.array([total([EXP[4369 * e] * (v >> e & 1) for e in range(4)]) for v in range(16)])      # bit 0 of a nibble is its part on the element 1
MUL = np.array([[list(EMB).index(kmul(a, b)) for b in EMB] for a in EMB], np.uint8)
INV = [0] + [list(MUL[a]).index(1) for a in range(1, 16)]
KNOWERS = {7: (7, 11, 13, 14, 112), 10: tuple(1023 ^ u for u in (246, 748, 715, 483, 559, 343, 795, 888, 924, 437))}
MARGINS = {7: (133, 133, 736, 1135), 10: (266, 330, 1456, 2250)}


@lru_cache(maxsize=None)
def weight(zeros, x, one=0):
    """Values at x, in GF(16) and modulo q, of the polynomials of least degree that are 1 at the point one and 0 at the points of these parties."""
    b, r = 1, 1
    for u in zeros:
        b, r = MUL[b, MUL[x ^ u + 1, INV[one ^ u + 1]]], r * (x - u - 1) * pow(one - u - 1, -1, Q) % Q
    return int(b), r


def at(points, x):
    """The value at x of the polynomials through {party: (nibbles, elements of K, residues)}."""
    b, k, r = 0, 0, 0
    for l, (u, v, w) in points.items():
        s, t = weight(tuple(m for m in points if m != l), x, l + 1)
        b, k, r = b ^ MUL[s, u], k ^ kmul(EMB[s], v), (r + t * w) % Q
    return b, k, r


def vec(b=(), k=(), r=()): return np.asarray(b, np.uint8).ravel(), np.asarray(k, np.int64).ravel(), np.asarray(r, np.int64).ravel()
def equal(x, y): return all(np.array_equal(a, b) for a, b in zip(x, y))
def like(x, y): return type(x) is tuple and len(x) == 3 and all(isinstance(a, np.ndarray) and a.shape == b.shape and a.dtype == b.dtype and bool(((0 <= a) & (a < t)).all()) for a, b, t in zip(x, y, (16, 65536, Q)))
def fits(points, f): return (lambda first: all(equal(at(first, l + 1), v) for l, v in points.items() if l not in first))(dict(list(points.items())[:f + 1]))
def number(bits): return sum(b.astype(np.int64) << e for e, b in enumerate(bits))
def places(x, n): return (x[None] >> np.arange(n)[:, None] & 1).astype(np.uint8)
def preimage(x): return np.minimum(x + x // 1023, 2**23 - 1)
def neg(c): return np.stack([np.concatenate([-c[len(c) - j:], c[:len(c) - j]]) for j in range(len(c))])
def times(c, x): return (x.reshape(-1, len(c)) @ neg(c) % Q).reshape(-1)


@lru_cache(maxsize=40000)
def raw(seed, label, size): return np.frombuffer(hashlib.shake_256(seed + label).digest(size), np.uint8)
def bits(seed, label, n): return np.unpackbits(raw(seed, label, -(-n // 8)))[:n]
def nibs(seed, label, n): return (lambda x: np.concatenate([x & 15, x >> 4])[:n])(raw(seed, label, -(-n // 2)))
def elems(seed, label, n): return raw(seed, label, 2 * n).view("<u2").astype(np.int64)
def resid(seed, label, n): return (raw(seed, label, 8 * n).view("<u8") % Q).astype(np.int64)


class Size:
    def __init__(z, n, k, l, tau, low, high, omega, tries, span, wide, most, rows):
        z.n, z.k, z.l, z.tau, z.low, z.high, z.omega, z.tries, z.span, z.wide, z.most, z.rows = n, k, l, tau, low, high, omega, tries, span, wide, most, rows
        z.nl, z.nk, z.beta = l * n, k * n, 4 * tau


FULL, SMALL = Size(256, 6, 5, 49, 0, 0, 55, 1024, 16, 4, 8, 9), Size(8, 2, 2, 6, 200000, 130000, 2, 4, 3, 2, 3, 2)


@lru_cache(maxsize=8)
def matrix(z, rho):
    a = FI.intt(FI.expand_a(rho)) if z is FULL else resid(rho, b"A", z.k * z.l * z.n).reshape(z.k, z.l, z.n)
    return np.block([[neg(a[r, s]).T % Q for s in range(z.l)] for r in range(z.k)])


@lru_cache(maxsize=4000)
def ball(z, ct):
    s = hashlib.shake_256(ct).digest(1032)
    signs, st, c = int.from_bytes(s[:8], "little"), iter(s[8:]), np.zeros(z.n, np.int64)
    for i in range(z.n - z.tau, z.n):
        j = next(b & z.n - 1 for b in st if b & z.n - 1 <= i)
        c[i], c[j], signs = c[j], 1 - 2 * (signs & 1), signs >> 1
    return c


class Adder:
    """Adds n rows of w bits and n // 2, and shows the places from b on. plan gives x, y, a linear part and marks for one round, and absorb takes its new wires.
    The forms ripple, tree and turned (a tree with its first round in the other order) give the same sum. The form short drops the low places."""

    def __init__(a, w, b, n, form):
        a.w, a.b, a.n, a.form, a.shape = w, b, n, form, []
        st = a.start([np.zeros((w, 1), np.uint8)] * n)
        while st:
            x, _, _, product, shown = a.plan(st)
            a.shape.append((np.array(product), shown))
            st = a.absorb(st, x)

    def start(a, rows): return a.settle(dict(rows=list(rows), ones=a.n // 2))

    def settle(a, st):
        if len(st["rows"]) > 2:
            return st
        x, y = st["rows"]
        return dict(x=x, y=y, stage=0) if a.form in ("tree", "turned") else dict(x=x, y=y, k=13 * (a.form == "short"), c=x[0] * 0)

    def plan(a, st):
        gates, shows = [], []      # (x, y), and (x, y or None, linear part, place)
        if "rows" in st:
            r = st["rows"]
            gates = [(p ^ t, q ^ t) for i in range(0, len(r) - 2, 3) for p, q, t in zip(r[i][:-1], r[i + 1][:-1], r[i + 2][:-1])]
        elif "k" in st:
            x, y, k, c = st["x"], st["y"], st["k"], st["c"]
            gates = [(x[k] ^ c, y[k] ^ c)] if k < a.w - 1 else []
            shows = [(c, None, x[k] ^ y[k] ^ c, k - a.b)] if k >= a.b else []
        elif st["stage"] == 0:
            gates = list(zip(st["x"][:-1], st["y"][:-1]))[::-1 if a.form == "turned" else 1]
        elif len(st["low"]) > 1 or len(st["top"]) < a.w - a.b - 1:
            low, top = st["low"], st["top"]
            gates = [(low[i + 1][1], low[i][s]) for i in range(0, len(low) - 1, 2) for s in (0, 1)[:1 + (i > 0)]]
            gates += [(st["p"][a.b + len(top)], top[-1][s]) for s in (0, 1)] if len(top) < a.w - a.b - 1 else []
        else:
            c, p = st["low"][0][0], st["p"]
            shows = [(c, None, p[a.b] ^ c, 0)] + [(P, c, p[a.b + 1 + i] ^ g, i + 1) for i, (g, P) in enumerate(st["top"])]
        zero = (gates or shows)[0][0] * 0
        rows = [(x, y, zero, True, None) for x, y in gates] + [(x, zero if y is None else y, u, y is not None, s) for x, y, u, s in shows]
        return *(np.array([r[i] for r in rows]) for i in range(3)), [r[3] for r in rows], [r[4] for r in rows]

    def absorb(a, st, new):
        if "rows" in st:
            r, out, ones = st["rows"], [], st["ones"]
            for i in range(0, len(r) - 2, 3):
                carry = new[i // 3 * (a.w - 1):(i // 3 + 1) * (a.w - 1)] ^ r[i + 2][:-1]
                out, ones = out + [r[i] ^ r[i + 1] ^ r[i + 2], np.vstack([carry[:1] * 0 + (ones > 0), carry])], ones - 1
            return a.settle(dict(rows=out + r[len(r) - len(r) % 3:], ones=ones))
        if "k" in st:
            return st | dict(k=st["k"] + 1, c=st["c"] ^ new[0]) if st["k"] < a.w - 1 else None
        if st["stage"] == 0:
            p, new = st["x"] ^ st["y"], new[::-1 if a.form == "turned" else 1]
            return dict(stage=1, p=p, g=new, low=list(zip(new[:a.b], p)), top=[(new[a.b], p[a.b])])
        low, top, it = st["low"], st["top"], iter(new)
        if len(low) == 1 and len(top) == a.w - a.b - 1:
            return None
        joined = [(low[i + 1][0] ^ next(it), next(it) if i else None) for i in range(0, len(low) - 1, 2)] + low[len(low) - len(low) % 2:]
        return st | dict(low=joined, top=top + [(st["g"][a.b + len(top)] ^ next(it), next(it))] if len(top) < a.w - a.b - 1 else top)


@lru_cache(maxsize=None)
def adder(kind, n, form): return Adder(*((20, 17) if kind == "nonces" else (19, 15)), n, form)


class World(Net):
    """The net, a dealt key and the rules of one version."""

    def __init__(w, seed=0, drop=(), z=SMALL, N=7, knowers=None, wide=False):
        super().__init__(seed, drop)
        w.z, w.N, w.f, w.memo, w.forms_, w.wide, w.told = z, N, N // 3, {}, ("ripple", "tree", "turned"), wide, set()
        w.knowers = knowers or [tuple(i for i in range(N) if m >> i & 1) for m in KNOWERS[N]]
        w.n, w.sets, key = len(w.knowers), list(combinations(range(N), w.f)), np.random.default_rng(1000 + seed % 3)
        w.seed, w.pairs = {U: key.bytes(32) for U in w.sets}, {p: key.bytes(32) for p in combinations(range(N), 2)}
        w.cookies, w.ids, w.rho = [key.bytes(32) for _ in range(N)], [w.pair("sig") for _ in range(N)], key.bytes(32)
        w.A, w.s1, w.s2 = matrix(z, w.rho), key.integers(-4, 5, z.nl), key.integers(-4, 5, z.nk)
        w.t, more = (w.A @ (w.s1 % Q) + w.s2) % Q, key.integers(0, Q, (w.f, z.nl))
        w.share = [(w.s1 + sum(c * pow(i + 1, e + 1, Q) % Q for e, c in enumerate(more))) % Q for i in range(N)]
        w.t1, w.t0 = FI.power2round(w.t)
        w.pk = FI.pk_encode(w.rho, w.t1)
        w.kd = H("kd", w.pk, w.t, N, [v for _, v in w.ids], w.opt("the tag hashes the rules", (w.knowers, wide, w.forms_, MARGINS[N], vars(z))))      # kd and the tag of the version, which enter each label together

    def has(w, rule):
        w.met.add(rule)
        return rule not in w.drop

    def opt(w, rule, x): return x if w.has(rule) else None
    def lab(w, *x): return H(w.kd, x)
    def mu(w, msg): return FI.message_rep(w.pk, msg)
    def shift(w, mu, nu): return int.from_bytes(w.lab("shift", mu, nu), "big") % w.N

    def groups(w, s):
        """Knowers and sets of each group under the shift s."""
        if ("groups", s) not in w.memo:
            ks = [tuple(sorted((i + s) % w.N for i in K)) for K in w.knowers]
            w.memo["groups", s] = [(K, tuple(U for U in w.sets if j == next((t for t, L in enumerate(ks) if not set(U) & set(L)), None))) for j, K in enumerate(ks)]
        return w.memo["groups", s]

    def layout(w, wide):
        """Counts of bits of an attempt: u', the upper part of m, the bit of m', and each half of the pool. Then the number of trits."""
        n = 2 * w.z.nl + (3 if wide else 2) * w.z.nk
        return 4 * w.z.nk, (5 if w.N == 7 else 4) * w.z.nl, w.z.nk, 3 * n // 2 + 64, n

    def label(w, mu, item): return w.lab("values", mu, item)

    def cover(w, mu, item):
        """The label of the masks of entries."""
        nu, a = item if type(item) is tuple else (item, None)
        if not w.has("masks of entries have a kind"):
            return w.label(mu, item)
        return w.lab("enter", w.opt("masks of entries name mu", mu), w.opt("masks of entries name the nonce", nu), a is None or w.opt("masks of entries name the attempt", a))

    def masks(w, upper, low, first, second, flags, wide):
        """m and m' from bits, where the flags say which pairs are skipped."""
        z, n = w.z, w.layout(wide)[4]
        t = np.zeros(n, np.int64)
        kept = (first.astype(np.int64) - second)[flags == 0][:n]
        t[:len(kept)] = kept
        u, (c, off) = upper.reshape(-1, z.nl), ((54, 95) if w.N == 7 else (22, 43))
        a, b = t[:2 * z.nl].reshape(2, -1), t[2 * z.nl:].reshape(-1, z.nk)
        return a[0] + 3 * a[1] + 9 * number(u[:-1]) + c * u[-1].astype(np.int64) - off, b[0] + 3 * b[1] + (9 * b[2] if wide else 9 * low.astype(np.int64) - 5)

    def offset(w, j, g): return 0 if j else 16 * (w.A @ (-(2 * G * g + G) % Q) % Q) + 8 * G

    def low_test(w, ps, w1, ct, wide=False):
        m, (a, b) = MARGINS[w.N][2 + wide] + 16 * w.z.beta + w.z.low, ((208, 223) if wide else (144, 143))
        Y, u = ps + w1 - 8 * G, FI.centre(times(ball(w.z, ct), w.t0 % Q))
        return bool(ps.min() >= m and ps.max() < Q - m and (((Y + a * w.n) // 16 + u > G2) | (-((b * w.n - Y) // 16) + u <= -G2)).sum() <= w.z.omega)

    def high_test(w, ps): return bool(ps.min() >= MARGINS[w.N][0] + 8 * w.z.beta + w.z.high and ps.max() < Q - MARGINS[w.N][1] - 8 * w.z.beta - w.z.high)
    def rest(w, ct, z): return (w.A @ (z % Q) - times(ball(w.z, ct), (w.t1 << 13) % Q)) % Q
    def triple(w, ct, w1, ps, g, u, m): return (lambda z: (ct, z, (FI.high_bits(w.rest(ct, z)) != w1).astype(np.int64)))((ps + g - u) // 8 - G - m)

    def verify(w, mu, sig):
        ct, z, h = sig
        r = w.rest(ct, z)
        r1 = FI.high_bits(r)
        return bool(np.abs(z).max() < G1 - w.z.beta and h.sum() <= w.z.omega and FI.challenge(mu, (r1 + h * np.where(FI.centre(r - r1 * 2 * G2) > 0, 1, -1)) % 16) == ct)

    def stock(w, msg, sig):
        from cryptography.hazmat.primitives.asymmetric import mldsa
        try:
            mldsa.MLDSA65PublicKey.from_public_bytes(w.pk).verify(FI.sig_encode(sig[0], sig[1], sig[2].reshape(6, 256)), msg)
            return True
        except Exception:
            return False


class Holder:
    """Points at party i of values from seeds, or the values themselves for i = None. The seed of the set hide is left out."""

    def __init__(h, w, i, hide=None):
        h.w, h.i, h.hide = w, i, hide
        h.seeds = {U: (s, weight(U, 0 if i is None else i + 1)) for U, s in w.seed.items() if i not in U and U != hide}

    def on(h, Us): return [v for U, v in h.seeds.items() if Us is None or U in Us]
    def bits(h, Us, label, n, draw=bits): return functools.reduce(np.bitwise_xor, (MUL[t][draw(s, label, n)] for s, (t, _) in h.on(Us)), np.zeros(n, np.uint8))
    def elems(h, Us, label, n): return functools.reduce(np.bitwise_xor, (kmul(EMB[t], elems(s, label, n)) for s, (t, _) in h.on(Us)), np.zeros(n, np.int64))
    def resid(h, Us, label, n): return sum((t * resid(s, label + b"q", n) % Q for s, (_, t) in h.on(Us)), np.zeros(n, np.int64)) % Q
    def nonce(h, Us, mu, nu): return h.resid(Us, h.w.label(mu, nu), h.w.z.nl), h.bits(Us, h.w.label(mu, nu), 3 * h.w.z.nl).reshape(3, -1)

    def parts(h, Us, mu, item, wide):
        a, b, c, d, _ = h.w.layout(wide)
        return np.split(h.bits(Us, h.w.label(mu, item), a + b + c + 2 * d), [a, a + b, a + b + c, a + b + c + d])

    def cover(h, Us, mu, item):
        w, n = (19, h.w.z.nk) if type(item) is tuple else (20, h.w.z.nl)
        x = h.bits(Us, h.w.cover(mu, item), w * n).reshape(w, n)
        return (x if h.w.has("masks of entries name the place") else np.repeat(x[:1], w, 0)), h.resid(Us, h.w.cover(mu, item) + b"e", n * (w == 19))

    def value(h, Us, j, mu, item, g=None, wide=False):
        """For a knower: index, residue, F, dither and m of a group."""
        key = ("value", h.hide, Us, j == 0, mu, item, None if g is None or j else g.tobytes(), wide)
        if key not in h.w.memo:
            xi, u = h.nonce(Us, mu, item[0] if type(item) is tuple else item)
            x, d, b, m = xi, number(u), 17, None
            if type(item) is tuple:
                u2, upper, low, first, second = h.parts(Us, mu, item, wide)
                m, m2 = h.w.masks(upper, low, first, second, first & second, wide)
                y = ((xi - d) * pow(8, -1, Q) - m) % Q
                d, b = number(u2.reshape(4, -1)), 15
                x = (16 * ((h.w.A @ y + m2) % Q) + d + h.w.offset(j, g)) % Q
            h.w.memo[key] = (((d - x) % (8 if b == 17 else 16) << b) + (preimage(x) >> 23 - b), x, preimage(x), d, m)
        return h.w.memo[key]

    def entry(h, Us, j, mu, item, g=None, wide=False):
        index, x, *_ = h.value(Us, j, mu, item, g, wide)
        b, r = h.cover(Us, mu, item)
        return places(index, len(b)) ^ b, (x - r) % Q if len(r) else r


def story(w, msg, nonces=None):
    """All values of a message in the clear: for each nonce g, and for each attempt (w1, c, psi', pass of the low part, psi, pass). Last, sig(mu)."""
    h, mu, out = Holder(w, None), w.mu(msg), []
    for nu in range(nonces or 1024):
        gs = w.groups(w.shift(mu, nu))
        v = [h.value(Us, j, mu, nu) for j, (_, Us) in enumerate(gs)]
        g, tries = (sum(x[0] for x in v) + w.n // 2 >> 17) % 8, []
        for a in range(w.z.tries):
            t = [h.value(Us, j, mu, (nu, a), g, w.wide) for j, (_, Us) in enumerate(gs)]
            w1 = (sum(x[0] for x in t) + w.n // 2 >> 15) % 16
            ct = FI.challenge(mu, w1)
            low, high = (sum(x[1] for x in t) - 16 * times(ball(w.z, ct), w.s2 % Q)) % Q, (sum(x[1] for x in v) + 8 * times(ball(w.z, ct), w.s1 % Q)) % Q
            tries.append((w1, ct, low, w.low_test(low, w1, ct, w.wide), high, w.high_test(high), w.triple(ct, w1, high, g, sum(x[3] for x in v), sum(x[4] for x in t))))
            if tries[-1][3] and not nonces:
                break
        out.append((g, tries))
        if not nonces and tries[-1][3] and tries[-1][5]:
            return out, tries[-1][6]
    return out, None
