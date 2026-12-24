"""Arithmetic, constants and streams for sets_frazil_inputs.py (Tables A to D of proofs/other-sets-frazil.md).

A rule that forms(net, rule) reads belongs to the program, which corrupt parties run too. forms is False if the rule is dropped, and the program then takes another value, most often the one that the base prints. The spare at zero and the range of the move go by keeps, so a corrupt holder does not run them.
"""
import hashlib
import os
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations
from math import ceil, comb, exp, lcm, log, log2, prod, sqrt

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _inputs_kit import H, Net, Party, Refused, controls, flow, rising, step, xor
from _sets import Q, Set, centre, intt, ntt, pack, pk_encode, power2round
from _sets_frazil import FILTER, HOEFF, NEAR, PRIME, ROW, SMOOTH
from _sets_frazil_math import DIGITS, LARGE, SMALL, TW, V, cut, frac, lost, mexp, mpf, np, ratios, rows_table, xi
from _sets_pick import Pick

P, RING, alias = PRIME[65], 22, V["alias"]
COLS = {"44/3": ((44, 3), (3,)), "44/2": ((44, 2), (2,)), "87": ((87, 3), (3, 2)), "65": ((65, 3), (3, 2))}
SIZES = {"lean": (192, 4, 64, 24, 9), "spec": (256, 6, 64, 32, 11), "large": (272, 6, 72, 34, 12)}      # bits of K, degree over P, bytes of digests and of hidden strings, degree over q
PAIRS = {(44, "lean"), (44, "spec"), (65, "spec"), (87, "large")}
TAPS, OVER_Q = {192: (15, 11, 5), 256: (10, 5, 2), 272: (9, 6, 2)}, {9: 2, 11: 2, 12: 7}
KEPT = (b"yedoma/claim", b"serac/claim", b"frazil/claim", b"seed-engine/", b"frazil-robust/", b"pingo", b"gyre", b"rime/keygen", b"flurry/", b"nilas")
ROOT, LAM1, LAM2 = 80978481108941, 363092327688176, 328145873761786
ints, ksum = lambda x: [int(v) for v in x], lambda xs: reduce(int.__xor__, xs, 0)
under = lambda x, m: type(x) is int and 0 <= x < m
row_of = lambda x, n, m: type(x) is list and len(x) == n and all(under(y, m) for y in x)
array = lambda x, shape, m: isinstance(x, np.ndarray) and x.shape == shape and 0 <= x.min() and x.max() < m
canon = lambda x: sorted((k, canon(v)) for k, v in x.items()) if isinstance(x, dict) else x


def forms(net, rule):
    net.met.add(rule)
    return rule not in net.drop


def star(x, s):
    y = np.fft.fft(x.reshape(-1, 256) * TW) * np.fft.fft(s.reshape(-1, 256) * TW).conj()
    return np.rint((np.fft.ifft(y.sum(0)) * TW.conj()).real).astype(np.int64)


times = lambda c, s: np.rint((np.fft.ifft(np.fft.fft(c * TW) * np.fft.fft(s.reshape(-1, 256) * TW)) * TW.conj()).real).astype(np.int64).ravel()
times_q = lambda c, v: intt(ntt(c % Q) * ntt(v.reshape(-1, 256)) % Q).ravel()
limbs = lambda x, w, k: [np.array([int(v) >> w * i & 2 ** w - 1 for v in x], np.int64) for i in range(k)]
star_p = lambda x, s: (lambda a, b: sum(star(a[i], b[k]).astype(object) << 13 * (i + k) for i in range(4) for k in range(4)) % P)(limbs(x, 13, 4), limbs(s, 13, 4))


def scaled(x, m, to, coin):
    """floor((to x + coin) / m)."""
    return (np.asarray(x).astype(object) * to + np.asarray(coin).astype(object)) // m


def kmul(a, b, l):
    """A product in GF(2^l)."""
    r, (t, u, v) = 0, TAPS[l]
    if a < 16:
        r = (b if a & 1 else 0) ^ (b << 1 if a & 2 else 0) ^ (b << 2 if a & 4 else 0) ^ (b << 3 if a & 8 else 0)
    else:
        tab = [0, b]
        for i in range(2, 16):
            tab.append(tab[i >> 1] << 1 ^ (b if i & 1 else 0))
        for s in range((a.bit_length() + 3) // 4 * 4 - 4, -4, -4):
            r = r << 4 ^ tab[a >> s & 15]
    for _ in range(2):
        h = r >> l
        r = r & 2 ** l - 1 ^ h ^ h << t ^ h << u ^ h << v
    return r


@lru_cache(None)
def kinv(a, l):
    r = 1
    for _ in range(l - 1):
        a = kmul(a, a, l)
        r = kmul(r, a, l)
    return r


def gmul(a, b, n):
    """Products in GR(2^n, 3), modulo x^3 + x + 1, on the last axis."""
    p = [sum(a[..., i] * b[..., k - i] for i in range(3) if 0 <= k - i < 3) % 2 ** n for k in range(5)]
    return np.stack([p[0] - p[3], p[1] - p[3] - p[4], p[2] - p[4]], -1) % 2 ** n


gpoint = lambda j: np.array([j & 1, j >> 1 & 1, j >> 2])


@lru_cache(None)
def weight(zeros, at, one, m):
    """The value at 'at' of the polynomial with these zeros and the value 1 at 'one'. m is a modulus, ("K", l) or ("G", n)."""
    if type(m) is int:
        return reduce(lambda r, u: r * (at - u) * pow(one - u, -1, m) % m, zeros, 1)
    if m[0] == "K":
        return reduce(lambda r, u: kmul(r, kmul(at ^ u, kinv(one ^ u, m[1]), m[1]), m[1]), zeros, 1)
    r, n = np.array([1, 0, 0]), m[1]
    for u in zeros:
        d, e, inv = (gpoint(one) - gpoint(u)) % 2 ** n, 7 * 8 ** (n - 1) - 1, np.array([1, 0, 0])
        while e:
            inv, d, e = gmul(inv, d, n) if e & 1 else inv, gmul(d, d, n), e >> 1
        r = gmul(r, gmul((gpoint(at) - gpoint(u)) % 2 ** n, inv, n), n)
    return r


lag = lambda j, among, m, at=0: weight(tuple(u for u in among if u != j), at, j, m)


def gstar(x, s, n):
    one = lambda a, b: (star(a & 511, b) + (star(a >> 9, b) % 2 ** n << 9)) % 2 ** n
    p = [sum(one(x[:, i], s[:, k - i]) for i in range(3) if 0 <= k - i < 3) for k in range(5)]
    return np.stack([p[0] - p[3], p[1] - p[3] - p[4], p[2] - p[4]], -1) % 2 ** n


def deal(rng, v, at, who, m):
    """Points of degree one with the values v at 'at'."""
    if type(m) is int:
        r = rng.integers(0, m, len(v)).astype(v.dtype)
        return {j: (v + r * (j - at)) % m for j in who}
    r, n = rng.integers(0, 2 ** m[1], v.shape + (3,)), m[1]
    return {j: (gmul(r, (gpoint(j) - gpoint(at)) % 2 ** n, n) + v[..., None] * np.array([1, 0, 0])) % 2 ** n for j in who}


def fmul(a, b, d):
    """A product in F_q[X] / (X^d - c), where a may be longer than d."""
    r = [0] * (len(a) + d)
    for i, x in enumerate(a):
        for k, y in enumerate(b):
            r[i + k] += int(x) * int(y)
    for i in range(len(r) - 1, d - 1, -1):
        r[i - d] += OVER_Q[d] * r[i]
    return np.array([x % Q for x in r[:d]], np.int64)


def layout(set_, sizes, own=True):
    """First block and stride of each field of an item: each after the last, or as printed for ML-DSA-65."""
    if not own:
        return dict(attempt=dict(mu=(0, 0), r=(320, 0), ru=(384, 0), gamma=(448, 0), gu=(512, 0), K=(576, 26), eta=(576, 2), term=(640, 2)),
                    kit=dict(mask=(0, 0), sigma=(1, 4), delta=(3, 4), xi=(128, 3), blind=(224, 3)), coin=dict(kappa=(0, 2), xi=(4, 6), blind0=(6, 6), blind1=(8, 6)), batch=dict(D=(0, 26)))
    out = {}
    for kind, fields in widths(set_, sizes).items():
        at, out[kind] = 0, {}
        for name, (size, count) in fields.items():
            out[kind][name], at = (at, -(-size // 16)), at + -(-size // 16) * count
    return out


def widths(set_, sizes, N=25, form=0, robust=True):
    """Bytes of one value and the number of values, for each field that the form reads."""
    l, d, _, b, _ = SIZES[sizes]
    e, n, two, three = l // 8, 8 * ceil(8 * b / log2(31)), form != 3, form != 2
    att = dict(mu=(1024 * Set(set_).L, 1), r=(1024, 1), **(dict(ru=(1024, 1), gamma=(1024, 1), gu=(1024, 1), K=(n, N // 2 + 1)) if two else {}), **(dict(eta=(e, N + 1), term=(e, 32 * N + 32)) if robust else {}))
    return dict(attempt=att, kit=dict(mask=(16, 1), sigma=(e, N + 1), delta=(e, N + 1), **(dict(xi=(8 * d, N + 1), blind=(8 * d, N + 1)) if three else {})),
                coin=dict(kappa=(e, 2), xi=(e, N + 1), blind0=(e, N + 1), blind1=(e, N + 1)), batch=dict(D=(n, N + 1)) if two else {})


def disjoint(pro):
    for kind, fields in widths(pro["set"], pro["sizes"], pro["N"], pro["form"], pro["robust"]).items():
        spans = sorted((16 * (a + i * s), 16 * (a + i * s) + size) for name, (size, count) in fields.items() for a, s in [pro["layout"][kind][name]] for i in range(count))
        if any(x[1] > y[0] for x, y in zip(spans, spans[1:])) or spans and spans[-1][1] > 16 * 4352:
            return False
    return True


def profile(col="44/3", form=None, **more):
    """A profile as the caller hands it out, for 3 of 4 beside one."""
    set_, form = more.get("set", COLS[col][0][0]), form or COLS[col][1][0]
    sizes = more.get("sizes", {44: "lean", 65: "spec", 87: "large"}[set_])
    return dict(dict(set=set_, version=2, sizes=sizes, col=col, form=form, G=128 if form == 3 else 16, k0=4 if form == 3 else 1, last=0 if form == 3 else 101, N=4, f=1, T=3, T1=2, T2=2 + bool(more.get("robust")), r=11,
                     slots=(0, 5), robust=False, options=(), masses="row", cut="own", coin="row", layout=layout(set_, sizes)), **more)


@lru_cache(None)
def table(t, var, w, idx, masses, how):
    """The masses of the magnitudes, as the circuits of the profile give them."""
    m, bits, lead, _ = rows_table(t, var if masses == "row" else str(Fraction(var) / 2), w, idx, 1)
    if how != "own":
        m = [x >> bits - lead << bits - lead for x in m]
        m[0] += 2 ** bits - sum(m)
    return tuple(m), bits, lead, 1


@lru_cache(None)
def coin_tables(L, G):
    u, at, out = mpf(L) / 2 ** RING, 1, []
    for w, b in DIGITS[G]:
        x = [mexp(-u * j * 2 ** at) for j in range(2 ** w)]
        mass = [int(v / sum(x) * 2 ** (w + b) + 0.5) for v in x]
        mass[0] += 2 ** (w + b) - sum(mass)
        out.append((at, 2 ** w, b) + tuple(np.array(y) for y in alias(mass, b)[:2]))
        at += w
    return out


class Row:
    """All that a party forms from its profile."""

    def __init__(s, pro, net):
        row, on = ROW[COLS[pro["col"]][0]], lambda r: forms(net, r)
        s.__dict__.update(pro, S=Set(pro["set"]), n=row["n"] + 1, k=(row["k1"], row["k"]), v=row["v"], var=row["var"], hid=row["s"], nu=row["nu"], w=(4, 5), n0=comb(pro["N"], pro["f"]))
        S, n, name = s.S, s.n, pro["set"]
        s.l, s.dP, s.D, s.b, s.dq = SIZES[s.sizes]
        s.size, s.step, bar = (256 * S.L, 256 * S.K), [2 * k * Q / 2 ** n for k in s.k], lcm(*s.k)
        s.true = [bar // k for k in s.k]
        s.weights, s.g = s.true if on("weights") else [1, 12], (P - 1) // (2 * bar * Q) if on("g0") else 58520
        s.cap = FILTER[name] if on("filter") else 1250
        s.caps = (row["caps"][0], (s.true[0] * s.nu ** 2 - S.TAU * row["caps"][0]) ** 2 // (4 * FILTER[name])) if on("caps") else (138100, 1912958658)
        s.L, s.B, s.primes = 2 ** (n - 1) / (s.v[0] * s.step[0]), s.nu / (sqrt(s.v[0]) * s.step[0]), SMALL if s.n0 < 2 ** 15 else LARGE
        s.m0, W2, W1 = P if s.form == 3 else prod(s.primes), S.TAU + S.TAU ** 2 + 4 * FILTER[name], 2 * S.TAU + 1 + 2 * sqrt(127 * FILTER[name])
        s.eta = s.L * (HOEFF[name] * sqrt(s.n0 * (2.0 ** -44 + (s.form == 2) * W2 / s.m0 ** 2)) + (ceil(W1 / 2) / s.m0 if s.form == 2 else (S.TAU + 2) // 2 * (s.n0 + 1) / P))
        s.top = row["level"] * s.B
        s.up, s.low = ceil((s.top + s.eta) / s.L * 2 ** 40), RING - int(log2(s.G))
        s.Lc = s.L if s.coin == "row" else {128: 1.490, 16: 2.980, 32: 1.713}[s.G]
        s.tabs = [table(row["t"][a], s.var[a], s.w[a], row["idx"][a], s.masses, s.cut) for a in (0, 1)]
        s.less = 0 if on("lifts") else {44: 5, 65: 2, 87: 3}[name]
        s.rings = (n, n if on("ring of part two") else n - 1)
        two, s.scale, s.half = 2 if on("variance") else 1, 2 ** n if on("scale of u") else 2 ** 17, int(s.robust and not on("whole centres"))
        s.V = [100 * (round(100 * h) * (two * k * Q) ** 2 / 100 + z * 4 ** m) / (100 * 4 ** m * (t - s.f)) for h, k, z, t, m in zip(s.hid, s.k, SMOOTH[name], (s.T1, s.T2), s.rings)]
        s.mw = S.CELLS * (256 if S.CELLS == 44 else 1024)
        s.count = lambda p: ceil(8 * s.b / log2(p))
        s.inv = [pow(prod(s.primes) // p, -1, p) for p in s.primes]
        s.K, s.R, s.lanes, s.all = ("K", s.l), ("G", n), [-i - 1 for i in range(s.T - s.f)], tuple(range(1, s.N + 1))

    def magnitudes(s, rng, a, count): return (lambda p: rng.choice(len(p), count, p=p / p.sum()))(np.array([m / 2 ** s.tabs[a][1] for m in s.tabs[a][0]]))

    def coins(s, rng, count):
        lo = rng.integers(0, 2, count)
        for at, size, b, keep, to in coin_tables(s.Lc, s.G):
            j = rng.integers(0, size, count)
            lo += np.where(rng.integers(0, 2 ** b, count) < keep[j], j, to[j]) << at
        return lo, np.minimum(rng.geometric(1 - exp(-s.Lc / s.G), count) - 1, s.G - 1 - s.k0)

    def bit(s, o, hi, j): return ((o >> s.low) - j - s.k0 - 1) % s.G + s.k0 + 1 - s.G + hi >= 0
    def first(s, D): return -(-s.G * ((D << 40) + s.up * P) // (P << 40)) % s.G
    def share(s, t, x): return (2 * s.last * (x * s.inv[t] % s.primes[t]) + s.primes[t]) // (2 * s.primes[t]) % s.last
    def walk(s, v): return sum(s.share(t, v % p) for t, p in enumerate(s.primes)) % s.last
    def arc(s, d): return -(-s.G * (((2 * d + 5) << 40) + 2 * s.last * s.up) // (2 * s.last << 40)) % s.G
    def rd(s, w): return (2 * s.mw * (w % Q) + Q) // (2 * Q) % s.mw
    def arc_of(s, a, c): return tuple(sorted((a + i) % s.N + 1 for i in range(c)))
    def gamma(s, key, weights=None): return (lambda w, n: (w[0] * star(key[:n], key[:n]) + w[1] * star(key[n:], key[n:]))[:128])(weights or s.weights, s.size[0])
    def fits(s, g): return g[0] <= s.caps[0] and (g[1:].astype(object) ** 2).sum() <= s.caps[1]

    def theta(s, x, nu):
        """The log-ratio of the odd integers x, at the steps that Commit takes."""
        n, d = s.size[0], [2 * k * Q / 2 ** m for k, m in zip(s.k, s.rings)]
        return -sum((e * (y @ z) + z @ z) / (2 * v * e * e) for y, z, v, e in zip((x[:n], x[n:]), (nu[:n], nu[n:]), s.v, d))

    def far(s):
        """log2 of the far end for a key."""
        far = (s.G - 2 - s.k0) * s.L / s.G - s.top - 2 * s.eta - (5 * s.L / s.last if s.form == 2 else 0) - 2.0 ** -14
        return 66 - max(far - s.B ** 2 / 2, 0) ** 2 / (2 * s.B ** 2) / log(2)


@lru_cache(600)
def page(seed, name, size): return hashlib.shake_256(seed + repr(name).encode()).digest(size)


class Seeds:
    """Forms from the pieces under a set of seeds: points at j, or values if j is None."""

    def __init__(s, seeds, j, C): s.seeds, s.j, s.C = seeds, j, C

    def raw(s, k, item, field, i, size):
        a, st = s.C.layout[item[1]][field] if item[1] != "move" else (0, 0)
        return page(k, item, 16 * 3400 if s.C.robust or item[1] == "move" else 16 * 1200)[16 * (a + i * st):][:size]

    def piece(s, k, item, field, i, count, m, skip=0):
        """Numbers of four bytes for m = 0, residues modulo q from their low 23 bits, or values modulo m from eight bytes, with spares."""
        w = 4 if m in (0, Q) else 8
        x = np.frombuffer(s.raw(k, item, field, i, w * (count + skip))[w * skip:], np.uint32 if w == 4 else np.uint64)
        if m == 0:
            return x.astype(np.int64)
        x, bound = (x & np.uint32(2 ** 23 - 1), Q) if w == 4 else (x, m * ((2 ** 64 - 1) // m))
        out = (x % x.dtype.type(m)).astype(np.int64)
        for t in np.nonzero(x >= x.dtype.type(bound))[0]:
            out[t] = int.from_bytes(flow(32, "spare", k, item, field, i, int(t)), "little") % m
        return out

    def form(s, read, m, one=0, owner=()):
        out = 0
        for U, k in s.seeds.items():
            if not set(U) & set(owner):
                x, w = read(k), weight(U, s.j, one, m) if s.j else None
                if type(m) is int:
                    out = (out + (x.astype(object) if m > 2 ** 30 else x % m) * (1 if w is None else w)) % m
                elif m[0] == "K":
                    out ^= x if w is None else kmul(w, x, m[1])
                else:
                    out = (out + (x % 2 ** m[1] if w is None else x[:, None] % 2 ** m[1] * w)) % 2 ** m[1]
        return out

    def vec(s, item, field, count, m, i=0, one=0, owner=()): return s.form(lambda k: s.piece(k, item, field, i, count, m), m, one, owner)
    def elt(s, item, field, i=0, owner=()): return s.form(lambda k: int.from_bytes(s.raw(k, item, field, i, s.C.l // 8), "little"), s.C.K, 0, owner)
    def values(s): return Seeds(s.seeds, None, s.C)
