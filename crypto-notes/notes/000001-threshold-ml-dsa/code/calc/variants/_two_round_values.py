"""The values behind _two_round_parties.py: rows, streams, fields, the key check, entries with their folding, nonces, tables and the pick, at the true size and at a small one.

True: ML-DSA-65 on the row for four sets of proofs/pingo-two-rounds.md, under the stock verifier. Small: degree 16 and two polynomials for each part of the key, with wider pieces,
labels of 64 bits, the same primes, masks and equations, and stand-ins for the filter, the pick, void rotations, flags and the verifier.
"""
import hashlib
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, isqrt, lcm, log, log2, prod, sqrt

import numpy as np
from scipy.stats import chi

from _few import PS, rime
from _inputs_kit import flow

_steer, _mldsa = rime("_steer"), rime("_mldsa")
_steer.FILTER[65] = 1001
Q, ZETAS, P, P1, P2, STEP, CUT = _mldsa.Q, _mldsa.ZETAS, 2**255 - 171519, 2063, 509, log(2) / 256, 2.0**-86
PP, GAMMA2, VARPI = P1 * P2, (Q - 1) // 32, 2**14 / STEP
TAILS = (1, 3 / 4, 1 / 2, 3 / 8, 1 / 4, 5 / 32, 3 / 32, 3 / 64, 3 / 128, 5 / 512, 2**-8, 2**-10, 2**-13, 2**-17, 2**-23, 2**-32, 0)
START = [int(2**32 * t) for t in TAILS]
FOUR = ((1, 2, 3), (1, 2, 4), (1, 2, 5), (3, 4, 5))
row = lambda size, kind, N, T, f, act, dev, B, primes, L, level, nE: dict(size=size, kind=kind, N=N, T=T, f=f, act=act, dev=dev, B=B, s=0, primes=primes, L=L, level=level, nE=nE)
ROWS = dict(true=row(256, "four", 5, 5, 2, 3, (100000, 21250), 0.0844, (3, 5, 7, 13, 17, 43, 23), 14, 1.26, 6), four=row(16, "four", 5, 5, 2, 3, (100000, 21250), 0.0844, (3, 5, 7, 13, 17, 43, 23), 14, 1.26, 6),
            turns=row(16, "sets", 7, 5, 2, 3, (112500, 20250), 0.0709, (3, 5, 7, 11, 17, 43, 23), 14, 1.05, 5), all=row(16, "sets", 7, 5, 2, 5, (115000, 20000), 0.0444, (3, 5, 7, 11, 17, 41, 19), 12, 0.85, 4),
            helped=row(16, "helped", 5, 5, 2, 5, (115000, 20750), 0.0437, (3, 5, 11, 13, 17, 29, 19), 12, 1.13, 5))
ETA = dict(four=30, sets={3: 11, 5: 8}, helped=14)
obj = lambda x: np.array([int(v) for v in np.ravel(x)], dtype=object).reshape(np.shape(x))
mirror, star = (lambda k: np.concatenate([k, [0], -k[:0:-1]])), (lambda c: np.concatenate([c[:1], -c[:0:-1]]))
ROOT = next(r for r in (pow(x, (P - 1) // 512, P) for x in range(2, 99)) if pow(r, 256, P) == P - 1)


def Hs(use, *parts, size=64): return flow(size, "pingo-two/" + use, parts)
def flow_raw(x): return hashlib.shake_256(x).digest(64)
def fast(size, *label): return hashlib.shake_256(b"pingo-two/" + repr(label).encode()).digest(size)  # for labels of bytes, strings and integers
def same(a, b): return flow(16, a) == flow(16, b)
def xor(a, b): return (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()
def cover(x, *label): return xor(x, Hs(*label, size=len(x)))


@lru_cache(200000)
def draw(p, n, *label):
    """Uniform values modulo p, by rejection."""
    wide, count = (1 if p < 256 else 2 if p < 2**16 else 3 if p < 2**24 else 32), n + n // 3 + 16
    while True:
        raw = np.frombuffer(fast(wide * count, *label), np.uint8).reshape(count, wide)
        x = raw.astype(np.int64) @ 256**np.arange(wide) if wide < 32 else obj([int.from_bytes(bytes(r), "little") >> 1 for r in raw])
        x = x[x < (256**wide // p * p if wide < 32 else p)]
        if len(x) >= n:
            return x[:n] % p
        count *= 2


@lru_cache(40000)
def pieces(sizes, *label):
    """Pieces of integer masks: the step times a count of 32 fair bits less 17, two uniform values under the step, and 1."""
    s, out = fast(36 * len(sizes), *label), []
    for j, m in enumerate(sizes):
        x, step = int.from_bytes(s[36 * j:36 * j + 36], "little"), 1 << m + 43
        out.append(step * ((x % 2**32).bit_count() - 17) + (x >> 32) % step + (x >> 160) % step + 1)
    return np.array(out, object)


@lru_cache(None)
def room(m, T, f): return 2**(ceil(log2(2 * (9 * 2.0**(m + 43) * sqrt(8 + 1 / 6) * sqrt(comb(T - 1, f)) + 2.0**(m + 4)))) - 1)
@lru_cache(None)
def weight(U, at, j, p): return prod((j - u) * pow(at - u, -1, p) for u in U) % p
def value(p, c, x): return sum(int(a) * pow(x, e, p) for e, a in enumerate(c)) % p


@lru_cache(None)
def basis(places, j, p):
    """The coefficients of the polynomial that is 1 at j and 0 at the other places."""
    c = [1]
    for u in places:
        if u != j:
            c = [(a - u * b) * pow(j - u, -1, p) % p for a, b in zip([0] + c, c + [0])]
    return c


def through(points, p=P): return [sum(y * basis(tuple(points), j, p)[e] for j, y in points.items()) % p for e in range(len(points))]


# Fields of p^2 elements for the small primes. An element is a pair, and place j is the pair (j mod p, j // p).
non = lru_cache(None)(lambda p: next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1))
def mul(p, a, b): return (a[0] * b[0] + non(p) * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p


@lru_cache(None)
def weight2(U, at, j, p):
    out = (1, 0)
    for u in U:
        (a, b), top = ((at % p - u % p) % p, (at // p - u // p) % p), (j % p - u % p, j // p - u // p)
        n = pow(a * a - non(p) * b * b, -1, p)
        out = mul(p, mul(p, out, top), (a * n, -b * n))
    return out


def rest_of(x):
    y = isqrt(x)
    return [y, isqrt(x - y * y), x - y * y - isqrt(x - y * y)**2]


def three(n):
    for y in range(isqrt(max(n, 0)), -1, -1):
        u = np.arange(isqrt((n - y * y) // 2) + 1)
        v = np.rint(np.sqrt(n - y * y - u * u)).astype(np.int64)
        hit = np.flatnonzero(u * u + v * v == n - y * y)
        if len(hit):
            return [y, int(u[hit[0]]), int(v[hit[0]])]
    return [0, 0, 0]


gate = lambda X: ((X[0] - X[4] * X[5] % P * X[2]) % P * ((X[1] - X[4] * X[5] % P * X[3]) % P)).sum() % P
NODES = (0, 2, 3, 4, 5, 6)


def fold(X, Z, h, mask, sent=None):
    """The levels of the folding. The prover (sent = None) makes the masked values, and a verifier reads them."""
    out = []
    for level in range(len(X[0]).bit_length() - 1):
        m = len(X[0]) // 2
        d = [v[m:] - v[:m] for v in X]
        line = lambda t: [(v[:m] + t * e) % P for v, e in zip(X, d)]
        if sent is None:
            out += [int(gate(line(t)) - mask[6 * level + n]) % P for n, t in enumerate(NODES)]
        part = (sent or out)[6 * level:6 * level + 6]
        val = [a + b for a, b in zip(part, mask[6 * level:])]
        val.insert(1, Z - val[0])
        h = Hs("fold", level, h, part)
        t = int(draw(P, 1, "coin", h)[0])
        X, Z = line(t), sum(v * weight(tuple(k for k in range(7) if k != n), n, t, P) for n, v in enumerate(val)) % P
    return [int(v[0]) for v in X], Z, h, out


def snap(rng, centre, step, residue, sigma):
    """A discrete Gaussian on the class of residue modulo step, around real centres."""
    base = np.rint((centre - residue) / step)[:, None] + np.arange(-30, 31)
    w = np.exp(-(base * step + (residue - centre)[:, None])**2 / (2 * sigma**2)).cumsum(axis=1)
    return (base[np.arange(len(centre)), (w < rng.random(len(centre))[:, None] * w[:, -1:]).sum(axis=1)] * step + residue).astype(np.int64)


class Ring:
    def __init__(R, *items):
        g = R.g = dict(items)
        R.true = g["size"] == 256
        R.D, R.l, R.k, R.tau, R.lim, R.rms, R.cap, label = (256, 5, 6, 49, 1001, 4476, 16, 256) if R.true else (16, 2, 2, 6, 16, 566, 2, 64)
        R.h, R.n1, R.n2, R.s, R.B, act = R.D // 2, R.l * R.D, R.k * R.D, g["s"], g["B"], g["act"]
        R.pr, R.G, R.w, R.M, R.n = g["primes"], g["primes"][-1], prod(g["primes"][:-1]), prod(g["primes"]), 2**(14 + g["s"])
        R.S, R.v0, R.lanes, R.wid = R.n / STEP, ceil(g["level"] / STEP), [ceil(label / log2(p)) for p in R.pr], (ceil(log2(R.G)), ceil(log2(R.w)))
        R.eta = 4 if R.true else ETA[g["kind"]] if g["kind"] != "sets" else ETA["sets"].get(act, 8)
        R.var = np.repeat([g["dev"][0]**2 // act, g["dev"][1]**2 // act - 5592406], [R.l, R.k])[:, None].astype(float)
        R.om, R.ends = max(1200**2 / R.var[-1, 0], 32 * 1183**2 / R.var[0, 0]), [chi.isf(CUT + (1 - CUT) * float(t), R.D + 1) for t in TAILS[1:]]
        R.high, R.tw = [ceil(4096 * q) for q in R.ends], np.exp(1j * np.pi * np.arange(R.D) / R.D)
        R.bh, R.lam, R.theta = int(8 * VARPI * R.B), round(2**(6 - R.s) * VARPI), ceil(2**52 * VARPI * (0.00605 * R.B + 7.5e-5))
        mu, e, h = ceil(log2(24.02 * R.S * R.B / sqrt(R.tau) + 64)) - 4, 256 // R.D, R.h
        R.AT = [obj([[pow(ROOT, sg * e * (2 * r + 1) * t % 512, P) for t in range(R.D)] for r in range(h)]) for sg in (1, -1)]
        R.SYM, R.two = np.concatenate([R.AT[0][:, :1], (R.AT[0][:, 1:h] + R.AT[1][:, 1:h]) % P], 1), obj([1] + [2] * (h - 1))
        R.lay = dict(set=dict(kap=(20, h), H=(40, h), G=(12 + R.s, h), z2=(60, 1), y=(64, 3), yy=(33, 3), z=(34, 3)), early=dict(a=(9, R.D + 1), rank=(31, 1)),
                     late=dict(wrap=(0, 1), shell=(0, 15), rad=(15, 1), r1=(9, 3), r3=(31, 1), r3b=(16, 3), r4=(15, 3), u=(mu, R.D), z1=(2 * mu + 10, 1), y=(64, 1), yy=(33, 1), z=(34, 1)), half=dict(t=(0, sum(R.wid))))
        R.sizes = {x: tuple(m for m, n in v.values() for _ in range(n)) for x, v in R.lay.items()}
        R.at = {x: dict(zip(v, map(slice, np.cumsum([0] + [n for _, n in v.values()]), np.cumsum([n for _, n in v.values()])))) for x, v in R.lay.items()}
        R.mid = {x: obj([{"rank": 2**31, "rad": 2**16}.get(y, 0) for y, (_, n) in v.items() for _ in range(n)]) for x, v in R.lay.items()}
        R.power = obj([R.w << l for l in range(R.wid[0])] + [1 << l for l in range(R.wid[1])])

    def fft(R, x): return np.fft.fft(x * R.tw.conj())
    def ifft(R, x): return (np.fft.ifft(x) * R.tw).real
    def circ(R, c): return np.array([np.concatenate([c[t::-1], -c[:t:-1]]) for t in range(R.D)])
    def times(R, c, x): return _mldsa.times(c, x) if R.true else (x.reshape(-1, R.D) @ R.circ(c).T).ravel()
    def form(R, c): return np.append(R.tau, R.times(c, star(c))[1:R.h])  # its product with (G_0 / 2, G_1, ...) is [c, G] / 2
    def join(R, kind, **x): return np.concatenate([obj(np.atleast_1d(x[y])) for y in R.lay[kind]])
    def fits(R, kind, v): return len(v) == len(R.sizes[kind]) and all(-b <= a < b for a, b in zip(v, (room(m, R.g["T"], R.g["f"]) for m in R.sizes[kind])))
    def ring(R, x, y): return (lambda z: z[:R.D] - np.append(z[R.D:], 0))(np.convolve(x, y))

    def shape(R, whole, den):
        """The key check on a rest, given as den times its value. It gives the entries of an active set, or None."""
        x = R.fft(whole.reshape(-1, R.D) / den)
        gamma = (abs(x)**2 / R.var).sum(0)
        need = R.S * np.maximum(gamma / (1 - R.om), gamma + (1.2 * STEP)**2 / R.tau)
        g = np.rint(R.ifft(need)[:R.h]).astype(np.int64)
        g[0] += int(np.ceil((need - R.fft(mirror(g)).real).max())) + 1
        g[0] += g[0] % 2
        hat = R.fft(mirror(g)).real / R.S
        prime = np.sqrt(hat - 4 / R.S**2)
        kap = obj(np.rint(8 * VARPI * R.ifft(prime)[:R.h]))
        sq = (R.fft(mirror(kap).astype(float)).real / (8 * VARPI))**2
        if hat.max() <= R.B**2 / R.cap and all(R.tau * v.mean() + R.rms / 100 * v.std() <= R.B**2 for v in (hat, sq)):
            return dict(share=whole[:R.n1] * pow(den, -1, PP) % PP, x=x, hat=hat, prime=prime, kap=kap, g=g, entries=R.fixed(kap, obj(g)))

    def fixed(R, kap, g):
        H = R.ring(mirror(kap), mirror(kap))[:R.h]
        D, R1 = R.lam * g - H, R.bh**2 - R.tau * H[0]
        z2 = min(R.two * D @ D, 2**60)
        y, yy, z = zip(*(rest_of(max(v, 0)) for v in (2**82 * R1, 2**24 * ((100 * R1)**2 - 2 * R.rms**2 * (H[1:] @ H[1:])), 2**66 * (2**60 - z2))))
        return R.join("set", kap=kap, H=H, G=np.append(g[0] // 2, g[1:]), z2=z2, y=y, yy=yy, z=z)

    def direction(R, rng):
        d = rng.standard_normal(R.D + 1)
        return d / np.linalg.norm(d), int(rng.integers(2**32))

    @lru_cache(3000)
    def twist(R, tr, a, i):
        """Shift, rotation, its rounded matrix, and the mark void. At the small size one string in 24 is void, and its matrix is three times too long."""
        x = Hs("twist", tr, a, i)
        O = np.linalg.qr(np.random.default_rng(list(x[:16])).standard_normal((R.D + 1, R.D + 1)))[0]
        void = not R.true and x[63] < 11
        O = O * (3 if void else 1)
        return dict(shift=int.from_bytes(x[16:20], "little"), O=O, Oi=obj(np.rint(O * 2**24)), void=void)

    def shell(R, r): return max(l for l in range(16) if r < START[l])

    def late(R, rng, p, hat, rank, tw, lie=lambda what, v: v):
        """The late entries of an attempt, and the latent."""
        a, r = obj(np.rint(8192 * hat)), (rank + tw["shift"]) % 2**32
        l = R.shell(r)
        radius = lie("radius", chi.isf(CUT + (1 - CUT) * rng.uniform(float(TAILS[l + 1]), float(TAILS[l])), R.D + 1))
        u = obj(lie("u", snap(rng, R.S * R.ifft(p["prime"] * R.fft(radius * (tw["O"] @ hat)[:R.D])), 1, np.zeros(R.D), 2)))
        rad = min(round(4096 * radius), R.high[l])
        err = 2**(52 - R.s) * u - rad * R.ring(mirror(p["kap"]), (tw["Oi"] @ a)[:R.D])
        gap, big = lie("gap", rest_of(max(R.theta**2 - err @ err, 0)) + [R.theta**2 - err @ err])[:3], 4 * r * (START[l] - 1 - r) + 1
        y = isqrt(big) & ~1
        return R.join("late", wrap=(rank + tw["shift"]) >> 32, shell=[int(l == t) for t in range(1, 16)], rad=rad, r1=three(4 * (8201**2 - a @ a) + 1), r3=y, r3b=three(big - y * y),
                      r4=three(4 * rad * (R.high[l] - rad) + 1), u=u, z1=u @ u, y=gap[0], yy=gap[1], z=gap[2]), u.astype(np.int64)

    def count(R, sets, tries): return (sets * (3 * R.h + 6) + sum(2 * R.D + R.h + 31 + sum(R.wid) * spk for spk in tries)).bit_length()  # levels of a folding

    def claim(R, sets, tries, coin, inst, y):
        """All equations of one prover as six vectors and Z. It is affine in entries, bit sums, mask instance and y, so it serves values and points alike."""
        X, six, Z, kz = [], [], y, {}
        sq = lambda v, c: X.append((c * obj(v), obj(v)))
        for A, x in sets.items():
            g, w = (lambda n: x[R.at["set"][n]]), coin("set", A, R.h + 4)
            kz[A], G, R1, (k2, k3, k4, k5) = R.SYM @ g("kap") % P, g("G") * obj([2] + [1] * (R.h - 1)), R.bh**2 - R.tau * g("H")[0], w[R.h:]
            sq(kz[A], w[:R.h]), sq(g("y"), obj([k2, k3, k5])), sq(g("yy"), obj([k2, k3, k5])), sq([R1], -k3 * 2**24 * 10**4), sq(g("H")[1:], k3 * 2**25 * R.rms**2), sq(R.lam * G - g("H"), k4 * R.two)
            Z += w[:R.h] @ (R.SYM @ g("H")) + k2 * (2**82 * R1 - g("z")[0]) - k3 * g("z")[1] + k4 * g("z2")[0] + k5 * (2**66 * (2**60 - g("z2")[0]) - g("z")[2])
        for a, (A, e, l, half, sums, tw) in tries.items():
            g, w = (lambda n: (e[R.at["early"][n]] if n in ("a", "rank") else l[R.at["late"][n]])), coin("try", a, 21 + sum(R.wid))
            bit, r, rad, (r1, r3, r4, u1, u2) = np.append(1 - g("shell").sum(), g("shell")), g("rank")[0] + tw["shift"] - 2**32 * g("wrap")[0], g("rad")[0], w[16:21]
            sq(g("a"), 4 * r1), sq(g("r1"), r1), sq(bit, w[:16]), sq(np.append(g("r3"), g("r3b")), r3), sq(g("r4"), r4), sq(g("u"), u1), sq(np.append(g("y"), g("yy")), R.h * u2)
            X += [(obj([-4 * r3 * r]), obj([bit @ obj([t - 1 for t in START[:16]]) - r])), (obj([-4 * r4 * rad]), obj([bit @ obj(R.high) - rad]))]
            Z += r1 * (4 * 8201**2 + 1) + w[:16] @ bit + r3 + r4 + u1 * g("z1")[0] + R.h * u2 * (R.theta**2 - g("z")[0])
            if half is not None:
                sq(sums - 2 * half, w[21:])
                Z += w[21:] @ (sums - 2 * half)
            u, h = 2**(52 - R.s) * g("u") % P, (tw["Oi"] @ (g("a") % P))[:R.D] % P
            six.append([u2 * (R.AT[0] @ u), R.AT[1] @ u, u2 * (R.AT[0] @ h), R.AT[1] @ h, obj([rad] * R.h), kz[A]])
        n = sum(len(x) for x, _ in X)
        size = 1 << (n + R.h * len(six)).bit_length()
        out = [np.concatenate([x[c] for x in X] if c < 2 else [obj([0] * n)]) for c in range(6)]
        return [np.concatenate([v, *(x[c] for x in six), [inst[c]], obj([0] * (size - n - R.h * len(six) - 1))]) % P for c, v in enumerate(out)], Z % P

    def nonce(R, rng, p, u, residue):
        """Centre X G^-1 u / S, covariance Sigma less X G^-1 X^T, and the first part in a given class."""
        var = R.var + 256 - np.repeat([(2.1 * P1)**2, 0], [R.l, R.k])[:, None]
        gamma, n0 = (abs(p["x"])**2 / var).sum(0), rng.standard_normal((R.l + R.k, R.D)) * np.sqrt(var)
        pull = R.fft(u) / R.S / p["hat"] - (1 - np.sqrt(1 - gamma / p["hat"])) / gamma * (p["x"].conj() * R.fft(n0) / var).sum(0)
        y = (n0 + R.ifft(p["x"] * pull)).ravel()
        return np.concatenate([snap(rng, y[:R.n1], P1, residue, 2.1 * P1), np.rint(y[R.n1:]).astype(np.int64)])

    def hidden(R, hi, lo, E):
        """The bits b_d of section 1, for the parts of all speakers."""
        total, L = R.w * sum(x % R.G for x in hi) + sum(lo), R.g["L"]
        return [int(E is None or (d * R.w - total + L * R.w - 1) % R.M - L * R.w + 1 + R.n * E >= R.n * R.v0) for d in range(R.G)]

    def rowkey(R, i, *label):
        raw = fast(32, *label[:-1], label[-1].tobytes())
        return [draw.__wrapped__(p, n, "table", raw, j) for j, (p, n) in enumerate(zip(R.pr, R.lanes)) if j > i]

    def garble(R, name, delta, zero):
        rows, at = [], list(zero)
        for i, p in enumerate(R.pr[:-1]):
            later = list(zip(range(i + 1, len(R.pr)), R.pr[i + 1:]))
            over = lambda d: R.rowkey(i, name, i, d, (at[i] + d * delta[i]) % p)
            base = [-x % r for x, (_, r) in zip(over(0), later)]
            rows.append({d: [(b + d * delta[j] + x) % r for (j, r), b, x in zip(later, base, over(d))] for d in range(1, p)})
            at[i + 1:] = [(a - b) * pow(p, -1, r) % r for a, b, (_, r) in zip(at[i + 1:], base, later)]
        return rows, [Hs("top", name, d, (at[-1] + d * delta[-1]) % R.G, size=32) for d in range(R.G)]

    def walk(R, name, rows, v, lab):
        """The key of the top digit, and the label that each level was read with."""
        lab = list(lab)
        for i, p in enumerate(R.pr[:-1]):
            d, v = v % p, v // p
            for n, x in enumerate(R.rowkey(i, name, i, d, lab[i])):
                j = i + 1 + n
                lab[j] = (lab[j] - (rows[i][d][n] if d else 0) + x) * pow(p, -1, R.pr[j]) % R.pr[j]
        return Hs("top", name, v, lab[-1], size=32), lab

    def crt(R, res, ps=None): return (lambda ps, m: sum(obj(r) * (m // p * pow(m // p, -1, p)) for r, p in zip(res, ps)) % m)(ps or R.pr, prod(ps or R.pr))

    @lru_cache(16)
    def matrix(R, rho): return _mldsa.expand_a(PS, rho) if R.true else np.block([[R.circ(draw(Q, R.D, "A", rho, r, s)) for s in range(R.l)] for r in range(R.k)])
    def image(R, rho, y): return _mldsa.mat_vec(R.matrix(rho), y % Q, ZETAS) if R.true else obj(R.matrix(rho)).dot(obj(y)).__mod__(Q).astype(np.int64)

    def record(R, rho, s):
        t = (R.image(rho, s[:R.n1]) + s[R.n1:]) % Q
        return dict(rho=rho, t=t, pk=_mldsa.pk_encode(rho, _mldsa.power2round(t)[0]) if R.true else Hs("pk", rho, t))

    def cells(R, rho, y):
        """The cells of a nonce and its flag. At the small size one image in 32 is flagged, and one in 12 with five active among seven."""
        w = (R.image(rho, y[:R.n1]) + y[R.n1:]) % Q
        flag = bool((w == Q - 1).any() or not R.true and w[0] % (12 if (R.g["N"], R.g["act"]) == (7, 5) else 32) == 0)
        return (w + (w >> 10) >> 13) * (not flag), int(flag)

    def opened(R, x): return ((2 * (x % 1024) + R.g["act"]) * Q >> 11) % Q
    def mu(R, pk, ctx, msg): return flow_raw(flow_raw(pk) + bytes([0, len(ctx) % 256]) + ctx + msg)
    @lru_cache(8)
    def steering(R, rho, t): return _steer.Key(PS, R.matrix(rho), _mldsa.power2round(np.frombuffer(t, np.int64))[1], R.g["dev"][1], flips=6)
    def ball(R, ct): return _mldsa.sample_in_ball(PS, ct) if R.true else np.random.default_rng(list(ct[:16])).permutation([1 - 2 * (b & 1) for b in ct[16:16 + R.tau]] + [0] * (R.D - R.tau))
    def pick(R, rec, mu, w, plus): return R.picked(rec["rho"], rec["t"].tobytes(), mu, w.tobytes(), plus.tobytes())

    @lru_cache(4000)
    def picked(R, rho, t, mu, w, plus):
        plus = np.frombuffer(plus, np.int64)
        v = (np.frombuffer(w, np.int64) + R.image(rho, plus)) % Q
        if R.true:
            got = _steer.steer(R.steering(rho, t), mu, v)
            return got and dict(plus=plus + got[0], w1=got[1], ct=got[2])
        for n in range(2):
            off = n * np.eye(R.n1, dtype=np.int64)[0]
            w1 = ((v + R.image(rho, off)) % Q + GAMMA2) // (2 * GAMMA2) % 16
            ct = Hs("challenge", mu, w1, size=48)
            if (R.form(R.ball(ct))[1:]**2).sum() <= R.lim:
                return dict(plus=plus + off, w1=w1, ct=ct)

    def combine(R, rec, pk, z): return _steer.combine(PS, R.matrix(rec["rho"]), _mldsa.power2round(rec["t"])[0], pk["w1"], pk["ct"], R.ball(pk["ct"]), z % Q) if R.true else (pk["ct"], z, pk["w1"])

    def verify(R, rec, ctx, msg, sig):
        if R.true or not sig or len(ctx) > 255:
            return bool(sig) and len(ctx) < 256 and _mldsa.stock_verify(PS, rec["pk"], ctx, msg, sig)
        ct, z, w1 = sig
        left = _mldsa.centred(R.image(rec["rho"], z) - R.times(R.ball(ct), rec["t"]) - 2 * GAMMA2 * w1)
        return ct == Hs("challenge", R.mu(rec["pk"], ctx, msg), w1, size=48) and abs(z).max() < 2**19 and abs(left).max() < GAMMA2 + 2**17

    def solve(R, dz, dc):
        """The short vector s with dc * s = dz modulo p'."""
        dz = (dz + PP // 2) % PP - PP // 2
        with np.errstate(all="ignore"):
            return np.nan_to_num(np.rint(R.ifft(R.fft(dz.reshape(-1, R.D).astype(float)) / R.fft(dc)))).ravel()


rings = lru_cache(None)(Ring)
def ring(g): return rings(*sorted(g.items()))
