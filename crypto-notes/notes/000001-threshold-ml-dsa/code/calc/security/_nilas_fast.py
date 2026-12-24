"""Compiled forms of the inner loops of the reference of Nilas, for plays with many sessions, and least squares on the second part of a share.

Importing this file replaces these functions in the reference and in _nilas_rules.py. agrees() tests each against a second, unchanged copy of the reference, also on edge values, and the hosts against the vector file.
"""
import importlib.util
import io

import numba

import _nilas_rules as N
import _short_keys_kit as kit
from _nilas_rules import *

TOP, LOW = np.array([t >> 63 for t in R.THR], np.uint64), np.array([t & (1 << 63) - 1 for t in R.THR], np.uint64)
GUIDE = np.searchsorted(TOP, np.arange(4096, dtype=np.uint64) << np.uint64(52), "left")
RE, IM, ZETA, G2 = R.COS[R.ROOTS % 512], R.COS[(R.ROOTS + 384) % 512], R.ZETA.copy(), R.GAMMA2
jit = numba.njit(cache=False)


def unrolled():
    """Keccak-f on 25 named lanes, written out from the moves and constants of the reference."""
    rot = lambda x, r: f"({x} << U({r}) | {x} >> U({64 - r}))"
    lines = [f"c{x} = " + " ^ ".join(f"a{x + 5 * y}" for y in range(5)) for x in range(5)]
    lines += [f"d{x} = c{(x - 1) % 5} ^ " + rot(f"c{(x + 1) % 5}", 1) for x in range(5)] + ["b0 = a0 ^ d0"]
    lines += [f"v = a{src} ^ d{src % 5}; b{dst} = " + rot("v", r) for dst, src, r in R.MOVES]
    lines += [f"a{i} = b{i} ^ (~b{n} & b{R.NEXT[n]})" for i, n in enumerate(R.NEXT)] + ["a0 ^= rc"]
    names, scope = ", ".join(f"a{i}" for i in range(25)), dict(U=np.uint64, RC=np.array(R.RC, np.uint64))
    lanes = ", ".join(f"a[{i}]" for i in range(25))
    exec(f"def f(a):\n {names} = {lanes}\n for rc in RC:\n" + "".join(f"  {l}\n" for l in lines) + f" {lanes} = {names}\n", scope)
    return jit(scope["f"])
keccak = unrolled()
@jit
def absorb(words):
    a = np.zeros(25, np.uint64)
    for o in range(0, len(words), 17): a[:17] ^= words[o:o + 17]; keccak(a)
    return a
@jit
def squeeze(a, n):
    out = np.empty(17 * n, np.uint64)
    for k in range(n): out[17 * k:17 * k + 17] = a[:17]; keccak(a)
    return out
class G:
    """cSHAKE256 under the customization string of the label."""
    def __init__(s, label, x):
        custom = R.PREFIX + label.encode()
        x = bytearray((bytes([1, 136, 1, 0, 1, 8 * len(custom)]) + custom).ljust(136, b"\0") + x + b"\4" + bytes(-(len(x) + 1) % 136))
        x[-1] |= 0x80
        s.a, s.left = absorb(np.frombuffer(x, "<u8")), b""
    def read(s, n):
        if n > len(s.left): s.left += squeeze(s.a, (n - len(s.left) + 135) // 136).tobytes()
        out, s.left = s.left[:n], s.left[n:]
        return out


@jit
def draws(words, u, n):
    out, k = np.zeros((n, 256), np.int64), 0
    for p in range(n):
        for w in u:
            for j in range(256):
                lo, hi = words[k], words[k + 1]
                a, k = GUIDE[hi >> np.uint64(52)], k + 2
                while a < 143 and (TOP[a] < hi or TOP[a] == hi and LOW[a] <= lo >> np.uint64(1)): a += 1
                out[p, j] += w * (a - 143) if lo & np.uint64(1) else w * (143 - a)
    return out
def Draw(st, u, n): return draws(np.frombuffer(st.read(4096 * len(u) * n), "<u8"), np.array(u), n)


@jit
def forward(v):
    a = v % Q
    for p in range(a.shape[0]):
        m, n = 0, 128
        while n:
            for s in range(0, 256, 2 * n):
                m += 1
                for j in range(s, s + n):
                    t = ZETA[m] * a[p, j + n] % Q
                    a[p, j + n], a[p, j] = (a[p, j] - t) % Q, (a[p, j] + t) % Q
            n >>= 1
    return a
@jit
def product(Ahat, v):
    vhat, a = forward(v), np.zeros((Ahat.shape[0], 256), np.int64)
    for r in range(Ahat.shape[0]):
        for s in range(Ahat.shape[1]):
            for j in range(256): a[r, j] += Ahat[r, s, j] * vhat[s, j]
        a[r] %= Q
        m, n = 256, 1
        while n < 256:
            for s in range(0, 256, 2 * n):
                m -= 1
                for j in range(s, s + n):
                    t = a[r, j]
                    a[r, j], a[r, j + n] = (t + a[r, j + n]) % Q, ZETA[m] * (a[r, j + n] - t + Q) % Q
            n <<= 1
    return a * 8347681 % Q
HATS = {}
def matvec(A, v):
    if id(A) not in HATS: HATS[id(A)] = (A, forward(A.reshape(-1, 256)).reshape(A.shape))
    return product(HATS[id(A)][1], np.ascontiguousarray(v, np.int64))


@jit
def times(a, v):
    out = np.zeros(v.shape, np.int64)
    for i in range(256):
        if a[i]:
            for p in range(v.shape[0]):
                for j in range(256 - i): out[p, i + j] += a[i] * v[p, j]
                for j in range(256 - i, 256): out[p, i + j - 256] -= a[i] * v[p, j]
    return out
def mul(a, v): return times(np.ascontiguousarray(a, np.int64), np.ascontiguousarray(v, np.int64))


@jit
def packs(v, bits):
    out, held, n, k = np.zeros(len(v) * bits // 8, np.uint8), 0, 0, 0
    for x in v:
        held, n = held | (x & (1 << bits) - 1) << n, n + bits
        while n >= 8: out[k], held, n, k = held & 255, held >> 8, n - 8, k + 1
    return out
@jit
def unpacks(data, bits):
    out, held, n, k = np.zeros(len(data) * 8 // bits, np.int64), 0, 0, 0
    for x in data:
        held, n = held | np.int64(x) << n, n + 8
        while n >= bits: out[k], held, n, k = held & (1 << bits) - 1, held >> bits, n - bits, k + 1
    return out
def pack(v, bits): return packs(np.ascontiguousarray(v, np.int64).reshape(-1), bits).tobytes()
def unpack(data, bits): return unpacks(np.frombuffer(data, np.uint8), bits).reshape(-1, 256)


def rej_q(st):
    v = unpacks(np.frombuffer(st.read(5 * 168), np.uint8), 24) & 0x7FFFFF  # four reads hold fewer than 256 candidates
    while (v < Q).sum() < 256: v = np.append(v, unpacks(np.frombuffer(st.read(168), np.uint8), 24) & 0x7FFFFF)
    return v[v < Q][:256]


@jit
def score(w, column, radius, kappa):
    total = 0
    for p in range(6):
        for j in range(256):
            r = (w[p, j] + (column[p, j - kappa] if j >= kappa else -column[p, j - kappa + 256])) % Q
            x = (r + G2 - 1) % (2 * G2) - G2 + 1
            x = radius + abs(x - 1 if r - x == Q - 1 else x) - G2
            total += x * x if x > 0 else 0
    return total
@jit
def steer(w, column, radius):
    best, least = 0, -1
    for kappa in range(16):
        s = score(w, column, radius, kappa)
        if least < 0 or s < least: best, least = kappa, s
    return best
@jit
def ball(st):
    c, at = np.zeros(256, np.int64), 8
    for i in range(207, 256):
        while st[at] > i: at += 1
        j, at = st[at], at + 1
        c[i], c[j] = c[j], 1 - 2 * (st[i - 207 >> 3] >> (i - 207 & 7) & 1)
    return c
def SampleInBall(ctilde): return ball(np.frombuffer(H(ctilde, 1088), np.uint8).astype(np.int64))
def steered(w, mu, row):
    column = np.ascontiguousarray(R.ExpandA(R.rho())[:, 0])
    w1 = R.HighBits(w + X(kappa := steer(w, column, row.R), column))
    return kappa, w1, (ctilde := H(mu + pack(w1, 4), 48)), SampleInBall(ctilde)
@jit
def Charge(c):
    re, im = np.zeros(128, np.int64), np.zeros(128, np.int64)
    for k in range(256):
        if c[k]: re += c[k] * RE[k]; im += c[k] * IM[k]
    return (np.abs(re) + 25) ** 2 + (np.abs(im) + 25) ** 2


FAST = dict(G=G, mul=mul, pack=pack, unpack=unpack, rej_q=rej_q, Challenge=steered, Charge=Charge, SampleInBall=SampleInBall, Draw=Draw, matvec=matvec)
vars(R).update(FAST)
for module in (kit, N): vars(module).update({k: FAST[k] for k in ("G", "mul", "pack", "unpack", "Draw", "matvec")})


def agrees():
    spec = importlib.util.spec_from_file_location("unchanged", R.__file__)
    spec.loader.exec_module(pure := importlib.util.module_from_spec(spec))
    R.CONFIG.domain = pure.CONFIG.domain = DOMAIN
    A, row, equal = A_of(DOMAIN), R.ROWS[3], lambda a, b: all(equal(x, y) for x, y in zip(a, b)) if isinstance(a, tuple) else a == b if isinstance(a, bytes) else np.array_equal(a, b)
    near = b"".join((2 * t + o).to_bytes(16, "little") for t in R.THR for o in (-2, -1, 0, 1, 2, 3)).ljust(4096 * 4, b"\xff")  # draws at each threshold
    cases = [("Draw", lambda: (io.BytesIO(near), (1, 7), 2))]
    for s in range(6):
        rng, x = np.random.default_rng(s), bytes([s]) * 48
        v, w = rng.integers(-Q, Q, (L, 256)), rng.integers(0, Q, (K, 256))
        edge = (np.resize([Q - 1, Q - G2, Q - G2 - 1, G2, G2 + 1, 0], (K, 256)) - X(s, A[:, 0])) % Q  # offset s meets the edges of the cells
        cases += [(name, lambda a=a: a) for name, a in (("mul", (SampleInBall(x), v)), ("pack", (w, 23)), ("unpack", (pure.pack(w, 13), 13)), ("Charge", (SampleInBall(x),)), ("SampleInBall", (x,)),
                  ("matvec", (A, v)), ("Challenge", (w, x, row)), ("Challenge", (edge, x, row)), ("Challenge", (w, x, Obj(R=0))))]
        cases += [("Draw", lambda x=x: (G("test", x), (1, 7), 1)), ("rej_q", lambda x=x: (G("test", x),))]
    drops = [lambda n=n: io.BytesIO(Q.to_bytes(3, "little") * n + H(b"drops", 2000)) for n in (20, 50, 120)]  # five, six and seven reads
    scores = lambda w: [int((np.maximum(0, row.R + np.abs(pure.LowBits(w + X(k, A[:, 0]))) - G2) ** 2).sum()) for k in range(16)]
    top = [(np.full((K, 256), Q - G2 + o) - X(k, A[:, 0])) % Q for k in range(16) for o in (-1, 0)]
    return (vectors() and honest() and all(equal(FAST[name](*a()), getattr(pure, name)(*a())) for name, a in cases)
            and all(equal((rej_q(a), a.tell()), (pure.rej_q(b), b.tell())) for st in drops for a, b in [(st(), st())])
            and all(G("test", bytes(n)).read(300) == pure.G("test", bytes(n)).read(300) for n in (0, 134, 135, 136, 137, 271, 272, 500))
            and all(score(w, np.ascontiguousarray(A[:, 0]), row.R, k) == scores(w)[k] for k, w in zip(np.repeat(range(16), 2), top)))


# ---- what a coordinator learns of a share from responses ----
def conjugate(c): return np.concatenate([c[:1], -c[:0:-1]])
class Sums:
    """The sums of conj(c) v and of conj(c) c over responses, in integers. v is z, a noisy c s1, above the gap X^g w + c t - A z, a noisy c s2.
    A reply counts only if its gap is short, which shows that it answers c on this share and nonce."""
    def __init__(s): s.n, s.num, s.den = 0, np.zeros((L + K, 256), np.int64), np.zeros(256, np.int64)
    def add(s, A, t, c, z, w):
        gap, bar = centre(w + mul(c, t) - matvec(A, z), Q), conjugate(c)
        if R.size(gap) < 1 << 16: s.n, s.num, s.den = s.n + 1, s.num + mul(bar, np.concatenate([z, gap])), s.den + mul(bar, c[None])[0]
    def __add__(a, b): s = Sums(); s.n, s.num, s.den = a.n + b.n, a.num + b.num, a.den + b.den; return s
    def weight(s): return at_roots(s.den).real  # the sum of |c|^2 at each root: the true leak
    def estimate(s, ridge=0.0): return from_roots(at_roots(s.num) / (s.weight() + ridge))


@jit
def solve(m):
    """Solves a square system modulo q, with the right side in the last column. Rows are reduced only when they are read."""
    n = m.shape[0]
    for k in range(n):
        p = k
        while p < n and m[p, k] % Q == 0: p += 1
        if p == n: return np.zeros(n, np.int64)
        row, base, e, inv = m[p, k:] % Q, m[p, k] % Q, Q - 2, 1
        while e: inv, base, e = inv * base % Q if e & 1 else inv, base * base % Q, e >> 1
        m[p, k:] = m[k, k:]
        m[k, k:] = row = row * inv % Q
        for r in range(k + 1, n):
            f = m[r, k] % Q
            for j in range(n + 1 - k): m[r, k + j] -= f * row[j]
    x = np.zeros(n, np.int64)
    for k in range(n - 1, -1, -1): x[k] = (m[k, n] - (m[k, k + 1:n] * x[k + 1:] % Q).sum()) % Q
    return x


def enough():
    """The largest error, in steps of 0.002, at which the 1,280 surest of 1,536 Gaussian errors all round to zero in half of 2,000 trials."""
    e = np.random.default_rng(0).normal(size=(2000, 256 * K))
    def half(sigma):
        near = np.rint(e * sigma)
        order = np.argsort(np.abs(e * sigma - near), 1)[:, :256 * L]
        return (np.take_along_axis(near, order, 1) == 0).all(1).mean() >= 0.5
    return next(s / 1000 for s in range(240, 100, -2) if half(s / 1000))


def first_part(A, t, s2):
    """s1 from the 1,280 coefficients of an estimate of s2 that lie nearest to integers, by t = A s1 + s2."""
    near = np.rint(s2).astype(np.int64)
    surest = np.argsort(np.abs(s2 - near).ravel(), kind="stable")[:256 * L]
    rows = np.concatenate([np.stack([X(i, A[:, s]).ravel() for i in range(256)], 1) for s in range(L)], 1)
    return centre(solve(np.column_stack([rows[surest], (t - near).ravel()[surest]]) % Q).reshape(L, 256), Q)
