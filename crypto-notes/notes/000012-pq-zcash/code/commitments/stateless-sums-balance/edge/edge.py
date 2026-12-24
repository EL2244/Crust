"""The lattice edge: keys, gadget sampler with rejection, Edge, Rec and the byte encoding.
Ring arithmetic is exact; samplers and the acceptance test use double precision."""
import ctypes, os
from hashlib import shake_128, shake_256
from itertools import product
from math import exp, log, log2, pi, sqrt
import numpy as np
from scipy.linalg import cholesky
from scipy.special import ndtr, ndtri
from params import ROWS, Set, theta

K = ctypes.CDLL(os.environ.get('EDGE_KERNELS', './kernels.so'))
K.klein_narrow.restype = ctypes.c_double
K.ans_encode.restype = ctypes.c_long
ptr, long_ = (lambda a: ctypes.c_void_p(a.ctypes.data)), ctypes.c_long


def frame(*parts):
    out = b''
    for p in parts:
        p = p if isinstance(p, bytes) else p.tobytes() if isinstance(p, np.ndarray) else repr(p).encode()
        out += len(p).to_bytes(4, 'little') + p
    return out


def digest(*parts):
    return shake_256(frame(*parts)).digest(32)


def words(n, *parts):
    return np.frombuffer(shake_128(frame(*parts)).digest(8 * n), dtype='<u8')


def unit(n, *parts):
    return ((words(n, *parts) >> np.uint64(11)).astype(float) + 0.5) / 2.0 ** 53


def centred_gaussian(s, u):
    r = int(13 * s) + 1
    c = np.cumsum(np.exp(-np.arange(-r, r + 1) ** 2 / (2 * s * s)))
    return np.minimum(np.searchsorted(c, u * c[-1], side='right'), 2 * r) - r


class Params(Set):
    """A parameter set with its setup. omit names the bindings that are switched off: 'encoding', 'widths',
    'setup' (left out of par) and 'partner' (second key digest left out of the session hash)."""

    def __init__(self, row, omit=(), shift=0, scale=1.0, setup=0):
        super().__init__(row)
        d, k, l = self.d, self.k, self.l
        self.omit, self.shift = omit, shift
        self.s1, self.s2 = scale * self.s1, scale * self.s2
        self.tw = np.exp(1j * pi * np.arange(d) / d)
        self.twL = np.exp(1j * pi * np.arange(self.L) / self.L)
        self.a = self.uniform((k, k), 'a', row)
        self.M = self.uniform((self.t, k, k), 'M', row, setup)
        self.fa, self.fM = self.limbs(self.a), self.limbs(self.M)
        self.steps = np.array([self.step1] * k + [self.step2] * (l * k))[:, None]
        named = {'encoding': shift, 'widths': (self.s1, self.s2, self.tau, self.g[1], self.g[-1]), 'setup': self.M}
        self.par = digest('par', 'net', 'ver', 'sampler', ROWS[row], self.gen, self.a,
                          *[v for name, v in named.items() if name not in omit])
        self.basis = np.kron(np.eye(k), (self.b * np.eye(l) - np.eye(l, k=-1))[:, ::-1])  # b e_l, then b e_j - e_(j+1)
        self.coder()

    def uniform(self, shape, *parts):
        return (words(int(np.prod(shape)) * self.d, *parts) % np.uint64(self.q)).astype(np.int64).reshape(*shape, -1)

    def fft(self, x):
        return np.fft.fft(x * self.tw, axis=-1)

    def ifft(self, f):
        return (np.fft.ifft(f, axis=-1) * self.tw.conj()).real

    def limbs(self, A):
        return [self.fft((A >> s) & 2047) for s in range(0, self.q.bit_length(), 11)]

    def mul(self, fA, v, spec='ijd,jd->id'):
        """Exact product modulo q of a matrix given by limbs and a vector with entries below 2^21 in size."""
        lo = ((v + 512) & 1023) - 512
        out = 0
        for part in ((v - lo) >> 10, lo):
            acc = 0
            if part.any():
                f = self.fft(part)
                for g in reversed(fA):
                    acc = (acc * 2048 + np.rint(self.ifft(np.einsum(spec, g, f))).astype(np.int64)) % self.q
            out = (out * 1024 + acc) % self.q
        return out

    def dot(self, u, v, spec):
        """The t values pi(u^T v) modulo q in one row, for u modulo q and short v. One of the two has t parts."""
        return self.mul(self.limbs(u), v, spec)[:, ::self.d // self.L].ravel()

    def centre(self, x):
        return (x + self.q // 2) % self.q - self.q // 2

    def expand(self, F):
        """Integer-indexed matrix of a ring matrix given by its embeddings."""
        d, r = self.d, F.shape[0]
        h = self.ifft(F)
        h = np.concatenate([-h, h], axis=-1)
        idx = d + np.arange(d)[:, None] - np.arange(d)[None, :]
        out = np.zeros((r * d, r * d))
        for i in range(r):
            for j in range(i + 1):
                out[i * d:(i + 1) * d, j * d:(j + 1) * d] = h[i, j][idx]
        return out

    def norms(self, v):
        """Spectral norm and largest column norm of the matrix that stacks pi[v_k^T] for the parts v_k of v."""
        c = v.reshape(len(v), -1, self.L, self.d // self.L).swapaxes(2, 3).reshape(len(v), -1, self.L).astype(float)
        f = np.fft.fft(c * self.twL, axis=-1)
        return sqrt(np.linalg.eigvalsh(np.einsum('ice,jce->eij', f, f.conj())).max()), sqrt((c * c).sum((0, 2)).max())

    def acc(self, e, w):
        s, c = self.norms(np.concatenate([e, w], axis=1))
        return s <= self.BG and c <= self.BG / sqrt(6)

    def add(self, r, s):
        """The group law on payloads: a 64-bit word, or a vector of digits."""
        return (r + s) % (self.p or 2 ** 64)

    def enc(self, r):
        """Integer and fractional parts of the encoding. For a word, q r 2^j / 2^64, each L/64 times."""
        if self.p:
            whole, rest = np.divmod(self.q * (r.reshape(-1, len(self.gen)) @ self.gen % self.p).ravel(), self.p)
            return whole, rest / self.p
        v = [divmod(self.q * ((r << ((j + self.shift) % 64)) % 2 ** 64), 2 ** 64) for j in range(64)]
        rep = self.L // 64
        return np.tile([x for x, _ in v], rep), np.tile([y / 2 ** 64 for _, y in v], rep)

    def dec(self, y):
        """Digits: the nearest codeword among those within the window. A word: from j = 63 down, the bit whose
        copies lie nearer on the circle."""
        if self.p:
            (a, b), p, out = self.gen.shape, self.p, []
            tries = np.array(list(product(range(-self.window(), self.window() + 1), repeat=a)))
            shifts = tries @ self.gen
            for block in y.reshape(-1, b) * (p / self.q):
                near = np.rint(block[:a]).astype(np.int64)
                x = (block - near @ self.gen - shifts + p / 2) % p - p / 2
                out.append((near + tries[(x * x).sum(1).argmin()]) % p)
            return np.concatenate(out)
        y, r = np.roll(y.reshape(-1, 64), self.shift, axis=1), 0
        for j in range(63, -1, -1):
            x = (y[:, j] / self.q - ((r << j) % 2 ** 64) / 2 ** 64 + 0.5) % 1 - 0.5
            r |= int(abs(x).mean() > 0.25) << (63 - j)
        return r

    def target(self, sid, own, partner):
        return self.uniform((self.t, self.k), 'H', self.par, sid, own, b'' if 'partner' in self.omit else partner)

    def coder(self):
        """Each number is a high symbol and raw low bits; the high symbols of w follow a Gaussian table."""
        n, l, cum, segs = self.n, self.l, [], []
        for s, cnt in self.t * ((self.s1, n), (self.s2, l * n)):
            r = max(0, int(log2(s / 12)))
            h = int(13 * s / 2 ** r) + 1
            p = np.diff(ndtr((np.arange(-h, h + 1) * 2 ** r - 0.5) / s))
            f = np.maximum(1, (p * (2 ** 24 - 2 * h)).astype(np.int64))
            f[h] += 2 ** 24 - f.sum()
            segs.append((cnt, r, h << r, 0, len(cum), 2 * h))
            cum += [0] + list(np.cumsum(f))
        for top, cnt in ((self.q // self.step1 + 2, n), (self.q // self.step2 + 2, l * n),
                         (self.levels, self.t * self.L)):
            r = max(0, int(log2(top)) - 11)
            hi = -(-top >> r)
            segs.append((cnt, r, 0, 2 ** 24 // hi, 0, hi))
        col = lambda i: np.concatenate([np.full(s[0], s[i], dtype=np.int64) for s in segs])
        self.raw, self.bias, self.cum = col(1), col(2), np.array(cum, dtype=np.int64)
        self.cstep = np.concatenate([col(3), 2 ** 24 >> self.raw])
        self.coff = np.concatenate([col(4), 0 * self.raw])
        self.clen = np.concatenate([col(5), 1 << self.raw])

    def pack(self, w, d, y):
        x = np.concatenate([w.ravel(), d.ravel(), y]) + self.bias
        s = np.concatenate([x >> self.raw, x & ((1 << self.raw) - 1)])
        assert (s >= 0).all() and (s < self.clen).all()
        i = np.where(self.cstep == 0, self.coff + s, 0)
        start = np.where(self.cstep == 0, self.cum[i], s * self.cstep)
        freq = np.where(self.cstep == 0, self.cum[i + 1] - self.cum[i], self.cstep)
        buf = np.zeros(4 * len(s), dtype=np.uint8)
        return buf[:K.ans_encode(ptr(start), ptr(freq), long_(len(s)), ptr(buf), long_(len(buf)))].tobytes()

    def unpack(self, msg):
        """(w, d, y), with d and y lifted to residues modulo q."""
        s, buf = np.zeros(len(self.cstep), dtype=np.int64), np.frombuffer(msg, dtype=np.uint8)
        if not K.ans_decode(ptr(buf), long_(len(buf)), ptr(self.cstep), ptr(self.coff), ptr(self.clen),
                            ptr(self.cum), long_(len(s)), ptr(s)):
            raise ValueError('malformed message')
        h, m = len(s) // 2, (self.l + 1) * self.n
        x = (s[:h] << self.raw) + s[h:] - self.bias
        w, d, y = np.split(x, [self.t * m, (self.t + 1) * m])
        return (w.reshape(self.t, -1, self.d), d.reshape(-1, self.d) * self.steps % self.q,
                (y * self.q + self.levels // 2) // self.levels)


class Public:
    """The key B = [a | B'], from B'."""

    def __init__(self, pp, B1):
        if B1.shape != (pp.k, pp.l * pp.k, pp.d) or (B1 < 0).any() or (B1 >= pp.q).any():
            raise ValueError('non-canonical key')
        self.B1, self.dig = B1, digest('key', B1)
        self.f = [np.concatenate(x, axis=1) for x in zip(pp.fa, pp.limbs(B1))]


def gram_factor(pp, fT):
    """Cholesky factor of the Gram matrix of the gadget basis under T^T T / s1^2 + I / s2^2, and that form."""
    form = np.einsum('ijd,ikd->jkd', fT.conj(), fT) / pp.s1 ** 2 + np.eye(fT.shape[1])[:, :, None] / pp.s2 ** 2
    gram = np.einsum('ja,jkd,kb->abd', pp.basis, form, pp.basis, optimize=True)
    return cholesky(pp.expand(gram).T, overwrite_a=True, check_finite=False).T, form


class Key:
    def __init__(self, pp, seed, nonce):
        k, l, d = pp.k, pp.l, pp.d
        self.pp, self.coin = pp, digest('coin', seed, pp.par, nonce)
        T = self.T = centred_gaussian(pp.sT, unit(2 * k * l * k * d, 'T', seed, pp.par, nonce)).reshape(2 * k, l * k, d)
        B1 = -T[:k] - pp.mul(pp.fa, T[k:], 'ijd,jcd->icd')
        B1[:, :, 0] += pp.P * np.kron(np.eye(k, dtype=np.int64), pp.b ** np.arange(l)[None, :])
        self.pk = Public(pp, B1 % pp.q)
        fT = self.fT = pp.fft(T)
        cov = np.einsum('ijd,kjd->ikd', fT, fT.conj()) * pp.s2 ** 2 + np.eye(2 * k)[:, :, None] * pp.s1 ** 2
        self.Lp = cholesky(pp.expand(cov).T, overwrite_a=True, check_finite=False).T
        self.Lz, self.form = gram_factor(pp, fT)
        assert self.Lp.flags.c_contiguous and self.Lz.flags.c_contiguous
        s = 1 / np.diag(self.Lz)
        self.Mr = exp(np.log(theta(s)).sum())
        self.log_mass = np.log(sqrt(2 * pi) * s * theta(s)).sum()

    def pre(self, y, *coins):
        pp = self.pp
        n, k, l, d = pp.n, pp.k, pp.l, pp.d
        u = unit((2 + l) * n + 1, *coins)
        g, p = ndtri(u[:2 * n]), np.zeros((2 * k, d), dtype=np.int64)
        K.klein_wide(ptr(self.Lp), long_(2 * n), ptr(g), ptr(p))
        r = (y - p[:k] - pp.mul(pp.fa, p[k:])) % pp.q
        eps = (r + pp.P // 2) % pp.P - pp.P // 2
        v = (r - eps) // pp.P % pp.b ** l
        z0 = np.stack([v // pp.b ** j % pp.b for j in range(l)], axis=1).reshape(l * k, d)
        rhs = -np.einsum('ijd,id->jd', self.fT.conj(), pp.fft(p)) / pp.s1 ** 2 \
            - np.einsum('jkd,kd->jd', self.form, pp.fft(z0))
        t, c = np.ascontiguousarray(pp.basis.T @ pp.ifft(rhs)), np.zeros((l * k, d), dtype=np.int64)
        lg = K.klein_narrow(ptr(self.Lz), long_(l * n), ptr(t), ptr(u[2 * n:]), ptr(c))
        if log(u[-1]) > lg - self.log_mass:
            return None
        z = z0 + pp.basis.astype(np.int64) @ c
        x = p + np.rint(pp.ifft(np.einsum('ijd,jd->id', self.fT, pp.fft(z)))).astype(np.int64)
        return x[:k] + eps, np.vstack([x[k:], z])


def sign(sid, own, partner):
    lo, hi = sorted((own, partner))
    return 1 if (digest('sign', sid, lo, hi)[0] & 1) == (own == lo) else -1


def edge(sk, pk, sid, r, log_to=None):
    pp, own = sk.pp, sk.pk.dig
    if pk.dig == own:
        raise ValueError('own key')
    k, d, q, t, size = pp.k, pp.d, pp.q, pp.t, pp.t * pp.L
    sg, coins = sign(sid, own, pk.dig), digest('prf', sk.coin, pp.par, sid, own, pk.dig)
    ua, ub, passes, drawn = pp.target(sid, own, pk.dig), pp.target(sid, pk.dig, own), 0, 0
    while True:
        passes += 1
        fresh = centred_gaussian(pp.tau, unit((1 + t) * pp.n, coins, 's', passes)).reshape(1 + t, k, d)
        s, out = fresh[0], []
        y = (ua - pp.mul(pp.fM, s, 'tijd,jd->tid' if sg > 0 else 'tjid,jd->tid') - fresh[1:]) % q
        for i in range(t):  # each call has its own randomness, so the pass may end at the first abort
            out.append(sk.pre(y[i], coins, 'pre', passes, i))
            if out[-1] is None:
                break
        else:
            drawn += 1
            e, w = (np.stack(x) for x in zip(*out))
            if log_to is not None:
                log_to.extend(zip(y, e, w))
            if pp.acc(e, w):
                break
    f = centred_gaussian(pp.tau, unit(w[0].size, coins, 'f')).reshape(-1, d)
    g = np.rint(pp.g[sg] * ndtri(unit(size, coins, 'g'))).astype(np.int64)
    whole, frac = pp.enc(r)
    delta, u = np.zeros(size, dtype=np.int64), unit(size, coins, 'delta')
    K.draw_many(ctypes.c_double(4.0), ptr(frac), ptr(u), long_(size), ptr(delta))
    dd = (pp.mul(pk.f, s, 'jid,jd->id') + f) % q
    yy = (sg * pp.dot(ub, s, 'tjd,jd->td') + g + whole + delta) % q
    msg = pp.pack(w, (dd + pp.steps // 2) // pp.steps, (yy * pp.levels + q // 2) // q % pp.levels)
    return msg, passes, drawn


def combine(pp, sid, da, ma, db, mb):
    """y_i + y_j - cor."""
    (wi, di, yi), (wj, dj, yj) = (pp.unpack(m) for m in ((ma, mb) if sign(sid, da, db) > 0 else (mb, ma)))
    return (yi + yj - pp.dot(di, wj, 'jd,tjd->td') + pp.dot(dj, wi, 'jd,tjd->td')) % pp.q


def rec(pp, sid, da, ma, db, mb):
    return pp.dec(combine(pp, sid, da, ma, db, mb))
