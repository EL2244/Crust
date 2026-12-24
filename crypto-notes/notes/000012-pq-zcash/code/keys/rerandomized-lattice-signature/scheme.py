# The scheme of Appendix A.1 at full size: key, shift, signature, encoding and verification. Not constant time.
# The matrix and all randomness come from numpy's generator with fixed seeds.
# Usage: python3 scheme.py [N [processes]] > scheme.out   (10 matrices per set, N spends each, default 400)
import hashlib
import sys
from collections import Counter
from math import comb
from multiprocessing import Pool

import numpy as np
from flint import nmod_poly

n, q, tau, M, T, TRIALS = 512, 12439554041857, 44, 9728, 428544, 64
gamma2, E0 = (q - 1) // (2 * M), q // T // 2
Delta = 2 * E0
#       name        k  l  eta  B          g      Z              omega
SETS = {'set I': (5, 5, 2, 5 * 2**17, 2**23, 9 * 2**21 - 1, 120),
        'set II': (6, 5, 2, 2**23, 2**27, 2**28 - 1, 140),
        'set III': (8, 7, 7, 2**22, 2**26, 2**27 - 1, 180)}

shake = lambda data, length: hashlib.shake_256(data).digest(length)
poly = lambda a: nmod_poly([int(x) % q for x in a], q)
RING = poly([1] + [0] * (n - 1) + [1])
byte_length = lambda values: ((values - 1).bit_length() + 7) // 8


def coefficients(p):
    out = np.zeros(n, dtype=np.int64)
    c = [int(x) for x in (p % RING).coeffs()]
    out[:len(c)] = c
    return out


def apply(A, x):
    """The product A x in R_q."""
    x = [poly(v) for v in x]
    return np.array([coefficients(sum((a * b for a, b in zip(row, x)), poly([]))) for row in A])


def times(c, x):
    """The product of a challenge with each entry of x, over the integers."""
    out = np.zeros_like(x)
    for i in np.nonzero(c)[0]:
        y = np.roll(x, i, axis=1)
        y[:, :i] *= -1
        out += c[i] * y
    return out


def nonzero_in_every_slot(z):
    """True if no root of x^n + 1 modulo q is a root of every entry of z."""
    common = RING
    for v in z:
        common = common.gcd(poly(v))
    return common.degree() == 0


def ch(digest):
    """ML-DSA's shuffle at degree 512. Each 16-bit word gives a position and a sign."""
    words = iter(np.frombuffer(shake(b'c' + digest, 4096), dtype='<u2'))
    c = np.zeros(n, dtype=np.int64)
    for i in range(n - tau, n):
        v = int(next(words))
        while v % n > i:
            v = int(next(words))
        c[i] = c[v % n]
        c[v % n] = 1 - 2 * (v >> 15)
    return c


def decompose(a):
    """HighBits and LowBits with M high parts."""
    a = a % q
    hi = (a + gamma2 - 1) // (2 * gamma2)
    lo = a - 2 * gamma2 * hi
    return np.where(hi == M, 0, hi), np.where(hi == M, lo - 1, lo)


def use_hint(h, v):
    hi, lo = decompose(v)
    return np.where(h, np.where(lo > 0, hi + 1, hi - 1) % M, hi)


def encode(rows, base):
    """Each polynomial as one integer in the given base."""
    out = b''
    for row in rows:
        v = 0
        for x in row[::-1]:
            v = v * base + int(x)
        out += v.to_bytes(byte_length(base**n), 'little')
    return out


def decode(data, base, count):
    size, rows = byte_length(base**n), []
    for i in range(count):
        v = int.from_bytes(data[i * size:(i + 1) * size], 'little')
        if v >= base**n:
            return None
        row = []
        for _ in range(n):
            v, x = divmod(v, base)
            row.append(x)
        rows.append(row)
    return np.array(rows, dtype=np.int64)


class Hints:
    """A set of at most omega positions, written as its rank: by size, then in the combinatorial number system."""

    def __init__(s, k, omega):
        s.k, s.start = k, [0]
        for i in range(omega + 1):
            s.start.append(s.start[-1] + comb(k * n, i))
        s.size = byte_length(s.start[-1])

    def encode(s, h):
        at = np.nonzero(h.ravel())[0]
        return (s.start[len(at)] + sum(comb(int(x), i + 1) for i, x in enumerate(at))).to_bytes(s.size, 'little')

    def decode(s, data):
        v = int.from_bytes(data, 'little')
        if v >= s.start[-1]:
            return None
        weight = max(i for i, x in enumerate(s.start) if x <= v)
        v -= s.start[weight]
        h, above = np.zeros(s.k * n, dtype=bool), s.k * n
        for i in range(weight, 0, -1):
            lo, hi = i - 1, above - 1
            while lo < hi:
                mid = (lo + hi + 1) // 2
                lo, hi = (mid, hi) if comb(mid, i) <= v else (lo, mid - 1)
            h[lo], above = True, lo
            v -= comb(lo, i)
        return h.reshape(s.k, n)


digest_message = lambda rk, m: shake(b'm' + shake(b't' + rk, 64) + m, 64)
H = lambda mu, w: shake(b'H' + mu + w.astype('<u2').tobytes(), 64)


class Scheme:
    def __init__(s, name, rng):
        s.k, s.l, s.eta, s.B, s.g, s.Z, s.omega = SETS[name]
        s.rng, s.hints, s.count = rng, Hints(s.k, s.omega), Counter()
        s.A = [[poly(rng.integers(0, q, n)) for _ in range(s.l)] for _ in range(s.k)]

    def key(s):
        s1, s2 = (s.rng.integers(-s.eta, s.eta + 1, (rows, n)) for rows in (s.l, s.k))
        return s1, s2, (apply(s.A, s1) + s2) % q

    def rand(s, t):
        while True:
            s.count['tries'] += 1
            r = s.rng.integers(-s.B, s.B, (s.l, n))
            t1 = (t + apply(s.A, r) + E0) % q // Delta
            if (t1 < T).all():
                return r, t1

    def sign(s, s1, s2, mu):
        beta = tau * s.eta
        for _ in range(TRIALS):
            s.count['trials'] += 1
            y = s.rng.integers(-s.g + 1, s.g + 1, (s.l, n))
            Ay = apply(s.A, y)
            digest = H(mu, decompose(Ay)[0])
            c = ch(digest)
            z = y + times(c, s1)
            if abs(z).max() < s.g - beta and abs(decompose(Ay - times(c, s2))[1]).max() < gamma2 - beta:
                return digest, z

    def shift(s, t, r, t1, digest, z):
        """The shifted signature, or None if the test Acc calls for a redraw."""
        c = ch(digest)
        z1 = z + times(c, r)
        w = decompose(apply(s.A, z) - times(c, t))[0]
        h = decompose(apply(s.A, z1) - times(c, t1 * Delta))[0] != w
        s.count['hints'] += int(h.sum())
        for reason, failed in (('redraw: range', lambda: abs(z1).max() > s.Z), ('redraw: hints', lambda: h.sum() > s.omega),
                               ('redraw: slot', lambda: not nonzero_in_every_slot(z1))):
            if failed():
                s.count[reason] += 1
                return None
        return digest + encode(z1 + s.Z, 2 * s.Z + 1) + s.hints.encode(h)

    def verify(s, rk, m, sig):
        end = 64 + s.l * byte_length((2 * s.Z + 1)**n)
        if len(sig) != end + s.hints.size or len(rk) != s.k * byte_length(T**n):
            return False
        t1, z1, h = decode(rk, T, s.k), decode(sig[64:end], 2 * s.Z + 1, s.l), s.hints.decode(sig[end:])
        if t1 is None or z1 is None or h is None:
            return False
        v = apply(s.A, z1 - s.Z) - times(ch(sig[:64]), t1 * Delta)
        return H(digest_message(rk, m), use_hint(h, v)) == sig[:64]


def run(job):
    name, spends, index = job
    k, l = SETS[name][:2]
    s = Scheme(name, np.random.default_rng([k, l, index]))
    for i in range(spends):
        if i % 20 == 0:
            s1, s2, t = s.key()
        s.count['attempts'] += 1
        r, t1 = s.rand(t)
        rk, m = encode(t1, T), s.rng.bytes(32)
        reply = s.sign(s1, s2, digest_message(rk, m))
        if reply is None:
            s.count['no reply'] += 1
            continue
        sig = s.shift(t, r, t1, *reply)
        if sig is None:
            continue
        s.count['verified' if s.verify(rk, m, sig) else 'refused'] += 1
        if i % 4 == 0:
            data = bytearray(rk + sig)
            data[int(s.rng.integers(len(data)))] ^= 1 << int(s.rng.integers(8))
            s.count['altered'] += 1
            s.count['altered and accepted'] += s.verify(bytes(data[:len(rk)]), m, bytes(data[len(rk):]))
        size = len(rk) + len(sig)
    return s.count, size


FIELDS = ('attempts', 'tries', 'trials', 'no reply', 'redraw: range', 'redraw: hints', 'redraw: slot',
          'verified', 'refused', 'altered', 'altered and accepted', 'hints')

if __name__ == '__main__':
    # The slot test refuses a vector whose entries share a root of x^n + 1.
    root = next(r for r in (pow(a, (q - 1) // (2 * n), q) for a in range(2, 100)) if pow(r, n, q) == q - 1)
    assert not nonzero_in_every_slot([[-root, 1], [0, -root, 1]]) and nonzero_in_every_slot([[-root, 1], [1]])
    spends = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 1) as pool:
        for name in SETS:
            out = pool.map(run, [(name, spends, j) for j in range(10)])
            count = sum((c for c, _ in out), Counter())
            print(f'{name}:', ', '.join(f'{f} {count[f]}' for f in FIELDS) + f', bytes {out[0][1]}', flush=True)
