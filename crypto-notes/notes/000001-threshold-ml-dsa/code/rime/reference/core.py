"""What all parties share: encodings, hashes, the sampler, pieces and shares, the key check, the accept test,
steering and combining. Integers are exact; where a value can pass 63 bits, the code uses Python integers."""
from functools import cache, lru_cache, reduce
from itertools import combinations
from math import factorial, isqrt
from types import SimpleNamespace as Record

import numpy as np

import fips
from fips import pack, q, unpack
from suites import CHECK


class Abort(Exception):
    """A test failed. party is the sender of a signed entry that failed it, or of a value at the coordinator of a session, or 0."""

    def __init__(self, why, party=0):
        super().__init__(why)
        self.party = party


def require(condition, why, party=0):
    if not condition:
        raise Abort(why, party)


# Encodings.

def le(x, size): return x.to_bytes(size, "little")
def num(b): return int.from_bytes(b, "little")
def xor(x, *ys): return le(reduce(int.__xor__, map(num, ys), num(x)), len(x))
def split(x, size): return [x[i:i + size] for i in range(0, len(x), size)]
def set_code(parties): return le(sum(1 << i - 1 for i in parties), 2)
def pack_mod_q(v): return pack(v, 23)
def big(x): return np.asarray(x).astype(object)  # Python integers, which do not overflow


@cache
def subsets(N, size):
    """The sets of this many parties, as rising tuples, in the order of their codes."""
    return sorted(combinations(range(1, N + 1), size), key=lambda U: num(set_code(U)))


class Reader:
    """A cursor on received bytes. A decoder accepts one encoding and one length."""

    def __init__(self, data): self.data, self.at = data, 0

    def take(self, count):
        require(self.at + count <= len(self.data), "too short")
        self.at += count
        return self.data[self.at - count:self.at]

    def number(self, count): return num(self.take(count))
    def rest(self): return self.take(len(self.data) - self.at)
    def done(self): require(self.at == len(self.data), "too long")

    def signers(self, P, i):
        code = self.take(2)
        S = tuple(j for j in range(1, 17) if num(code) >> j - 1 & 1)
        require(len(S) == P.T and max(S) <= P.N and i in S, "not a signer set of this party")
        return S

    def mod_q(self, count):
        v = unpack(self.take(23 * count // 8), 23)
        require((v < q).all(), "a value is not below q")
        return v

    def codes(self, bits, count):
        v = unpack(self.take((bits * count + 7) // 8), bits)
        require(not v[count:].any(), "padding bits are set")
        return v[:count]


# Hashes. An input is a head of 64 bytes, then each part with its length, so no two uses share an input.

def framed(head, parts, size):
    data = head.ljust(64, b"\0") + b"".join(le(len(x), 8) + x for x in parts)
    return fips.shake256(data).read(size)


def keygen_head(tag): return b"rime/keygen/" + tag
def suite_head(suite, tag): return suite.head + tag
def HK(tag, parts, size=64): return framed(keygen_head(tag), parts, size)
def H(P, tag, parts, size=64): return framed(suite_head(P.suite, tag), parts, size)


# F is a keyed function: a key of 32 bytes, a purpose, a counter and a label of 64 bytes give 136 bytes.
ID, NONCE, MASK, TAG, COIN, PIECE, SEED, BLUR, ESTIMATE = 1, 2, 3, 4, 5, 7, 8, 9, 10


def F(key, purpose, counter, label):
    return fips.kmacxof256(key, le(purpose, 1) + le(counter, 4) + label, b"rime").read(136)


def pair_number(i, j): return 2**8 * min(i, j) + 2**20 * max(i, j)


# Polynomials. Products are negacyclic and over the integers.

def rotate(x, e):
    """X^e times each polynomial of x, for e in [0, 512)."""
    rows, shift = x.reshape(-1, 256), e % 256
    return (1 - 2 * (e // 256)) * np.concatenate([-rows[:, 256 - shift:], rows[:, :256 - shift]], 1).flatten()


_SHIFTS = 256 + np.arange(256) - np.arange(256).reshape(-1, 1)


def times(c, x):
    """c times each polynomial of x. Floating point is exact while the sums stay below 2^53."""
    top = int(np.abs(c).sum()) * int(np.abs(x).max())
    assert top < 2**63
    kind = np.float64 if top < 2**53 else np.int64
    return (x.reshape(-1, 256).astype(kind) @ np.concatenate([-c, c]).astype(kind)[_SHIFTS]).astype(np.int64).flatten()


def conj(c): return np.concatenate([c[:1], -c[:0:-1]])  # c(X^-1)
def centred(x): return (x + (q - 1) // 2) % q - (q - 1) // 2
def dot(x, y): return int(big(x) @ big(y))


def image(P, rho, x):
    """A x1 + x2 mod q."""
    return (fips.times_a(fips.expand_a(P.suite.level, rho), x[:P.n1]) + x[P.n1:]) % q


# The sampler. A value is a signed size from an alias table, times 2^j, plus sums of fair bits on j lower levels.
# The table corrects for the fair bits, so that the sum is close to a discrete Gaussian of variance top / den.

THETA = [26000000, 750000, 75000, 15500, 5200, 1950, 920, 600, 360, 260, 0]
TAN = [1, 2, 16, 272, 7936, 353792, 22368256, 1903757312, 209865342976, 29088885112832]
ONE = 2**256


def mul(a, b): return a * b >> 256


def ladder(top, den):
    """The number of fair bits on each level."""
    j = min(j for j in range(13) if top <= 496 * 4**j * den)
    m = [min(k for k in range(4, 15) if top >= THETA[k - 4] * (4**l + 2) * den) for l in range(j)]
    return [m[l] + (l == 0) * (m[l] % 2) for l in range(j)]


def weights(top, den):
    """The distribution of the size, in units of 2^-104: a Gaussian times a series of Hermite polynomials."""
    m = ladder(top, den)
    j = len(m)
    A = [sum(m[l] * 4**(r * l) for l in range(j)) for r in range(11)]
    w = ONE * den * 4**(j + 1) // (4 * top - den * A[1])
    c = {r: ONE * TAN[r - 1] * A[r] // (factorial(2 * r) * 4**(r * (j + 1))) for r in range(2, 11)}
    d = [ONE, 0]
    for n in range(2, 11):
        d.append(sum(r * mul(c[r], d[n - r]) for r in range(2, n + 1)) // n)
    a = u = ONE
    for i in range(1, 81):
        u = -mul(u, w) // (2 * i)
        a += u
    e, b, p = ONE, mul(a, a), [0] * 256
    for y in range(256):
        if y**2 * 4**j * den > 144 * top:
            break
        h0, h1, s = ONE, y * w, ONE
        for n in range(1, 20):
            h0, h1 = h1, mul(y * h1 - n * h0, w)
            if n % 2:
                s += (-1)**((n + 1) // 2) * mul(d[(n + 1) // 2], h1)
        p[y] = mul(e, s) * (2 if y else 1)
        e, a = mul(e, a), mul(a, b)
    rest = [x * 2**104 // sum(p) for x in p[1:]]
    return [2**104 - sum(rest)] + rest


@cache
def table(top, den):
    """256 thresholds of 96 bits and 256 aliases (Walker's method)."""
    n, threshold, alias = weights(top, den), [0] * 256, list(range(256))
    small = [i for i in range(256) if n[i] < 2**96]
    large = [i for i in range(256) if n[i] >= 2**96]
    while small:
        s, k = small.pop(), large.pop()
        threshold[s], alias[s] = n[s], k
        n[k] -= 2**96 - n[s]
        (small if n[k] < 2**96 else large).append(k)
    return threshold, alias


def sample(P, key, purpose, label, var1, var2):
    """A vector of n1 + n2 values at the variances var1 and var2, each a fraction (top, den), or None."""
    return sample_from(P, b"".join(F(key, purpose, counter, label) for counter in range((P.n1 + P.n2) // 512 * 64)), var1, var2)


def sample_from(P, data, var1, var2):
    """The data are 64 strings. String i gives value i of each lane of 64 coefficients. A string holds, lane by lane,
    8 bits of cell, a sign and the 36 high bits of a threshold test; then three pools from which each lane takes its
    60 low bits; then the fair bits. The pools are independent enough for three ties of high bits in a string, so
    four ties give None (chance below 2^-120, and 2^-119 at ML-DSA-87).
    """
    G, G1 = (P.n1 + P.n2) // 64, P.n1 // 64
    X = np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little").reshape(64, -1).astype(np.int64)

    def field(at, shifts, lanes):
        """Sums of bits that lie lanes apart, each moved up by its shift."""
        return np.einsum("srg,r->sg", X[:, at:at + len(shifts) * lanes].reshape(64, len(shifts), lanes), 1 << np.array(shifts, np.int64))

    cell, sign, high = field(0, range(8), G), X[:, 8 * G:9 * G], field(9 * G, range(36), G)
    lane, place = np.arange(G).reshape(-1, 1), np.arange(60)
    low = (X[:, None, 45 * G + place] ^ X[:, 45 * G + 60 + lane + place] ^ X[:, 46 * G + 119 + 2 * lane + place]) @ (1 << place)
    parts, ties, at = [], 0, 48 * G + 177
    for variance, lanes in ((var1, slice(0, G1)), (var2, slice(G1, G))):
        threshold, alias = table(*variance)
        levels = [l for l, count in enumerate(ladder(*variance)) for _ in range(count)]
        c, count = cell[:, lanes], lanes.stop - lanes.start
        top, bottom = np.array([x >> 60 for x in threshold])[c], np.array([x % 2**60 for x in threshold])[c]
        tie = high[:, lanes] == top
        size = np.where((high[:, lanes] < top) | tie & (low[:, lanes] < bottom), c, np.array(alias)[c])
        fair = field(at, levels, count) - sum(1 << l for l in levels) // 2
        parts.append((size << len(ladder(*variance))) * (1 - 2 * sign[:, lanes]) + fair)
        ties, at = ties + tie.sum(1), at + count * len(levels)
    return None if ties.max() >= 4 else np.concatenate(parts, 1).T.flatten()


def uniform(P, key, label):
    """Coefficients uniform in [-eta, eta], by FIPS 204's rule on half-bytes, from four blocks of F a polynomial."""
    out = []
    for m in range(P.dsa.l + P.dsa.k):
        kept = fips.coefficients(P.dsa.eta, unpack(b"".join(F(key, PIECE, 4 * m + b, label) for b in range(4)), 4))
        if len(kept) < 256:
            return None
        out.append(kept[:256])
    return np.concatenate(out)


def mask(P, key, i, j, label):
    """n1 values mod q from the key of parties i and j, each from 80 bits."""
    data = b"".join(F(key, MASK, pair_number(i, j) + b, label)[:130] for b in range((P.n1 + 12) // 13))
    low, high = unpack(data, 40).reshape(-1, 2)[:P.n1].T
    return (high % q * (2**40 % q) + low) % q


# Pieces and shares. Each set U of T - 1 parties indexes a piece, which all parties outside U hold.

def dealer(P, U): return min(i for i in range(1, P.N + 1) if i not in U)
def held(P, i): return [U for U in subsets(P.N, P.T - 1) if i not in U]
def dealt(P, i): return [U for U in held(P, i) if dealer(P, U) == i]
def common(P, i, j): return [U for U in held(P, i) if j not in U]
def scale(P, s): return np.concatenate([s[:P.n1], 4 * s[P.n1:]])


def piece(P, seed, sid, U):
    """The piece of U, or None. A Gaussian piece at N = T is drawn again until the key check passes."""
    key = H(P, b"piece/key", [seed, sid, set_code(U)], 32)
    for r in range(64):
        label = H(P, b"piece", [sid, set_code(U), le(r, 1)])
        if P.suite.stock:
            return uniform(P, key, label)
        s = sample(P, key, PIECE, label, (P.vp[0], 256), (P.vp[1], 256))
        if s is None or P.N > P.T or key_check(P, P.places[0], scale(P, s)):
            return s


def weight(P, i, S, U):
    """L times the fraction of piece U that signer i uses: an even split, or all to the least holder in the open form."""
    holders = [j for j in S if j not in U][:2 if P.form == "clear" else None]  # clear form: the two least holders
    return int(i == holders[0]) if P.form == "open" else P.L // len(holders) * (i in holders)


def share(P, pieces, i, S):
    """(L s1, 4 L s2) of signer i in S. The shares of S sum to this scaling of the key."""
    return scale(P, sum(weight(P, i, S, U) * pieces[U] for U in held(P, i)))


def share_image(P, images, i, S): return sum(weight(P, i, S, U) * images[U] for U in held(P, i)) % q


def residual(P, pieces, estimates, i, S):
    """The share less what the noisy estimates predict. With no estimates it is the share."""
    guess = sum(P.estimate[2 + (j in S) + 3 * (j == i)] * g for j, g in estimates.items())
    return share(P, pieces, i, S) - (guess >> 16)


# The key check bounds the length of c s over challenges c: always, and through its moment generating function.

CUT = [738, 681, 645, 619, 597, 580, 564, 551, 539, 528, 518, 508, 500, 491, 484, 476, 469, 463, 457, 451,
       445, 439, 434, 429, 424, 419, 414, 409, 405, 401, 396, 392, 388, 384, 380, 377, 373, 369, 366, 362,
       359, 356, 352, 349, 346, 343, 340, 337, 334, 331, 328, 325, 322, 320, 317, 314, 312, 309, 306]


def psi(u):
    """An upper bound on 2 (cosh u - 1) / u^2 in units of 2^-30, for u in these units."""
    x, p = (u * u >> 30) + 1, 2**31
    for j in range(24, 0, -1):
        p = 2**30 + (((x * p >> 30) + 1) * (2**40 // ((2 * j + 1) * (2 * j + 2)) + 1) >> 40) + 1
    return p


def log_mgf(tau, a):
    """A bound on ln E exp(c^T [u] c) over uniform challenges, where u = a + conj(a) has the 127 coefficients a.
    Each step takes one coefficient of c out and moves the form. None if a value leaves its range."""
    bound = 0
    for k in range(tau, 1, -1):
        if max(abs(a)) > 2**27:
            return None
        f = np.concatenate([[0], a, [0] * 128]).astype(np.int64)
        f = f + conj(f)
        square = big(times(f, f)[:128])
        cut = 2 * isqrt(square[0] // 255) * CUT[k - 2] >> 8
        over = 2 * abs(a) - cut
        eta = (k - 1) * cut + 2 * sum(over[over > 0])
        if eta > 2**33:
            return None
        r = (2 * psi(eta) * (2**40 // (257 - k) + 1) >> 40) + 1
        bound += (k - 1) * ((r * square[0] >> 60) + 1)
        a = a + (r * square[1:] >> 60)
    return bound


def key_check(P, place, s):
    if P.shape:
        import shaped
        return shaped.key_check(P, place, s)
    if s.min() < -2**place.nb or s.max() >= 2**place.nb:
        return False
    gram = sum((1 + (256 * l >= P.n1)) * times(conj(f), f) for l, f in enumerate(split(s, 256)))
    u = big(gram[:128]) * (2**88 // place.nom) >> 48
    mean, cross = (P.dsa.tau * u[0] >> 10) + 1, dot(u[1:], u[1:])
    if P.mixes:  # the worst challenge alone
        room = 2**10 * P.off - mean
        return room > 0 and 4 * P.filter * cross >> 20 < room**2
    bound, (factor, cap, _) = log_mgf(P.dsa.tau, P.tilt * u[1:] >> 10), CHECK[P.suite.level]
    return bound is not None and P.off + P.tilt * mean + bound <= 0 and 2 * factor * cross >> 20 < (cap * 2**30 - mean)**2


# The accept test. For v = c s / L it holds with chance min(1, phi(y + v) / (M phi(y))) = min(1, exp(-E / Z)).

@cache
def powers(z, count, shift):
    """Entry j is about 2^(256 - shift) exp(-2^j / z), rounded down."""
    p, u, out = ONE, ONE, []
    for i in range(1, 9):
        u = -u // (z * i)
        p += u
    p -= 32
    for j in range(count):
        out.append(p >> shift)
        p = mul(p, p)
    return out


def exponent(P, place, c, s, y):
    """E, and the squared length Q of c s in the same units."""
    v, n1 = times(c, s), P.n1
    Q = dot(v, v) + dot(v[n1:], v[n1:])
    return 2 * P.L * (dot(y[:n1], v[:n1]) + 8 * dot(y[n1:], v[n1:])) + Q + place.lnMZ, Q


def accept(P, c, s, y, coins):
    """One 64-bit coin for each set bit of E."""
    E, thresholds = exponent(P, P.places[0], c, s, y)[0], powers(P.places[0].Z, 64, 192)
    return E <= 0 or all(coins[j] < thresholds[j] for j in range(64) if E >> j & 1)


# Commitments travel as ten bits a coefficient under a pad, and are added before they open.

def pad_bits(P): return 10 if P.cells else (1023 * P.T).bit_length()  # the open form carries, and needs more bits
def top_bits(P, w): return w + (w >> 10) * P.cells >> 13  # sums of cells wrap mod 1,024 as sums of values wrap mod q


def opened(P, total, pads):
    """The summed commitment of each attempt, up to rounding."""
    x = (total - sum(pads)) % 2**pad_bits(P)
    return split(((2 * x + P.T) * (q if P.cells else 2**23) >> 11) % q, P.n2)


# Steering picks a public offset, a string w1 and so a challenge. It reads public values alone.

def phase(x): return (x * 2**16 + q // 2) // q % 2**16  # the fraction of q, in 16 bits
def coarse(v): return (v + 8 >> 4) % 256  # the place inside a bucket of HighBits, in 8 bits
def excess(r, x): return np.maximum(r - np.abs(x), 0)


@lru_cache(8)
def columns(level, rho):
    """The phases of A's first two columns, and the coarse phases of each rotation of the first."""
    a0, a1 = (phase(fips.ntt_inverse(fips.expand_a(level, rho)[:, s])) for s in (0, 1))
    return a0, a1, np.array([coarse(rotate(a0, e)) for e in range(512)], np.int16)


@lru_cache(1024)
def _best_offset(P, rho, w):
    a0, a1, rotations = columns(P.suite.level, rho)
    w = phase(np.frombuffer(w, np.int64))
    r = (isqrt(P.hid**2 + P.dsa.tau * 2**26 // 12) * 24 // 10 * 4096 + q // 2) // q
    scores = []
    for e1 in range(8):
        near = excess(r, (rotations + coarse(w + rotate(a1, e1)).astype(np.int16)) % 256 - 128).astype(np.float32)
        scores.append(np.einsum("ep,ep->e", near, near))  # each sum stays below 2^24, so it is exact
    index = int(np.argmin(np.concatenate(scores)))
    return index, w + rotate(a1, index // 512) + rotate(a0, index % 512)


def best_offset(g, w):
    """The first of 4,096 offsets (X^e0, X^e1, 0, ...) that keeps w + A offset farthest from the edges of the buckets,
    as the index e0 + 512 e1, and the phases of the shifted sum."""
    return _best_offset(g.P, g.rho, w.tobytes())


def passes_filter(P, c): return int((times(c, conj(c))[1:128]**2).sum()) <= P.filter


def steer(g, mu, w):
    """The pick for the summed commitment w: offset, w1, ctilde and c, or None if no challenge passes the filter."""
    P, (index, v) = g.P, best_offset(g, w)
    v = (v + 2048) % 2**16
    inside, best = 8 * (v % 4096 - 2048), None
    nearest = np.argsort(-np.abs(inside), kind="stable")[:P.moves]
    t0 = (fips.power2round(g.t)[1] * 2**19 + q // 2) // q
    r = P.hid * 24 // 10 * 2**19 // q
    for choice in range(2**P.moves):
        moved = np.zeros(P.n2, np.int64)
        for e, p in enumerate(nearest):
            moved[p] = (choice >> e & 1) * (1 if inside[p] >= 0 else -1)
        w1 = ((v >> 12) + moved) % 16
        ctilde = fips.shake256(mu + fips.w1_encode(w1)).read(P.dsa.ctilde)
        c = fips.sample_in_ball(P.suite.level, ctilde)
        margin = 16384 - np.abs((inside - 32768 * moved + times(c, t0) + 32768) % 2**16 - 32768)
        cost = (excess(r, margin) >> 2)**2
        score = int(np.where(margin >= 0, cost, 2 * (r >> 2)**2 - cost).sum())
        if passes_filter(P, c) and (best is None or score < best.score):
            best = Record(score=score, w1=w1, ctilde=ctilde, c=c)
    if best:
        best.index, best.offset = index, np.zeros(P.n1, np.int64)
        best.offset[:512] = np.concatenate([rotate(np.eye(1, 256, dtype=np.int64), e) for e in (index % 512, index // 512)])
    return best


def combine(g, pick, z):
    """The signature for the sum z of offset and responses, or None."""
    P, z = g.P, centred(z)
    r = image(P, g.rho, np.concatenate([z, -times(pick.c, fips.power2round(g.t)[0] << fips.d)]))
    h = fips.high_bits(r) != pick.w1
    if np.abs(z).max() < fips.GAMMA1 - P.dsa.beta and (fips.use_hint(h, r) == pick.w1).all() and h.sum() <= P.dsa.omega:
        return fips.sig_encode(P.suite.level, pick.ctilde, z, h)
