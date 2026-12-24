"""Section 7 of specs/pingo.md (an attempt at one signer), with Expand, Rounded, Steer and Combine of specs/glaze.md
(sections 4, 8 and 9). The option dealt takes the changed lines of section 7 of specs/glaze-helped-dealt.md."""
import hashlib
from functools import lru_cache
from math import factorial, isqrt
from types import SimpleNamespace

import mpmath as mp
import numpy as np
from base import Stream, bits, cut, le, num, numbers
from core import sample_from
from fips import expand_a, ntt_inverse, times_a
from names import Q, pack_words
from nilas import Decompose, HighBits, Power2Round, SampleInBall, UseHint, centre, sigEncode

obj = lambda x: np.array([int(v) for v in x], object)
quot = lambda a, b: np.sign(a) * (abs(a) // b)
PLACE = np.arange(256)[:, None] - np.arange(256)
cyclic = lambda p: np.where(PLACE >= 0, 1, -1) * p[PLACE % 256]
tall = lambda x: np.vstack([cyclic(p) for p in np.asarray(x, np.int64).reshape(-1, 256)])
whole = lambda x: np.concatenate([obj(x[:128]), [0], -obj(x[127:0:-1])])
TAIL = [2**32, 3 << 30, 1 << 31, 3 << 29, 1 << 30, 5 << 27, 3 << 27, 3 << 26, 3 << 25, 5 << 23, 1 << 24, 1 << 22, 1 << 19, 1 << 15, 1 << 9, 1, 0]
LIMITS = [(p >> 15, 2**17) for p in TAIL[:13]] + [(2, 2**16), (2, 2**10), (2, 2)]
GAMMA1, GAMMA2 = 2**19, (Q - 1) // 32


def constants():
    down, cut_off, norm = (lambda x: int(mp.floor(x))), mp.mpf(2) ** -86, 2 ** mp.mpf(127.5) * mp.gamma(128.5)
    ends, r = [], mp.mpf(15)
    for p in TAIL[1:]:
        for _ in range(12 if p else 24):  # Newton's method on the logarithm of the tail
            tail = mp.gammainc(128.5, r * r / 2, regularized=True)
            r += mp.log(tail / (cut_off + (1 - cut_off) * p / 2**32)) * tail * norm / (r**256 * mp.exp(-r * r / 2))
        ends.append(r)
    lo, hi = [8 << 112] + [-down(-q * 2**112) for q in ends[:-1]], [down(q * 2**112) for q in ends]
    mass = [(1 - cut_off) * (a - b) / 2**32 for a, b in zip(TAIL, TAIL[1:])]
    scale = [down(2**124 * mp.exp(-1.25) * mp.root(mp.mpf(b - a) / 2**112 / (32 * m * norm), 256)) for a, b, m in zip(lo, hi, mass)]
    keep = [down(2**80 * mp.exp(mp.mpf(-1793) / 2048) / factorial(k)) for k in range(22)]
    up = [0] + [down(2**80 * DELTA**k / factorial(k) / mp.expm1(DELTA)) for k in range(1, 9)]
    rho = [mp.exp(mp.mpf(-v * v) / 512) for v in range(400)]
    return lo, hi, scale, keep, up, np.cumsum(obj(down(2**128 * rho[abs(v)] / (2 * sum(rho) - 1)) for v in range(-224, 225)))


with mp.workprec(320):
    DELTA = mp.log(2) / 256
    LO, HI, SC, KEEP, UP, SUMS = constants()
EXP = [2**120 // factorial(k) for k in range(29)]


def Horner(c, x, F):
    e = 0
    for a in reversed(c):
        e = a + (e * x >> F)
    return e


def Fix(s, dealt=False):
    """ah, a and u. On dealt masks the pair u_1, u_2 stands for u."""
    while (ends := sorted(map(num, cut(s.read(24 * 128), 24))))[-1] < 2**191:
        pass
    z = []
    for a, b in zip([0] + ends, ends + [2**192]):
        while True:
            x, y = bits(s, 105) - 2**104, bits(s, 105) - 2**104
            if 2**204 + 2**106 <= x * x + y * y <= 2**208 - 2**106:
                break
        r, n = isqrt(b - a), isqrt(x * x + y * y) << 16
        z += [x * r // n, y * r // n]
    z = obj(z[:257])
    ah = z * (2**192 // isqrt(z @ z << 32)) >> 96
    coins = obj(np.frombuffer(s.read(4 * 258), "<u4"))
    return ah, (ah >> 35) + coins[:257] >> 32, (bits(s, 17), bits(s, 17)) if dealt else coins[257]


def m(a, b):
    """(a b + 2^47) >> 48, on halves of 24 bits."""
    a1, a0, b1, b0 = a >> 24, a & 2**24 - 1, b >> 24, b & 2**24 - 1
    return a1 * b1 + (a1 * b0 + a0 * b1 + (a0 * b0 + 2**47 >> 24) >> 24)


def pairs(x, y):
    """The values of pair, in turn, for arrays of words with x >= 2^28."""
    x = [v + 1 for v in x.tolist()]
    e = np.array([v.bit_length() - 1 for v in x])
    w = [(v << 48) >> v.bit_length() - 1 for v in x]
    t = np.array([(v - 2**48 << 48) // (v + 2**48) for v in w])
    s, u, tt = 0, t, m(t, t)
    for i in range(16):
        s, u = s + u // (2 * i + 1), m(u, tt)
    r = np.array([isqrt(-2 * v << 48) for v in (2 * s + (e - 64) * 195103586505167).tolist()])
    v = (y >> 16).astype(np.int64)
    o = v >> 45
    a = m(np.where(o % 2, 2**45 - v % 2**45, v % 2**45), 1768559438007110)
    aa, c, s, tc, ts = m(a, a), 2**48, a, np.full_like(a, 2**48), a
    for j in range(1, 9):
        tc, ts = -quot(m(tc, aa), (2 * j - 1) * 2 * j), -quot(m(ts, aa), 2 * j * (2 * j + 1))
        c, s = c + tc, s + ts
    c, s = np.where(o % 2, s, c), np.where(o % 2, c, s)
    return np.stack([m(r, np.choose(o // 2, [c, -s, -c, s])), m(r, np.choose(o // 2, [s, c, -s, -c]))], 1).ravel()


@lru_cache(256)
def Twist(tr, b, k, i, dealt=False):
    """sigma (on dealt masks the pair sigma_1, sigma_2), the vectors v, the signs s, and void."""
    read = lambda c: np.frombuffer(Stream("twist", tr[:32], c, tr[32:] + numbers(b, k, i)).read(8 * 8450), "<u8")
    words = np.stack([read(c) for c in range(4)], 1).reshape(-1, 2)
    first, words = words[0].tolist(), words[1:]
    g, at, v, s, total = pairs(*words[words[:, 0] >= 2**28].T) + 2**19 >> 20, 0, [], [], 0
    for size in range(257, 0, -1):
        while True:
            x, at = g[at:at + size].copy(), at + size + size % 2
            assert at <= len(g), "too few words were read"
            if 4 * (n := sum((x * x).tolist())) >= size << 56:
                break
        s.append(1 if x[0] >= 0 else -1)
        x[0] += s[-1] * ((isqrt(4 * n) + 1) // 2)
        v.append(x)
        total += n
    sigma = (first[0] % 2**17, first[1] % 2**17) if dealt else first[0] % 2**32
    return SimpleNamespace(sigma=sigma, v=v, s=s, void=total >= 37600 << 56, dealt=dealt, Ot=None)


def Matrix(rot):
    """Ot as an array of 257 rows, formed once for a rotation."""
    if rot.Ot is None:
        col = np.zeros((257, 257), np.int64)
        for t in range(256, -1, -1):
            col[t, t], w, part = -rot.s[t] << 40, rot.v[t] + 4 >> 3, col[t:, t:]
            dot = ((w @ (part >> 20)).astype(object) << 20) + w @ (part & 2**20 - 1)
            part -= np.outer(w, quot(dot << 21, int(w @ w)).astype(np.int64)) + 2**19 >> 20
        rot.Ot = col + 2**17 >> 18 if rot.dealt else col + 2**15 >> 16
    return rot.Ot


def Latent(s, ah, u, rot):
    """l, rad and g."""
    if rot.dealt:
        r = [(a + b) % 2**17 for a, b in zip(u, rot.sigma)]
        l = sum(r[0] < a and r[1] < b for a, b in LIMITS[1:])
    else:
        l = sum((u + rot.sigma) % 2**32 < p for p in TAIL[1:16])
    while True:
        rad = LO[l] + ((HI[l] - LO[l]) * bits(s, 128) >> 128)
        e = Horner(EXP, 5 * 2**117 + (-rad * rad >> 114), 120)
        h = (SC[l] * rad >> 116) * (e * e >> 120) >> 120
        for _ in range(8):
            h = h * h >> 120
        if bits(s, 120) < h:
            break
    y = -obj(rot.s) * ah
    for t in range(256, -1, -1):
        v = rot.v[t].astype(object)
        c = quot(v @ y[t:] << 41, v @ v)
        y[t:] -= c * v + 2**39 >> 40
    return l, rad, rad * y >> 112


def mul(a, b):
    """A product in the ring, by one product of integers with 256 bits for a coefficient."""
    join = lambda v: sum(x << 256 * i for i, x in enumerate(v))
    full = obj(map(num, cut(le(join(a) * join(b) + join([2**255] * 512), 32 * 512), 32)))
    return full[:256] - full[256:]


def Turn(rho, V1, V2, Bt, D, xhat, kappa, inv, phi, c=10):
    """What Nonce and Score read of a key in one turn. c is the count of bits of a cell."""
    with mp.workprec(320):
        level = int(mp.nint(2**51 * Bt**2 * DELTA))
    return SimpleNamespace(A=expand_a(65, rho), V=(V1, V2), Bt=Bt, D=D, X=tall(xhat), kappa=whole(kappa).astype(np.int64),
                           inv=whole(inv), phi=whole(phi), width=Q - 1 >> c, level=level)


def four(label, s, size):
    """size bytes of each of four streams on the next 64 bytes of s, by block of 17 words and then by stream."""
    x = s.read(64)
    return np.stack([np.frombuffer(Stream(label, x[:32], c, x[32:]).read(size), "<u8").reshape(-1, 17) for c in range(4)], 1)


def rounded(s, centres):
    """Line 4 of Nonce, in the crate's order, which the text leaves free. The places wait in a line, and four take a try in each turn.
    A block of each stream serves five turns, and 300 blocks are far more than a nonce needs."""
    w = four("round", s, 136 * 300).astype(object)
    part = lambda x: x.transpose(0, 2, 1).reshape(-1, 4)
    word = part(w[:, :, 0:15:3] << 64 | w[:, :, 1:15:3])
    coin = part(w[:, :, 2:15:3] | (w[:, :, [15, 15, 15, 15, 16]] >> obj([0, 16, 32, 48, 0]) & 2**16 - 1) << 64)
    base = centres + 2**63 >> 64
    f, line, turn = centres - (base << 64), np.arange(len(centres)), 0
    while len(line):
        n = len(line) // 4 * 4 or len(line)
        at, tries = line[:n], slice(turn, turn + -(-n // 4))
        v = np.searchsorted(SUMS, word[tries].ravel()[:n], "right") - 224
        x = (2 * v * f[at] << 64) - f[at] ** 2 + (897 << 126) >> 57
        kept = (v <= 224) & (coin[tries].ravel()[:n] < Horner(KEEP, x, 80))
        base[at[kept]] += v[kept]
        line, turn = np.concatenate([line[n:], at[~kept]]), tries.stop
    return base.astype(np.int64)


def Nonce(s, key, g):
    """y, with 2,816 values, and the 1,536 cells."""
    while True:
        n0 = sample_from(SimpleNamespace(n1=1280, n2=1536), four("sample", s, 136 * 80).tobytes(), (key.V[0], 1), (key.V[1], 1))
        if n0 is None:
            continue
        w = sum((obj(key.X[p].T @ n0[p]) << 96) // (key.D * V) for p, V in zip((slice(1280), slice(1280, None)), key.V))
        pull = (mul(key.inv, g[:256]) << 16) - mul(key.phi, w) >> 112
        limbs = np.stack([pull >> 26 * j & 2**26 - 1 for j in range(3)] + [pull >> 78], 1).astype(np.int64)
        y = rounded(s, (obj(n0) << 64) + (key.X @ limbs).astype(object) @ obj(2 ** (26 * j) for j in range(4)) // (key.D << 16))
        image = (times_a(key.A, y[:1280]) + y[1280:]) % Q
        if image.max() < Q - 1:
            return y, image // key.width


def Score(s, key, c, g):
    kc = obj(cyclic(key.kappa) @ c)
    assert kc @ kc <= key.Bt**2
    X = -((kc @ g[:256] << 64) + isqrt(key.Bt**2 - kc @ kc << 128) * g[256] >> 78) - key.level
    while True:
        u1, u2, u3 = bits(s, 70), bits(s, 70), bits(s, 80)
        if (u1 >> 44, u2 >> 44, u3 >> 44) not in ((2**26 - 1, 2**26 - 1, 0), (0, 0, 2**36 - 1)):
            break
    Y = X + u1 + u2 - 2**70 - 260138115340208
    return (Y >> 80) + (u3 < Horner(UP, Y % 2**80, 80))


phase = lambda v: ((v % Q << 16) + Q // 2) // Q % 2**16
coarse = lambda v: ((v + 8 >> 4) % 256).astype(np.uint8)


def Public(rho, t, fr, dev2, T, c=10):
    """What Steer and Combine read. T counts the active signers, fr is the fraction, and c the count of bits of a cell."""
    A, (t1, t0) = expand_a(65, rho), Power2Round(np.ravel(t))
    A0, A1 = (tall(ntt_inverse(A[:, j])) for j in (0, 1))
    r0 = (isqrt(dev2**2 + 49 * 2**26 // 12) * 24 // 10 << 16) // Q >> 4
    return SimpleNamespace(A=A, A0=A0, A1=A1, c0=coarse(np.hstack([phase(A0), -phase(A0) % 2**16]).T), t0=tall(t0), t1=tall(t1),
                           cost=np.array([max(r0 - min(u, 256 - u), 0) ** 2 for u in range(256)], np.int32), r1=dev2 * 24 // 10,
                           fraction=tall(np.ravel(fr)[:1280]), width=Q - 1 >> c, T=T)


def Steer(pub, mu, x):
    """The pick, with U, w1, ctilde and c, or None."""
    W = (pub.width * x + pub.width // 2 * pub.T) % Q
    scores = [pub.cost[pub.c0 + coarse(phase(W) + phase(pub.A1[:, b]) + 2048)].sum(1) for b in range(8)]
    b, e = divmod(int(np.argmin(scores)), 512)
    U = np.zeros(1280, np.int64)
    U[e % 256], U[256 + b] = 1 if e < 256 else -1, 1
    hi, lo = Decompose(W + times_a(pub.A, U))
    near, best = np.argsort(-abs(lo), kind="stable")[:6], None
    for choice in range(64):
        move = np.zeros(1536, np.int64)
        move[near] = (choice >> np.arange(6) & 1) * np.where(lo[near] >= 0, 1, -1)
        w1 = (hi + move) % 16
        ctilde = hashlib.shake_256(mu + pack_words(w1, 4)).digest(48)
        c = SampleInBall(ctilde)
        if (((cyclic(c).T @ c)[1:128]) ** 2).sum() > 1001:
            continue
        g = GAMMA2 - abs(lo - 2 * GAMMA2 * move + pub.t0 @ c)
        cost = np.maximum(pub.r1 - abs(g), 0) ** 2
        score = np.where(g >= 0, cost, 2 * pub.r1**2 - cost).sum()
        if best is None or score < best.score:
            best = SimpleNamespace(U=U, w1=w1, ctilde=ctilde, c=c, score=score)
        if x[0] % 16 == 0:
            break
    return best


def times(c, x):
    """c times each polynomial of x, for values below q."""
    return (np.reshape(x, (-1, 256)) @ cyclic(c).T).ravel()


def Combine(pub, pick, z):
    """The signature or None, for z the sum of the responses less all locks."""
    z = centre((pick.U + z - pub.fraction @ pick.c % Q * pow(2**10, -1, Q)) % Q, Q)
    r = (times_a(pub.A, z) - (pub.t1 @ pick.c << 13)) % Q
    h = (HighBits(r) != pick.w1).astype(np.int64)
    if abs(z).max() < GAMMA1 - 196 and (UseHint(h, r) == pick.w1).all() and h.sum() <= 55:
        return sigEncode(pick.ctilde, z, h.reshape(6, 256))
