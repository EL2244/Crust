"""Attempts of Graupel in the clear, in compiled kernels, for counts that messages cannot reach.

Real: steps 2 to 4 of section 5, the filters on c and the test of section 6 in specs/graupel.md. Ideal: the residues of
step 1 are uniform, a challenge is a uniform one that passes the filters, and the dither and the roundings of w are one
noise of their deviation, a sum of four uniform values. An attempt shows r = y' + c s2, which a response, the opened w and t give.
"""
import hashlib

import numpy as np
from numba import njit

from _graupel_ring import P, P4, block, params, q, samplers

TUNED = params.TUNED
KAPPA2 = q * TUNED["K2"] / P4
ROT, SH, COS = block.ROT.astype(np.int64), block.SH.astype(np.int64), samplers.COS
STEP0, STEP1, G0, G1 = block.STEP0, block.STEP1, block.G0, block.G1
PLACE = np.array([[block.place(k, j) for j in range(11)] for k in range(7)])
AT, MASK = np.array(block.AT), np.array(block.MASKW)
SMOOTH = np.repeat([w for _, w in TUNED["smoothing"]], [n for n, _ in TUNED["smoothing"]])
BASE, ROWS = np.array([0, 2, 3, 4, 6, 8, 9]), np.array([5, 11, 17, 15, 1, 7])
E0 = TUNED["E0"]
RE, IM = (COS[(np.outer(np.arange(256), 2 * np.arange(128) + 1) + turn) % 512].astype(np.int32) for turn in (0, 384))


def noise_of(honest):
    """The deviation of the dither and the roundings of w on r, over the signers whose values are unknown."""
    return np.sqrt(honest * (1315.04**2 + (q / 2**14)**2 / 12))


@njit(cache=True)
def _mix(t0, t1):
    n0, n1 = np.zeros((20, 256), np.int32), np.zeros((20, 256), np.int32)
    for m in range(20):
        for i in range(10):
            row, a, b, c, d = SH[m, i], np.int32(G0[i]), np.int32(G1[i]), np.int32(G0[(10 - i) % 10]), np.int32(G1[(10 - i) % 10])
            for t in range(256):
                n0[m, t] += a * t0[row, t] + b * t1[row, t]
                n1[m, t] += c * t1[row, t] - d * t0[row, t]
    r = np.empty((20, 256), np.int32)
    for k in range(9):
        for m in range(20):
            for t in range(256):
                r[m, t] = n1[m, ROT[1 << k, t]] if k < 7 else n1[m, t ^ 128] if k == 7 else n1[(m + 10) % 20, t]
        for m in range(20):
            for t in range(256):
                n0[m, t], n1[m, t] = n0[m, t] + r[m, t], n0[m, t] - r[m, t]
    return n0, n1


@njit(cache=True)
def attempts(phi):
    """x, E + r mod P^4 and the cell of the seven attempts."""
    W, sign = np.empty((9, 20, 256), np.int32), np.ones((4, 20, 256), np.int32)
    for i in range(3):
        for z in range(3):
            for m in range(20):
                for t in range(256):
                    a, b = phi[i, z, m, t], phi[3 + i, z, m, t]
                    W[3 * i + z, m, t] = (STEP0[a] if a >= 0 else -STEP0[-a]) + (STEP1[b] if b >= 0 else -STEP1[-b])
    for w in range(2):
        for z in range(3):
            for m in range(20):
                for t in range(256):
                    h = max(abs(phi[6 + w, z, m, t]) - 1, 0) // 96
                    sign[2 * w, m, t] *= 1 - 2 * (h >> 1 & 1)
                    sign[2 * w + 1, m, t] *= 1 - 2 * (h & 1)
    (n0, n1), (n2, n3) = _mix(W[0] + W[1], W[2] + W[3]), _mix(W[4] + W[5], W[6] + W[7])
    wire = np.empty((4, 20, 256), np.int32)
    wire[0], wire[1], wire[2], wire[3] = (n0 + n2) * sign[0], (n1 + n3) * sign[1], (n0 - n2) * sign[2], (n1 - n3) * sign[3]
    x, head, cell = np.empty((7, 11, 256), np.int32), np.zeros(7, np.int64), np.zeros(7, np.int64)
    for k in range(7):
        for j in range(11):
            x[k, j] = wire[PLACE[k, j, 0], PLACE[k, j, 1]]
        m, d = 5 + 6 * (k % 3), 2 * (k // 3)
        for i in range(12):
            at = AT[i]
            bit = (1 - sign[3, m, at // 128 * 128 + (at + d) % 128] * sign[3, m, at // 128 * 128 + (at + d + 1) % 128]) // 2
            head[k] += bit * MASK[i]
            cell[k] += bit << 4 - i if i < 5 else 0
        u1, u2, u3 = 0, 0, 0
        for i in range(346):
            s = np.int64(W[8, BASE[k] + 10 * (i // 256), i % 256])
            u1, u2 = (u1 + s, u2) if i >= 123 else (u1, u2 + s)
        for i in range(219):
            u3 += SMOOTH[i] * W[8, ROWS[(219 * k + i) // 256], (219 * k + i) % 256]
        head[k] = (head[k] + 17365 * u1 * u1 + 31483 * u2 * u2 + u3 + E0) % P4
    return x, head, cell


def generator(seed):
    return np.frombuffer(hashlib.shake_256(b"clear %d" % seed).digest(32), dtype=np.uint64).copy()


@njit(cache=True, inline="always")
def _next(g):
    """xoshiro256++"""
    s = g[0] + g[3]
    out, t = ((s << np.uint64(23)) | (s >> np.uint64(41))) + g[0], g[1] << np.uint64(17)
    g[2] ^= g[0]
    g[3] ^= g[1]
    g[1] ^= g[2]
    g[0] ^= g[3]
    g[2] ^= t
    g[3] = (g[3] << np.uint64(45)) | (g[3] >> np.uint64(19))
    return np.int64(out >> np.uint64(1))


@njit(cache=True, inline="always")
def _unit(g):
    """Mean 0 and variance 1."""
    w = _next(g)
    return ((w & 32767) + (w >> 15 & 32767) + (w >> 30 & 32767) + (w >> 45 & 32767) - 65534) * (3**0.5 / 32768)


@njit(cache=True)
def residues(g):
    phi = np.empty(8 * 3 * 20 * 256 + 3, np.int32)
    n = 0
    while n < 8 * 3 * 20 * 256:
        word = _next(g)
        for _ in range(3):
            phi[n] = np.int32(word & 65535) % np.int32(P) - 384
            n += word & 65535 < 85 * P
            word >>= 16
    return phi[:8 * 3 * 20 * 256].reshape(8, 3, 20, 256)


@njit(cache=True)
def passes_filters(at, sg, ac):
    """The filters of section 11 on the challenge with the signs sg at the places at. Fills ac with c c*."""
    ac[:] = 0
    for a in range(49):
        for b in range(49):
            d = at[a] - at[b]
            if d >= 0:
                ac[d] += sg[a] * sg[b]
            else:
                ac[256 + d] -= sg[a] * sg[b]
    energy = 0
    for k in range(1, 128):
        energy += ac[k] * ac[k]
        if abs(ac[k]) > 12:
            return False
    if energy > 1250:
        return False
    re, im = np.zeros(128, np.int32), np.zeros(128, np.int32)
    for a in range(49):
        s, row = np.int32(sg[a]), at[a]
        for j in range(128):
            re[j] += s * RE[row, j]
            im[j] += s * IM[row, j]
    for j in range(128):
        if np.int64(re[j])**2 + np.int64(im[j])**2 > 392 << 48:
            return False
    return True


@njit(cache=True)
def _challenge(g, at, sg, ac, order):
    while True:
        for i in range(49):
            word = _next(g)
            j = i + ((word >> 1 & 0xFFFFFFFFFFFF) * (256 - i) >> 48)
            order[i], order[j] = order[j], order[i]
            at[i], sg[i] = order[i], 1 - 2 * (word & 1)
        if passes_filters(at, sg, ac):
            return


@njit(cache=True)
def _times(at, sg, doubled, out):
    """c times each polynomial, given as (-s, s) in 512 places."""
    out[:] = 0
    for j in range(out.shape[0]):
        for a in range(49):
            o, s = 256 - at[a], np.int32(sg[a])
            for t in range(256):
                out[j, t] += s * doubled[j, o + t]


@njit(cache=True)
def _gather(at, sg, r, total):
    """Adds c* r to total. r is given as (r, -r) in 512 places."""
    part = np.zeros(256, np.float32)
    for j in range(6):
        part[:] = 0
        for a in range(49):
            o, s = at[a], np.float32(sg[a])
            for t in range(256):
                part[t] += s * r[j, o + t]
        for t in range(256):
            total[j, t] += part[t]


@njit(cache=True)
def fresh_nonces(g, blocks, s, gamma, noise):
    """Runs seven attempts on each block and sorts them by k = (range(v) - cell) mod 32. For each k it gives the count,
    the sums of c* r and of c c*, which a reader of these attempts forms, and those of <r, c s2> and |c s2|^2, which need the key."""
    doubled = np.concatenate((-s, s), axis=1).astype(np.int32)
    count, total, gram, lean = np.zeros(32, np.int64), np.zeros((32, 6, 256)), np.zeros((32, 256), np.int64), np.zeros((32, 2))
    at, sg, ac, order = np.empty(49, np.int64), np.empty(49, np.int64), np.empty(256, np.int64), np.arange(256)
    cs, r = np.empty((11, 256), np.int32), np.empty((6, 512), np.float32)
    for _ in range(blocks):
        x, head, cell = attempts(residues(g))
        for k in range(7):
            _challenge(g, at, sg, ac, order)
            _times(at, sg, doubled, cs)
            inner, fixed = 0, gamma[0]
            for j in range(11):
                dot = 0
                for t in range(256):
                    dot += np.int64(x[k, j, t]) * cs[j, t]
                inner += dot if j < 5 else 6 * dot
            for i in range(1, 128):
                fixed += ac[i] * gamma[i]
            v = (head[k] - 40 * inner - fixed) % P4
            b = (32 * (v // P**3) // P - cell[k]) % 32
            for j in range(6):
                for t in range(256):
                    y = KAPPA2 * x[k, 5 + j, t] + noise * _unit(g) + cs[5 + j, t]
                    r[j, t], r[j, 256 + t] = y, -y
                    lean[b, 0] += y * cs[5 + j, t]
                    lean[b, 1] += cs[5 + j, t] * cs[5 + j, t]
            count[b] += 1
            gram[b] += ac
            _gather(at, sg, r, total[b])
    return count, total, gram, lean


@njit(cache=True)
def one_nonce(g, passes, x, head, cell, u, s, gamma, noise):
    """One attempt under new challenges and new noise, until it has passed so many times.
    Gives the tries and, over the passes, the sums of c* r, c c*, r and c."""
    doubled = np.concatenate((-s[5:], s[5:]), axis=1).astype(np.int32)
    total, gram, plain, sum_c, tries = np.zeros((6, 256)), np.zeros(256, np.int64), np.zeros((6, 256)), np.zeros(256, np.int64), 0
    at, sg, ac, order = np.empty(49, np.int64), np.empty(49, np.int64), np.empty(256, np.int64), np.arange(256)
    cs, r = np.empty((6, 256), np.int32), np.empty((6, 512), np.float32)
    while passes:
        _challenge(g, at, sg, ac, order)
        tries += 1
        v = head - gamma[0]
        for a in range(49):
            v -= 40 * sg[a] * u[at[a]]
        for i in range(1, 128):
            v -= ac[i] * gamma[i]
        if not 5 <= (32 * (v % P4 // P**3) // P - cell) % 32 <= 25:
            continue
        passes -= 1
        _times(at, sg, doubled, cs)
        for j in range(6):
            for t in range(256):
                y = KAPPA2 * x[5 + j, t] + noise * _unit(g) + cs[j, t]
                r[j, t], r[j, 256 + t] = y, -y
                plain[j, t] += y
        for a in range(49):
            sum_c[at[a]] += sg[a]
        gram += ac
        _gather(at, sg, r, total)
    return tries, total, gram, plain, sum_c


TWIST = np.exp(1j * np.pi * np.arange(256) / 256)


def spectrum(a):
    return np.fft.fft(np.asarray(a, dtype=np.float64) * TWIST)


def coefficients(a):
    return (np.fft.ifft(a) / TWIST).real
