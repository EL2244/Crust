"""Yedoma on ML-DSA-87: what a public digit 5 gives away over 2^19 signatures (proofs/other-sets-yedoma.md, the case of six hidden bits).

Run: python3 sets_yedoma_sixth_bit.py        (under ten minutes on four cores)
Real: key, nonces, hashes, challenges and tests are those of FIPS 204, so each release is a stock signature.
Ideal, on values: the batch. Near places of the low part fill the 22 slots in order, and empty slots hold the place 0. Each slot takes a kept line modulo 509 as the digit for iota,
and the digits of this line from its window up and the sum of iota and the digit show. The rule gives the window 6. With the rule dropped the window is 5.
The adversary reads A, t, the signatures and what the batch shows. It counts the slots that show bit 5 of iota as set, and takes the signatures with one such place in doubt.
There the count tells whether this place is near, which bounds one coefficient of c s2. Both windows run on the same signatures, with the same move.
"""
import hashlib
import sys
from multiprocessing import Pool

import numpy as np
from numba import njit
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

from _fips204 import _z
from _ntt_layers import intt, ntt
from _sets import Q, Set, centre, message_rep

S, Z = Set(87), np.array(_z, np.int64)
K, L, TAU, BETA, G1, G2, OMEGA = S.K, S.L, S.TAU, S.BETA, S.G1, S.G2, S.OMEGA
G, J, W, USED, JOBS, EACH = 2 * G2, 22, 60, 36, 64, 2**13      # a place is in doubt within W of the edge of the near values; the program takes those within USED
KEY = S.keygen(np.random.default_rng(87))


@njit
def times_a(A, v):
    hat, out = np.empty((L, 256), np.int64), np.empty((K, 256), np.int64)
    for i in range(L):
        a = hat[i]
        for j in range(256): a[j] = v[i, j] % Q
        m, n = 0, 128
        while n:
            for s in range(0, 256, 2 * n):
                m += 1
                for j in range(s, s + n): t = Z[m] * a[j + n] % Q; a[j + n] = a[j] - t + Q; a[j] += t
            n //= 2
        for j in range(256): a[j] %= Q
    for r in range(K):
        a = out[r]; a[:] = 0
        for i in range(L):
            for j in range(256): a[j] += A[r, i, j] * hat[i, j]
        for j in range(256): a[j] %= Q
        m, n = 256, 1
        while n < 256:
            for s in range(0, 256, 2 * n):
                m -= 1
                for j in range(s, s + n): t, u = a[j], a[j + n]; a[j] = t + u; a[j + n] = (Q - Z[m]) * (t - u + 512 * Q) % Q
            n *= 2
        for j in range(256): a[j] = a[j] % Q * 8347681 % Q
    return out


@njit
def times_c(c, v):
    out = np.zeros(v.shape, np.int64)
    for i in range(256):
        if c[i]:
            for r in range(len(v)):
                for j in range(i): out[r, j] -= c[i] * v[r, j + 256 - i]
                for j in range(i, 256): out[r, j] += c[i] * v[r, j - i]
    return out


@njit
def split(r):
    r %= Q; low = r % G
    if low > G2: low -= G
    return (0, low - 1) if r - low == Q - 1 else ((r - low) // G, low)


@njit
def commit(A, y):
    w, packed = np.empty((len(y), K, 256), np.int64), np.zeros((len(y), K * 128), np.uint8)
    for n in range(len(y)):
        w[n] = times_a(A, y[n])
        for i in range(K * 256): packed[n, i >> 1] |= split(w[n, i >> 8, i & 255])[0] << 4 * (i & 1)
    return w, packed


@njit
def respond(y, w, stream, s1, s2, t0):
    """The tests of the standard. Gives for each attempt whether it signs, c, z and the places in the slots of its low part."""
    good, C, z, slots = np.zeros(len(y), np.bool_), np.zeros((len(y), 256), np.int64), np.zeros(y.shape, np.int64), np.zeros((len(y), J), np.int64)
    for n in range(len(y)):
        c, at = C[n], 8
        for k in range(TAU):
            i = 256 - TAU + k
            while stream[n, at] > i: at += 1
            j = stream[n, at]; at += 1; c[i] = c[j]; c[j] = 1 - 2 * (stream[n, k >> 3] >> (k & 7) & 1)
        r = w[n] - times_c(c, s2); ok = True
        for i in range(K * 256): ok &= abs(split(r[i >> 8, i & 255])[1]) < G2 - BETA
        if not ok: continue
        z[n] = y[n] + times_c(c, s1)
        if np.abs(z[n]).max() >= G1 - BETA: continue
        e, hints, near = times_c(c, t0), 0, 0
        for i in range(K * 256):
            hints += split(r[i >> 8, i & 255] + e[i >> 8, i & 255])[0] != split(r[i >> 8, i & 255])[0]
            x = ((Q - 1) // 2 - 16 * w[n, i >> 8, i & 255]) % Q
            if x < 4096 or x >= Q - 4097:
                if near < J: slots[n, near] = i
                near += 1
        good[n] = hints <= OMEGA and np.abs(e).max() < G2 and near <= J
    return good, C, z, slots


def attempts(rng, n, tag):
    y = rng.integers(-G1 + 1, G1 + 1, (n, L, 256)); w, packed = commit(KEY["A"], y); tr = hashlib.shake_256(KEY["pk"]).digest(64)
    msgs = [b"%s %d" % (tag, i) for i in range(n)]; ct = [hashlib.shake_256(hashlib.shake_256(tr + b"\0\0" + m).digest(64) + x.tobytes()).digest(64) for m, x in zip(msgs, packed)]
    stream = np.frombuffer(b"".join(hashlib.shake_256(x).digest(400) for x in ct), np.uint8).reshape(n, 400)
    return (y, msgs, ct, *respond(y, w, stream, KEY["s1"], KEY["s2"], KEY["t0"]))


def shown(rng, places, window):
    """The opened digits of a kept line for each slot, in their positions, and the sum of iota and the digit."""
    fold = rng.integers(0, 509, 2 * places.size + 99) + 3; fold = fold[fold >> window > 0][:places.size].reshape(places.shape)
    return fold >> window << window, (places ^ fold) & 63


@njit
def doubts(A, t, C, z):
    """The adversary, on the places with bit 5 set: the number that are surely near, the number in doubt, and the last of these with side and edge. It is near if side * (c s2) >= edge."""
    out = np.zeros((len(C), 5), np.int64)
    for n in range(len(C)):
        r = times_a(A, z[n]) - times_c(C[n], t)
        for i in range(K * 256):
            if i & 32:
                k = ((Q - 1) // 2 - 16 * r[i >> 8, i & 255]) % Q >> 4
                side, edge = (1, k - 255) if k < G2 else (-1, G - 256 - k)
                if edge <= -W: out[n, 0] += 1
                elif edge <= W: out[n, 1] += 1; out[n, 2], out[n, 3], out[n, 4] = i, side, edge
    return out


def job(seed):
    """EACH signatures. Gives the count of attempts and, for each window, rows of place, side, edge, label and c."""
    rng, tried, left, rows = np.random.default_rng([87, seed]), 0, EACH, {5: [], 6: []}
    while left:
        _, _, _, good, C, z, slots = attempts(rng, 1024, b"job %d, %d" % (seed, tried)); at = np.nonzero(good)[0][:left]
        tried += 1024 if len(at) < left else at[-1] + 1; left -= len(at); d = doubts(KEY["A"], KEY["t"], C[at], z[at])
        for window in rows:
            top, theta = shown(rng, slots[at], window); label = ((theta ^ top) >> 5 & 1).sum(1) - d[:, 0] & 1; use = d[:, 1] == 1
            rows[window].append(np.concatenate([d[use, 2:], label[use, None], C[at][use]], 1).astype(np.int16))
    return tried, {k: np.concatenate(v) for k, v in rows.items()}


def read(rows):
    """Gives R, side, edge and label, where R s is the coefficient of c s at the place of the row."""
    rows = rows.astype(np.int64); j = (rows[:, :1] & 255) - np.arange(256)
    return np.take_along_axis(rows[:, 4:], j % 256, 1) * np.where(j < 0, -1, 1), rows[:, 1], rows[:, 2], rows[:, 3]


def solve(rows):
    """A linear program for one polynomial of s2, with the widest margin. Gives None if it has no solution."""
    R, side, edge, label = read(rows[abs(rows[:, 2]) <= USED]); sign = 2 * label - 1
    lp = linprog(np.r_[np.zeros(256), -1], A_ub=hstack([csr_matrix(-(sign * side)[:, None] * R * 1.0), csr_matrix(np.ones((len(R), 1)))]), b_ub=-sign * (edge - 0.5), bounds=[(-2, 2)] * 256 + [(0, 0.5)], method="highs-ipm")
    assert lp.status in (0, 2)      # solved, or shown to have no solution
    return np.rint(lp.x[:256]).astype(np.int64) if lp.status == 0 else None


def first_part(A, t, s2):
    """s1 from A s1 = t - s2, on seven rows in each coordinate of the transform."""
    M = np.concatenate([A[:L].transpose(2, 0, 1), ntt(t - s2)[:L].T[:, :, None]], 2)
    for i in range(L):
        M[:, i] = M[:, i] * np.array([pow(int(x), -1, Q) for x in M[:, i, i]])[:, None] % Q
        for k in set(range(L)) - {i}: M[:, k] = (M[:, k] - M[:, k, i:i + 1] * M[:, i]) % Q
    return centre(intt(M[:, :, L].T))


done = []
def say(name, good, text): done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)

if __name__ == "__main__":
    y, msgs, ct, good, C, z, slots = attempts(np.random.default_rng(1), 200, b"first"); ref = [S.attempt(KEY, message_rep(KEY["pk"], m), v)[0] for m, v in zip(msgs, y)]
    same = all((r is not None) == g and (not g or r[:64] == x and r[:-K - OMEGA] == S.sig_encode(x, v, np.zeros((K, 256), int))[:-K - OMEGA]) for r, g, x, v in zip(ref, good, ct, z))
    taken = sum(S.stock_verify(KEY["pk"], m, r) for m, r in zip(msgs, ref) if r); doubts(KEY["A"], KEY["t"], C[:1], z[:1])
    say("the signer", same and taken == good.sum() > 0, f"200 attempts end as one pass of the standard on their nonces; OpenSSL accepts {taken} of {good.sum()} signatures")
    with Pool(4) as pool:
        got = pool.map(job, range(JOBS)); rows = {k: np.concatenate([g[1][k] for g in got]) for k in (5, 6)}
        found = {k: pool.map(solve, [v[v[:, 0] >> 8 == i] for i in range(K)], 1) for k, v in rows.items()}
    true = {k: sum(int(((side * (R @ s) >= edge) == label).sum()) for i, s in enumerate(KEY["s2"]) for R, side, edge, label in [read(v[v[:, 0] >> 8 == i])]) for k, v in rows.items()}
    print(f"     {JOBS * EACH} signatures from {sum(g[0] for g in got)} attempts, {len(rows[5])} of them with one place in doubt; the count gives its true state in {true[5]} at the window 5 and in {true[6]} at the window 6")
    right = [0 if s is None else int((s == x).sum()) for s, x in zip(found[5], KEY["s2"])]
    say("six hidden bits, the rule dropped", min(right) == 256, f"true coefficients in the eight polynomials of s2: {right}")
    n = len(rows[6]); even = abs(true[6] - n / 2) < 2 * n**0.5
    say("six hidden bits, under the rule", even and all(s is None for s in found[6]), f"the count is right in half of the cases, within four deviations, and the same program has no solution for {sum(s is None for s in found[6])} of the eight")
    sig = None
    if all(s is not None for s in found[5]):
        s2 = np.array(found[5]); mine = dict(A=KEY["A"], t0=KEY["t0"], s2=s2, s1=first_part(KEY["A"], KEY["t"], s2)); rng, m = np.random.default_rng(2), b"never approved"
        sig = next((x for x in (S.attempt(mine, message_rep(KEY["pk"], m), rng.integers(-G1 + 1, G1 + 1, (L, 256)))[0] for _ in range(60)) if x), None)
    say("the key", sig and (mine["s1"] == KEY["s1"]).all() and S.stock_verify(KEY["pk"], m, sig), "t and the found s2 give s1, and OpenSSL accepts a signature on a new message under this key")
    print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
