"""Gyre's signing circuit with its digits or its short masks left out: rejected attempts show their wraps, and the wraps give the key
(ideas/test-opened/wrapped-response.md).

Run: python3 attacks-gyre-wraps.py   (about six minutes on four cores; needs numpy, numba and cryptography)

The circuit is that of specs/gyre.md, A.5 to A.7, at full size and with SHAKE256 for the challenge.
Ideal: the box. It draws xi, R, masks and digits uniformly from their ranges, computes in the clear and opens true values.
The onlooker gets the public key with all of t and, of each attempt, the opened D, w1, c, psi and psi'. It corrupts nobody.
An opened value near 0 modulo q lies on one side of the cut before the shift by c s. The side bounds one coefficient of c s1 or c s2.
For psi' the cut lies at -((q - D) mod 256), since the carry of A.6 skips eight bits.
  low bits: the side is read from psi' + w1 modulo 2.
  identity: the onlooker tries each guess of the wraps of psi, and keeps the one under which A z - c t meets w1 and psi'.
It keeps the bounds within REACH of zero, fits the secret to them as attacks-signer-leaks.py does, and solves for s1 if it holds s2.
It gains if OpenSSL's verifier takes its signature on a message that was never signed.
A line marked 'too few' makes the same move on fewer attempts, and marks the limit of this fit alone. The controls make both moves on the circuit with all rules.
"""
import os

os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import hashlib
import importlib
import itertools
from multiprocessing import Pool

import numba
import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65 as m
from _mldsa65 import BETA, GAMMA2, K, L, N, OMEGA, Q, TAU
from _stock_judge import stock_takes

leaks = importlib.import_module("attacks-signer-leaks")
ZETAS, times, fit = leaks.ZETAS, leaks.times, leaks.fit
Y0, V0, REACH, BATCH = 523776, 261880, 40, 512


@numba.njit
def forward(a):
    at, size = 0, 128
    while size:
        for start in range(0, N, 2 * size):
            at += 1
            for i in range(start, start + size):
                t = ZETAS[at] * a[i + size] % Q
                a[i + size], a[i] = (a[i] - t) % Q, (a[i] + t) % Q
        size //= 2


@numba.njit
def backward(a):
    at, size = N, 1
    while size < N:
        for start in range(0, N, 2 * size):
            at -= 1
            for i in range(start, start + size):
                t = a[i]
                a[i] = (t + a[i + size]) % Q
                a[i + size] = (Q - ZETAS[at]) * (t - a[i + size]) % Q
        size *= 2
    for i in range(N):
        a[i] = a[i] * 8347681 % Q


@numba.njit
def apply(A, y):
    hat, out = y % Q, np.zeros((K, N), np.int64)
    for j in range(L):
        forward(hat[j])
    for k in range(K):
        for j in range(L):
            out[k] += A[k, j] * hat[j]
        out[k] %= Q
        backward(out[k])
    return out


# The circuit.
@numba.njit
def prepare(A, xi, R, mask, mask2, u, x, D, w1, packed):
    """A.5, steps 4 and 5, A.6, and the high bits of A.7, step 1."""
    for a in range(len(xi)):
        x[a] = (16 * (apply(A, xi[a] // 8 - Y0 - mask[a]) + mask2[a] + V0) + u[a]) % Q
        D[a] = (x[a] - R[a]) % Q
        for k in range(K):
            for i in range(N):
                wrap = 1 if R[a, k, i] >= 256 * ((Q - D[a, k, i]) // 256) else 0
                sign = np.sign(R[a, k, i] % 16 - u[a, k, i])
                E = u[a, k, i] - R[a, k, i] % 16 + wrap + 8 * (sign * sign + sign) + 16 * (1 - sign * sign) * (1 - wrap)
                w1[a, k, i] = (E - D[a, k, i]) % 16
            for i in range(N // 2):
                packed[a, 128 * k + i] = w1[a, k, 2 * i] | w1[a, k, 2 * i + 1] << 4


@numba.njit
def answer(streams, xi, x, w1, s1, s2, t0, c, psi, psi2, passed):
    """SampleInBall, and A.7, steps 2 and 3."""
    for a in range(len(streams)):
        c[a] = 0
        at = 8
        for i in range(N - TAU, N):
            while streams[a, at] > i:
                at += 1
            j, bit = streams[a, at], i - N + TAU
            at += 1
            c[a, i] = c[a, j]
            c[a, j] = 1 - 2 * (streams[a, bit // 8] >> bit % 8 & 1)
        psi[a], psi2[a] = (xi[a] + 8 * times(c[a], s1)) % Q, (x[a] - 16 * times(c[a], s2)) % Q
        v = (psi2[a] + w1[a]) // 16 - V0
        passed[a] = 8 * BETA <= psi[a].min() and psi[a].max() < Q - 8 * BETA and -261683 <= v.min() and v.max() <= 261682
        if passed[a]:
            v += times(c[a], t0)
            passed[a] = ((v + 9 > GAMMA2) | (v - 8 <= -GAMMA2)).sum() <= OMEGA


def attempts(key, masks, digits, batch):
    """BATCH attempts, each on a message of its own. Gives the opened values. The first signatures of a run go to the stock verifier."""
    rng = np.random.default_rng([key.seed, masks, digits, batch])
    xi, R = rng.integers(0, Q, (BATCH, L, N)), rng.integers(0, Q, (BATCH, K, N))
    mask, mask2 = rng.integers(-288, 288, (BATCH, L, N)) * masks, rng.integers(-9, 9, (BATCH, K, N)) * masks
    u = rng.integers(0, 16, (BATCH, K, N)) * digits
    x, D, w1, packed = np.empty_like(R), np.empty_like(R), np.empty_like(R), np.empty((BATCH, 128 * K), np.uint8)
    prepare(key.A, xi, R, mask, mask2, u, x, D, w1, packed)
    texts = [b"message %d" % i for i in range(batch * BATCH, (batch + 1) * BATCH)]
    hashes = [m.shake256(m.message_hash(key.pk, text) + row.tobytes(), 48) for text, row in zip(texts, packed)]
    streams = np.frombuffer(b"".join(hashlib.shake_256(ct).digest(272) for ct in hashes), np.uint8).reshape(BATCH, 272)
    c, psi, psi2, passed = np.empty((BATCH, N), np.int64), np.empty_like(xi), np.empty_like(R), np.empty(BATCH, np.bool_)
    answer(streams, xi, x, w1, key.s1, key.s2, key.t0, c, psi, psi2, passed)
    for a in np.flatnonzero(passed)[:8 * (batch == 0)]:
        sig = m.finish(key.A, key.t1, w1[a], hashes[a], c[a], psi[a] // 8 - Y0 - mask[a])
        MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, texts[a])
    return D, w1, c, psi, psi2, passed


# The onlooker. A bound is (attempt, polynomial, coefficient, sign, number): sign times the coefficient of c s is at least the number.
@numba.njit
def near(a):
    return a if a <= Q // 2 else a - Q


@numba.njit
def bound2(out, n, a, k, i, least, below):
    """psi' + 16 x reaches the cut exactly if x >= least."""
    out[n] = (a, k, i, -1, 1 - least) if below else (a, k, i, 1, least)


@numba.njit
def by_low_bits(D, w1, psi2):
    out, n = np.empty((8 * len(D), 5), np.int64), 0
    for a in range(len(D)):
        for k in range(K):
            for i in range(N):
                p = near(psi2[a, k, i])
                least = -((p + (Q - D[a, k, i]) % 256) // 16)
                if abs(least) <= REACH:
                    bound2(out, n, a, k, i, least, (p + w1[a, k, i]) % 2 == 1)
                    n += 1
    return out[:n]


@numba.njit
def side(left, w1, psi2):
    """0 or 1 if 16 (w - c s2 + v0) + u is q w1 + psi', with psi' centred, or this plus q. Else -1."""
    for h in range(2):
        if (Q * (w1 + h) + near(psi2)) % (16 * Q) // 16 == (left + V0) % Q:
            return h
    return -1


@numba.njit
def by_identity(A, rows, t, D, w1, c, psi, psi2):
    """rows is A as polynomials. Gives bounds on c s1 and on c s2, the number of attempts in which a guess fitted, and the number tried."""
    out, out2, n, n2, found, tried = np.empty((8 * len(D), 5), np.int64), np.empty((8 * len(D), 5), np.int64), 0, 0, 0, 0
    arc = np.empty((12, 3), np.int64)
    for a in range(len(D)):
        count, wanted = 0, False
        for j in range(L):
            for i in range(N):
                p = near(psi[a, j, i])
                if -8 * BETA <= p < 8 * BETA and count < 12:
                    arc[count] = (j, i, (psi[a, j, i] + (Q if p >= 0 else -Q)) // 8 - psi[a, j, i] // 8)
                    count += 1
                    wanted |= abs(p // 8) <= REACH
        for k in range(K):
            for i in range(N):
                wanted |= abs((near(psi2[a, k, i]) + (Q - D[a, k, i]) % 256) // 16) <= REACH
        if not wanted:
            continue
        tried += 1
        plain = apply(A, psi[a] // 8 - Y0) - times(c[a], t)
        for guess in range(1 << count):
            left = plain.copy()
            for g in range(count):
                if guess >> g & 1:
                    j, e, step = arc[g]
                    left[:, e:] += step * rows[:, j, :N - e] % Q
                    left[:, :e] -= step * rows[:, j, N - e:] % Q
            fits = True
            for k in range(K):
                for i in range(N):
                    fits = fits and side(left[k, i], w1[a, k, i], psi2[a, k, i]) >= 0
            if not fits:
                continue
            found += 1
            for g in range(count):
                j, i, p = arc[g, 0], arc[g, 1], near(psi[a, arc[g, 0], arc[g, 1]])
                if abs(p // 8) <= REACH:
                    low = (p >= 0) != (guess >> g & 1 == 1)     # xi = p - 8 x is not negative
                    out[n] = (a, j, i, -1, -(p // 8)) if low else (a, j, i, 1, p // 8 + 1)
                    n += 1
            for k in range(K):
                for i in range(N):
                    least = -((near(psi2[a, k, i]) + (Q - D[a, k, i]) % 256) // 16)
                    if abs(least) <= REACH:
                        bound2(out2, n2, a, k, i, least, side(left[k, i], w1[a, k, i], psi2[a, k, i]) == 1)
                        n2 += 1
            break
    return out[:n], out2[:n2], found, tried


def watch(task):
    seed, masks, digits, moves, batch = task
    key = KEYS[seed]
    D, w1, c, psi, psi2, passed = attempts(key, masks, digits, batch)
    got, found, tried = {}, 0, 0
    if "low bits" in moves:
        got["low bits"] = by_low_bits(D, w1, psi2)
    if "identity" in moves:
        got["s1"], got["s2"], found, tried = by_identity(key.A, m.intt(key.A), key.t, D, w1, c, psi, psi2)
    out = {name: (c[b[:, 0]].astype(np.int8), b[:, 1:].astype(np.int16)) for name, b in got.items()}
    false = sum(int(s * times(c[a], key.s1 if name == "s1" else key.s2)[k, i] < h) for name, b in got.items() for a, k, i, s, h in b)
    return out, int(passed.sum()), found, sum(int(passed[b[:, 0]].sum()) for b in got.values()), false, int(((psi < 8 * BETA) | (psi >= Q - 8 * BETA)).sum()), tried


def one(task):
    c, b = task
    e = b[:, 1].astype(np.int64)[:, None] - np.arange(N)
    rows = np.take_along_axis(c, e % N, 1) * np.where(e < 0, -1, 1).astype(np.int8)
    return fit(rows * b[:, 2, None].astype(np.int8), b[:, 3].astype(np.int64))


def secret(pool, runs, name, size):
    c, b = (np.concatenate(x) for x in zip(*(r[0][name] for r in runs)))
    return len(b), np.array(pool.map(one, [(c[b[:, 0] == k], b[b[:, 0] == k]) for k in range(size)]))


def first_part(A, t, s2):
    """s1 from t = A s1 + s2, on any five rows whose part of s2 is right."""
    image = m.ntt(t - s2)
    for rows in map(list, itertools.combinations(range(K), L)):
        s1 = m.centre(m.intt(np.array([m.solve(A[rows, :, i], image[rows, i])[0] for i in range(N)]).T))
        if np.abs(s1).max() <= 4:
            return s1


def slope(guess, true):
    return f"{abs((guess * true).sum()) / np.sqrt(max((guess * guess).sum(), 1) * (true * true).sum()):.2f}"


KEYS = [m.Key(np.random.default_rng(seed)) for seed in (0, 1)]
for seed, key in enumerate(KEYS):
    key.seed = seed
if __name__ == "__main__":
    words = ("forged", "nothing")
    with Pool(4) as pool:
        def run(name, seed, masks, digits, moves, log):
            runs = pool.map(watch, [(seed, masks, digits, moves, b) for b in range((1 << log) // BATCH)], 4)
            assert not sum(r[3] for r in runs), "an accepted attempt gave a bound"
            total = [sum(r[k] for r in runs) for k in (1, 5, 2, 4, 6)]
            fits = f", a guess fits the identity in {total[2]} of {total[4]} tried" * ("identity" in moves)
            print(f"key {seed}, {name}, 2^{log} attempts: {total[0] / 2 ** log:.3f} of them pass, {total[1] / 2 ** log:.2f} coefficients of psi in the arc{fits}, false bounds {total[3]}")
            return runs

        def line(kind, text, runs, log, name):
            key, part = KEYS[seed], runs[:int(2 ** log) // BATCH]
            count, s = secret(pool, part, name, L if name == "s1" else K)
            true = key.s1 if name == "s1" else key.s2
            text = f"key {seed}, {text}, 2^{log} attempts: {count} bounds, {int((s == true).sum())} of {true.size} coefficients right, correlation {slope(s, true)}"
            m.report(kind, text, stock_takes(key.pk, s if name == "s1" else first_part(key.A, key.t, s)), words)

        for seed in range(len(KEYS)):
            runs = run("no digits", seed, 1, 0, ["low bits"], 18)
            line("too few", "no digits, low bits of psi'", runs, 17, "low bits")
            line("event", "no digits, low bits of psi'", runs, 18, "low bits")
            runs = run("no masks", seed, 0, 1, ["identity"], 19)
            line("too few", "no masks, wraps of psi", runs, 18, "s1")
            line("event", "no masks, wraps of psi", runs, 19, "s1")
            line("too few", "no masks, wraps of psi'", runs, 17, "s2")
            line("event", "no masks, wraps of psi'", runs, 18, "s2")
        seed = 0
        runs = run("all rules", seed, 1, 1, ["low bits", "identity"], 18)
        line("control", "all rules, low bits of psi'", runs, 18, "low bits")
        found = sum(r[2] for r in runs)
        m.report("control", f"key {seed}, all rules, 2^18 attempts: a guess fits the identity in {found}", found, words)
