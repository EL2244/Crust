"""Three values that a signer of ML-DSA-65 keeps to itself, shown to an onlooker (the table in ideas/ground/mldsa.md).

Run: python3 code/calc/run.py security/attacks-signer-leaks.py
All sizes are those of ML-DSA-65. Keys, and the nonces of plays 1 and 2, come from a seeded generator. In play 3 the
signer runs the loop of FIPS 204 (Algorithm 7) with SHAKE256. A play hands the onlooker the public key and the named
values, and nothing else. It gains if OpenSSL's verifier takes its signature on a message that was never signed.
1. w = A y in full beside a signature: A z - w = c A s1, which is solved at each root. Control: the high bits of w.
2. Two signatures on one nonce: z - z' = (c - c') s1. Control: two nonces.
3. The challenge and the response of each rejected attempt. A nonce lies in (-2^19, 2^19], so a coefficient z of the
   response bounds the coefficient x of c s1: x >= z - 2^19 and x <= z + 2^19 - 1. The onlooker keeps the bounds that lie
   within REACH of zero, fits s1 to them and rounds. A line marked 'too few' makes the same move on fewer attempts.
   Control: released responses give no such bound. A second control takes the edge of their own range for the edge of
   the nonce, and prints the correlation of the fit with s1, beside that of as many bounds from rejected responses.
The fourth row of the table, untested partial responses, is played by code/experiments/leak-demo.
"""
import os

os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import hashlib
from multiprocessing import Pool

import numba
import numpy as np

import _mldsa65 as m
from _mldsa65 import BETA, GAMMA1, GAMMA2, K, L, N, OMEGA, Q, TAU
from _stock_judge import stock_takes

REACH = 40  # 2.2 deviations of a coefficient of c s1
BATCH, BATCHES = 1 << 12, 24  # messages in a batch, and batches
ZETAS = np.array([pow(1753, int(format(i, "08b")[::-1], 2), Q) for i in range(N)], dtype=np.int64)


def parts(sig):
    ct, z, _ = m.sig_decode(sig)
    return m.sample_in_ball(ct), z


def passing(key, rng, messages):
    """A nonce on which each of the messages passes, with the signatures."""
    while True:
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N))
        sigs = [m.stock_attempt(key, m.message_hash(key.pk, x), y) for x in messages]
        if all(sigs):
            return y, sigs


def from_commitment(pk, sig, w):
    A, (c, z) = m.expand_a(pk[:32]), parts(sig)
    image = m.ntt(m.apply(A, z) - w) * m.inverse(m.ntt(c)) % Q
    return m.centre(m.intt(np.array([m.solve(A[:, :, i], image[:, i])[0] for i in range(N)]).T))


def from_pair(a, b):
    (c, z), (c2, z2) = parts(a), parts(b)
    return m.divide(z - z2, c - c2)


# The signer's loop, for many messages at once.
@numba.njit
def commit(A, masks, y, w, packed):
    """ExpandMask's decoding, w = A y and the packed high bits."""
    hat, row = np.empty((L, N), np.int64), np.empty(N, np.int64)
    for a in range(len(masks)):
        for j in range(L):
            for i in range(N // 2):
                b = masks[a, j, 5 * i:5 * i + 5].astype(np.int64)
                y[a, j, 2 * i] = GAMMA1 - (b[0] | b[1] << 8 | (b[2] & 15) << 16)
                y[a, j, 2 * i + 1] = GAMMA1 - (b[2] >> 4 | b[3] << 4 | b[4] << 12)
            hat[j] = y[a, j] % Q
            at, size = 0, 128
            while size:
                for start in range(0, N, 2 * size):
                    at += 1
                    for i in range(start, start + size):
                        t = ZETAS[at] * hat[j, i + size] % Q
                        hat[j, i + size], hat[j, i] = (hat[j, i] - t) % Q, (hat[j, i] + t) % Q
                size //= 2
        for k in range(K):
            row[:] = 0
            for j in range(L):
                row += A[k, j] * hat[j]
            row %= Q
            at, size = N, 1
            while size < N:
                for start in range(0, N, 2 * size):
                    at -= 1
                    for i in range(start, start + size):
                        t = row[i]
                        row[i] = (t + row[i + size]) % Q
                        row[i + size] = (Q - ZETAS[at]) * (t - row[i + size]) % Q
                size *= 2
            for i in range(N):
                w[a, k, i] = row[i] * 8347681 % Q
            for i in range(N // 2):
                packed[a, 128 * k + i] = split(w[a, k, 2 * i])[0] | split(w[a, k, 2 * i + 1])[0] << 4


@numba.njit
def split(r):
    """Decompose, for r in [0, q)."""
    r0 = r % (2 * GAMMA2)
    if r0 > GAMMA2:
        r0 -= 2 * GAMMA2
    return (0, r0 - 1) if r - r0 == Q - 1 else ((r - r0) // (2 * GAMMA2), r0)


@numba.njit
def times(c, s):
    out = np.zeros(s.shape, np.int64)
    for e in range(N):
        if c[e]:
            out[:, e:] += c[e] * s[:, :N - e]
            out[:, :e] -= c[e] * s[:, N - e:]
    return out


@numba.njit
def respond(streams, y, w, s1, s2, t0, c, passed):
    """SampleInBall, the response in place of y, and the tests."""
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
        y[a] += times(c[a], s1)
        passed[a] = np.abs(y[a]).max() < GAMMA1 - BETA
        if passed[a]:
            r = (w[a] - times(c[a], s2)) % Q
            for x in r.ravel():
                passed[a] &= abs(split(x)[1]) < GAMMA2 - BETA
        if passed[a]:
            moved, hints = (r + times(c[a], t0)) % Q, 0
            for x, v in zip(r.ravel(), moved.ravel()):
                hints += split(x)[0] != split(v)[0]
            passed[a] = hints <= OMEGA


def sign_batch(task):
    """Signs BATCH messages. Gives the number of attempts, and challenges and responses of rejected and of passed attempts,
    cut down to the coefficients near the edge of their range."""
    seed, batch = task
    key, secret = KEYS[seed], m.shake256(b"K%d" % seed, 32)
    mus = [m.message_hash(key.pk, b"message %d" % i) for i in range(batch * BATCH, (batch + 1) * BATCH)]
    seeds = [m.shake256(secret + bytes(32) + mu, 64) for mu in mus]
    left, kappa, attempts, shown = list(range(BATCH)), 0, 0, ([], [])
    while left:
        n, shake = len(left), hashlib.shake_256
        tails = [(kappa + j).to_bytes(2, "little") for j in range(L)]
        masks = b"".join(shake(seeds[a] + tail).digest(640) for a in left for tail in tails)
        y, w, packed = np.empty((n, L, N), np.int64), np.empty((n, K, N), np.int64), np.empty((n, 128 * K), np.uint8)
        commit(key.A, np.frombuffer(masks, np.uint8).reshape(n, L, 640), y, w, packed)
        streams = b"".join(shake(shake(mus[a] + row.tobytes()).digest(48)).digest(272) for a, row in zip(left, packed))
        c, passed = np.empty((n, N), np.int8), np.empty(n, np.bool_)
        respond(np.frombuffer(streams, np.uint8).reshape(n, 272), y, w, key.s1, key.s2, key.t0, c, passed)
        if batch == 0 and kappa == 0:
            for a in range(64):  # the loop agrees with the plain form of the signer
                nonce = y[a] - m.zmul(c[a].astype(np.int64), key.s1)
                assert passed[a] == bool(m.stock_attempt(key, mus[a], nonce))
        for kind, edge in ((0, GAMMA1 - REACH), (1, GAMMA1 - BETA - REACH)):
            a, j, i = np.nonzero((np.abs(y) >= edge) & (passed == kind)[:, None, None])
            shown[kind].append((c[a], j.astype(np.int8), i.astype(np.uint8), y[a, j, i].astype(np.int32)))
        left, kappa, attempts = [a for a, ok in zip(left, passed) if not ok], kappa + L, attempts + n
    return attempts, [[np.concatenate(x) for x in zip(*kind)] for kind in shown]


# The onlooker.
def bounds(c, i, z, edge):
    """Rows a and numbers k with <a, s> >= k for one polynomial s of s1, if nonces lie in (-edge, edge]."""
    e = i.astype(np.int64)[:, None] - np.arange(N)
    rows = np.take_along_axis(c, e % N, 1) * np.where(e < 0, -1, 1).astype(np.int8)
    up = z > 0
    return np.where(up[:, None], rows, -rows), np.where(up, z - edge, -z - edge + 1)


def fit(rows, k):
    """Newton's method on a smooth count of broken bounds, made sharper step by step. Then single moves mend what is left."""
    a, s = rows.astype(np.float64), np.zeros(N)
    for width in (16, 8, 4, 2, 1, 0.5):
        for _ in range(6):
            p = 1 / (1 + np.exp(np.clip((a @ s - k + 0.5) / width, -40, 40)))
            near = p > 1e-7
            curve = (a[near] * (p * (1 - p))[near, None]).T @ a[near] / width ** 2 + np.eye(N) * 0.15
            step = np.linalg.solve(curve, a.T @ p / width - s * 0.15)
            s += step * min(1, 1 / np.abs(step).max())
    s = np.clip(np.rint(s), -4, 4).astype(np.int64)
    while (short := k - rows @ s).max() > 0:
        close = short > -2
        cost = [np.maximum(short[close, None] - move * rows[close], 0).sum(0) + 10 ** 9 * (np.abs(s + move) > 4) for move in (1, -1)]
        move, at = np.unravel_index(np.argmin(cost), (2, N))
        if cost[move][at] >= np.maximum(short, 0).sum():
            break
        s[at] += 1 - 2 * move
    return s


def one(task):
    return fit(*bounds(*task))


def from_responses(pool, shown, edge):
    c, j, i, z = (np.concatenate(x) for x in zip(*shown))
    return len(z), np.array(pool.map(one, [(c[j == p], i[j == p], z[j == p], edge) for p in range(L)]))


KEYS = [m.Key(np.random.default_rng(seed)) for seed in (0, 1)]
if __name__ == "__main__":
    KEY, words, rng = KEYS[0], ("forged", "nothing"), np.random.default_rng(2)
    y, (sig,) = passing(KEY, rng, [b"a"])
    w = m.apply(KEY.A, y)
    m.report("event", "one signature and w", stock_takes(KEY.pk, from_commitment(KEY.pk, sig, w)), words)
    m.report("control", "one signature and the high bits of w",
             stock_takes(KEY.pk, from_commitment(KEY.pk, sig, m.high(w) * 2 * GAMMA2)), words)
    m.report("event", "two signatures on one nonce", stock_takes(KEY.pk, from_pair(*passing(KEY, rng, [b"a", b"b"])[1])), words)
    m.report("control", "two signatures on two nonces", stock_takes(KEY.pk, from_pair(sig, *passing(KEY, rng, [b"b"])[1])), words)
    with Pool(4) as pool:
        for seed, key in enumerate(KEYS):
            runs = pool.map(sign_batch, [(seed, batch) for batch in range(BATCHES)], 1)
            for kind, upto in (("too few", 10), ("event", BATCHES)):
                attempts, signed = sum(r[0] for r in runs[:upto]), upto * BATCH
                count, s1 = from_responses(pool, [r[1][0] for r in runs[:upto]], GAMMA1)
                text = f"key {seed}, 2^{np.log2(signed):.1f} signatures and 2^{np.log2(attempts - signed):.1f} rejected attempts: {count} bounds"
                m.report(kind, text, stock_takes(key.pk, s1), words)
            released = [r[1][1] for r in runs]
            count = sum((np.abs(r[3]) >= GAMMA1 - REACH).sum() for r in released)
            m.report("control", f"key {seed}, the released responses of this run: {count} bounds", count, words)
            count, s1 = from_responses(pool, released, GAMMA1 - BETA)
            cut = [[np.concatenate(x)[:count] for x in zip(*(r[1][0] for r in runs))]]
            near = lambda s: f"{abs((s * key.s1).sum()) / np.sqrt(max((s * s).sum(), 1) * (key.s1 ** 2).sum()):.1f}"
            text = f"key {seed}, the {count} largest released coefficients: correlation {near(s1)}, against {near(from_responses(pool, cut, GAMMA1)[1])}"
            m.report("control", text, stock_takes(key.pk, s1), words)
