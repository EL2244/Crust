"""Moulin's signing layer: how many responses give the key once the rejection test no longer holds them back.

Run: python3 attacks-moulin-rejected-responses.py   (about five minutes on four cores; needs numpy, numba and cryptography)

The coordinator knows w, c, z and t, so it reads z' = y' + c s2 from each response that leaves (specs/moulin-signing.md, section 7.3).
Part 1 runs the test itself at the widths, noise, window and cells of the small set, on the one direction that matters: the shift c s.
Part 2 plays the attack on an ML-DSA-65 key with both widths of the nonce divided by k. The attacker adds up c* z', solves least
squares, rounds s2, solves for s1 and signs. It wins only if the verifier of the package cryptography takes the signature.
The count grows with the square of the width, so the count at the true width is k^2 times the measured one.
Ideal: nonces and dithers are Gaussian, the dither is that of f + 1 honest parties, challenges are uniform, and part 2 accepts with chance p e^theta.
Where b does not follow theta, v is the true one plus an independent uniform error. Solving by polynomials needs five of the six whole, and solving by coefficients the 1,280 surest.
The factor 1 - p for refused responses is played at small p, and part 1 carries it to the true chance.
"""
import os
from concurrent.futures import ProcessPoolExecutor
from math import exp, log2, sqrt

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numba
import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65 as M

Q, P, VAR = M.Q, 240 * M.Q * 2**13 + 1, 472433829120
SCALES, DITHERS, WINDOW = (5, 20), (11432, 1810), (1341888974713, 10705314658420)
TH = [35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929, 34757904388039, 34331561979729,
      33479753327689, 31783118078596, 28444844837152, 22182373592940, 14379542418763, 2514429550063]
WIDE = tuple(sqrt(VAR) / (2 * g) for g in SCALES)


# Part 1. One attempt is its value along the shift, in units of the deviation of x.
def test(beta, lie, count, rng):
    """The chance of b = 1, and the mean shift of accepted and of refused responses as a share of c s. beta is the length of the shift, 0.040 to 0.045 on keys of FIPS 204."""
    x = rng.standard_normal(count)
    theta = -(x * beta + beta**2 / 2)
    noise = sum((rng.integers(0, 2**46, count) < TH[i]).astype(np.int64) << (31 + i) for i in range(11))
    top = rng.integers(0, 2**46, count)
    noise += ((top < TH[11]).astype(np.int64) + (top < TH[12]) << 42) + rng.integers(0, 2**31, (4, count)).sum(0)
    r = rng.integers(0, P, count)
    v = (np.rint(6 * VAR * theta).astype(np.int64) + noise + r + lie(count)) % P
    lo = r >> 37 << 37
    up, down = (v - lo) % P, (v - np.minimum(lo + 2**37, P) + 1) % P
    b = (WINDOW[0] <= down) & (down <= up) & (up < WINDOW[1])
    return b.mean(), (x[b] / beta + 1).mean(), (x[~b] / beta + 1).mean()


# Part 2.
@numba.njit(fastmath=True)
def slide(out, long, starts, signs):
    """The signed sum of the windows of 256 values at these starts."""
    out[:] = 0
    for i in range(49):
        window, sign = long[starts[i]:starts[i] + 256], signs[i]
        for j in range(256):
            out[j] += sign * window[j]


@numba.njit(fastmath=True)
def responses(gram1, s2, count, k, p, rng):
    """Sums of c* z' and of c* c over released responses, and their count. p = 0 releases all, p > 0 the refused ones and p < 0 the accepted ones."""
    sums, gram, seen, order = np.zeros((6, 256)), np.zeros(256), 0, np.arange(256)
    places, signs = np.zeros(49, np.int64), np.zeros(49, np.float32)
    long, out, auto, shift = np.zeros(512, np.float32), np.zeros(256, np.float32), np.zeros(256, np.float32), np.zeros((6, 256), np.float32)
    wide1, wide2, dither = WIDE[0] / k, WIDE[1] / k, DITHERS[1] / k
    for _ in range(count):
        long[:] = 0
        draws = rng.random(98)
        for i in range(49):
            j = i + int(draws[i] * (256 - i))
            order[i], order[j] = order[j], order[i]
            places[i], signs[i] = order[i], 1 if draws[49 + i] < 0.5 else -1
            long[places[i]], long[256 + places[i]] = signs[i], -signs[i]
        slide(auto, long, places, signs)
        for b in range(6):
            slide(shift[b], s2[b], 256 - places, signs)
        if p:
            x, first = wide2 * rng.standard_normal((6, 256)), (auto * gram1).sum()
            theta = -((2 * x + shift) * shift).sum() / (2 * wide2**2) - (2 * wide1 * sqrt(first) * rng.standard_normal() + first) / (2 * wide1**2)
            if (rng.random() < abs(p) * exp(theta)) == (p > 0):
                continue
            z = np.rint(x + dither * rng.standard_normal((6, 256))) + shift
        else:
            z = np.rint(sqrt(wide2**2 + dither**2) * rng.standard_normal((6, 256))) + shift
        seen += 1
        gram += auto
        for b in range(6):
            long[:256], long[256:] = z[b], -z[b]
            slide(out, long, places, signs)
            sums[b] += out
    return sums, gram, seen


@numba.njit
def eliminate(rows):
    """Solves a square system modulo q, with the right side in the last column. The flag tells whether it has full rank."""
    n = rows.shape[0]
    for c in range(n):
        pivot = c
        while pivot < n and rows[pivot, c] == 0:
            pivot += 1
        if pivot == n:
            return rows[:, n], False
        top = rows[pivot].copy()
        rows[pivot] = rows[c]
        inverse, base, e = 1, top[c], Q - 2
        while e:
            if e & 1:
                inverse = inverse * base % Q
            base, e = base * base % Q, e >> 1
        rows[c] = top * inverse % Q
        for i in range(c + 1, n):
            f, row, top = np.uint64(Q - rows[i, c]), rows[i, c:], rows[c, c:]
            for j in range(n + 1 - c):
                row[j] = (np.uint64(row[j]) + f * np.uint64(top[j])) % np.uint64(Q)
    for c in range(n - 1, 0, -1):
        rows[:c, n] = (rows[:c, n] + (Q - rows[:c, c]) * rows[c, n]) % Q
    return rows[:, n], True


def forges(pk, s1, rng, message=b"never approved"):
    if np.abs(s1).max() > 4:
        return False
    A, t1, mu = M.expand_a(pk[:32]), M.unpack(pk[32:], 10).reshape(6, 256), M.message_hash(pk, message)
    for _ in range(300):
        y = rng.integers(-M.GAMMA1 + 1, M.GAMMA1 + 1, (5, 256)) // 2
        ct, c = M.challenge(mu, M.high(M.apply(A, y)))
        if sig := M.finish(A, t1, M.high(M.apply(A, y)), ct, c, y + M.zmul(c, s1)):
            try:
                return MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message) is None
            except InvalidSignature:
                return False
    return False


def estimate(sums, gram, gain):
    twist = np.exp(1j * np.pi * np.arange(256) / 256)
    return (np.fft.ifft(np.fft.fft(sums * twist) / np.fft.fft(gram * twist)) / twist).real / gain


def by_polynomials(A, t, guess, pk, rng):
    """s1 from five whole polynomials of the rounded estimate."""
    rest = M.ntt(t - np.clip(np.rint(guess), -4, 4).astype(np.int64))
    for out in range(6):
        keep = [j for j in range(6) if j != out]
        slots = [eliminate(np.concatenate([A[keep, :, i], rest[keep, i, None]], 1))[0].copy() for i in range(256)]
        if forges(pk, M.centre(M.intt(np.array(slots).T)), rng):
            return True
    return False


def by_coefficients(A, t, guess, pk, rng):
    """s1 from the 1,280 coefficients of the estimate that lie nearest to a value of the key."""
    near = np.clip(np.rint(guess), -4, 4)
    doubt = np.where(np.abs(guess) > 4, 0, np.abs(guess - near)).ravel()
    columns, at = M.intt(A), np.arange(256)
    rows = []
    for place in np.argsort(doubt, kind="stable")[:1280]:
        j, i = divmod(place, 256)
        row = columns[j][:, (i - at) % 256] * np.where(at <= i, 1, -1) % Q
        rows.append(np.append(row.ravel(), (t[j, i] - int(near[j, i])) % Q))
    s1, whole = eliminate(np.array(rows))
    return whole and forges(pk, M.centre(s1.reshape(5, 256)), rng)


def play(job):
    """Attempts in steps of a quarter of a bit. The first counts at which each way of solving forges, and for the judge the slope of the last estimate on s2."""
    k, p, seed = job
    rng = np.random.default_rng(seed)
    key = M.Key(rng)
    given = sum(M.zmul(s, M.conjugate(s)) for s in key.s1).astype(np.float32), np.concatenate([-key.s2, key.s2], 1).astype(np.float32)
    sums, gram, made, seen, won = np.zeros((6, 256)), np.zeros(256), 0, 0, {}
    for step in range(-5, 4) if p >= 0 else [15]:
        upto = int(2 ** (28 + step / 4) / k**2 * (1 - max(p, 0)))
        more = responses(*given, upto - made, k, p, rng)
        sums, gram, seen, made = sums + more[0], gram + more[1], seen + more[2], upto
        guess = estimate(sums, gram, made / seen if p > 0 else 1)
        for name, solve in (("coefficients", by_coefficients), ("polynomials", by_polynomials)):
            if name not in won and solve(key.A, key.t, guess, key.pk, np.random.default_rng(seed)):
                won[name] = made, seen
        if len(won) == 2:
            break
    return won, made, seen, (guess * key.s2).sum() / (key.s2**2).sum()


if __name__ == "__main__":
    rng, count, zero = np.random.default_rng(1), 2**23, lambda n: 0
    print("1. The test at the true widths: chance of b = 1; mean shift of accepted and of refused responses, as a share of c s")
    p, accepted, refused = test(0.042, zero, count, rng)
    print(f"  true v: {p:.3f}; {accepted:.2f}, {refused:.2f}; 1 / (1 - p) is {1 / (1 - p):.2f}")
    print("  v plus a uniform error: %.3f; %.2f, %.2f" % test(0.042, lambda n: rng.integers(0, P, n), count, rng))
    for name, lie in (("true v", zero), ("v plus the lower end of the window and half a cell", lambda n: WINDOW[0] + 2**36)):
        print(f"  {name}, shifts of length 0.040 and 0.045: chance " + " and ".join(f"{test(b, lie, count, rng)[0]:.4f}" for b in (0.040, 0.045)))
    jobs = [(16, -0.08, 4), (8, 0, 1), (8, 0, 2), (8, 0.25, 3), (16, 0.08, 5), (16, 0, 6), (16, 0, 7), (32, 0, 8), (32, 0, 9)]
    with ProcessPoolExecutor(4) as pool:
        done = dict(zip(jobs, pool.map(play, jobs)))
    print("2. Forgeries with the widths divided by k: log2 of the count, log2 of k^2 times the count, and the slope of the last estimate on s2")
    scaled = {"coefficients": [], "polynomials": []}
    for (k, q, seed), (won, made, seen, slope) in sorted(done.items(), key=lambda x: (x[0][1] != 0, x[0][1] < 0, x[0])):
        if q < 0:
            print(f"  control, k = {k}, accepted responses alone: {'a forgery' if won else 'no forgery'} from {log2(seen):.2f} of {log2(made):.2f} attempts, and the estimate follows s2 with slope {abs(slope):.2f}")
            continue
        for name in scaled:
            n, m = won[name]
            scaled[name].append(log2(n * k**2 / (m / n if q else 1)))
            what = f"refused responses alone, p = {q}: {log2(m):.2f} of {log2(n):.2f} attempts, over (1 - p)" if q else f"all responses: {log2(n):.2f},"
            print(f"  k = {k}, by {name}, {what} scaled {scaled[name][-1]:.2f}, slope {slope:.2f}")
    print("3. At the true widths (scaled): log2 of the count, mean of the runs above")
    for name, runs in scaled.items():
        n = sum(runs) / len(runs)
        print(f"  by {name}: {n:.1f} responses where b does not follow theta; where refused ones are told apart, {n + log2(1 - p):.1f} attempts with {n + 2 * log2(1 - p):.1f} refused responses")
