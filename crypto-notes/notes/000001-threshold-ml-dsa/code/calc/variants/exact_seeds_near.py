"""The near places of released signatures give the key, and so does their number (proofs/yedoma.md, section 4, the row on Open in Table 6 and the lines under it): a fit on values.

Run: python3 exact_seeds_near.py        (about four minutes)
A stock signer runs on one key and one matrix at full size. Its challenges are drawn from the set of SampleInBall, and not hashed. No party or message is played here.
A place with u = kappa + e close to an edge of the near range bounds one coefficient e of c s2 from one side, once it is known whether the place is near. The fit reads these bounds.
1. It is given (c, z), the public key with t, and for each release the set of near places of the low part, as two openings under one last mask show it (exact_seeds_attacks.py).
2. It is given only the number of near places. Places far from an edge are near or not by u alone, and the rest of the number tells the others if they agree.
3. A model of slots that attempts share in order: the release stands first, each slot of the later attempts has a mark with chance 393/1021, and the index of the first mark shows.
   Here u is drawn uniformly among passing values, with no signer.
The counts of signatures are those at which this fit works on this key, and no lower bounds.
"""
import sys

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa
from numba import njit
from scipy.sparse import csr_matrix
from scipy.special import log_ndtr

from _fips204 import BETA, G1, G2, Q, _z, centre, challenge, expand_a, high_bits, mat, message_rep, pk_encode, power2round, sample_in_ball, sig_encode
from _ntt_layers import intt, ntt

G, Z, EDGE, FAR = 2 * G2, np.array(_z, np.int64), 60, 110      # the fit reads places with u within EDGE of 511 or of G - 512; e passes FAR, six deviations, too rarely to count
done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)


@njit
def times_a(A, v, out, work):
    """out = A v modulo q. Sums inside the transforms are not reduced, and stay under 2^32."""
    for s in range(5):
        a, m, n = work[s], 0, 128
        a[:] = v[s]
        while n:
            for at in range(0, 256, 2 * n):
                m += 1
                for i in range(at, at + n): t = Z[m] * a[i + n] % Q; a[i + n] = a[i] - t; a[i] += t
            n //= 2
    for r in range(6):
        a, m, n = out[r], 256, 1
        for i in range(256): a[i] = (A[r, 0, i] * work[0, i] + A[r, 1, i] * work[1, i] + A[r, 2, i] * work[2, i] + A[r, 3, i] * work[3, i] + A[r, 4, i] * work[4, i]) % Q
        while n < 256:
            for at in range(0, 256, 2 * n):
                m -= 1
                for i in range(at, at + n): t = a[i]; a[i] = t + a[i + n]; a[i + n] = Z[m] * (a[i + n] - t) % Q
            n *= 2
        for i in range(256): a[i] = a[i] * 8347681 % Q


@njit
def times_c(at, sign, ext, out):
    """out = c s over the integers, for ext = (-s, s)."""
    out[:] = 0
    for r in range(len(ext)):
        for k in range(49):
            for i in range(256): out[r, i] += sign[k] * ext[r, 256 - at[k] + i]


@njit(inline="always")
def split(x):
    low = x % G
    if low > G2: low -= G
    return (0, low - 1) if x - low == Q - 1 else ((x - low) // G, low)


@njit
def sign(A, s1, s2, t, t0, at, sg, z, low, near, w, e, work):
    """Passes of the stock signer up to a release, with the test on z first and w - c s2 formed as Az - ct. Gives their number, and fills c, z, LowBits(Az - ct) and the flags of near places."""
    tries, order = 0, np.arange(256)
    while True:
        tries += 1; bad = False
        for k in range(49): j = np.random.randint(k, 256); order[k], order[j] = order[j], order[k]; at[k], sg[k] = order[k], 2 * np.random.randint(0, 2) - 1
        times_c(at, sg, s1, e)
        for r in range(5):
            for i in range(256): z[r, i] = np.random.randint(1 - G1, G1 + 1) + e[r, i]; bad |= abs(z[r, i]) >= G1 - BETA
        if bad: continue
        times_a(A, z, w, work); times_c(at, sg, t, e)
        for r in range(6):
            for i in range(256): w[r, i] = (w[r, i] - e[r, i]) % Q; low[r, i] = split(w[r, i])[1]; bad |= abs(low[r, i]) >= G2 - BETA
        if bad: continue
        times_c(at, sg, t0, e); h = 0
        for r in range(6):
            for i in range(256): h += split((w[r, i] + e[r, i]) % Q)[0] != split(w[r, i])[0]
        if h > 55: continue
        times_c(at, sg, s2, e)
        for r in range(6):
            for i in range(256): kappa = G2 - split((w[r, i] + e[r, i]) % Q)[1]; near[r, i] = kappa <= 511 or kappa >= G - 512
        return tries


@njit
def collect(A, s1, s2, t, t0, count, cap):
    """One line for each place within FAR of an edge: signature, polynomial, distance of u from the edge, side and flag, with the form in s2 of the coefficient e.
    For each signature also the number of near places, and that of places further inside the near range."""
    np.random.seed(7)
    at, sg, near = np.empty(49, np.int64), np.empty(49, np.int64), np.empty((6, 256), np.bool_)
    z, work, w, e, low = np.empty((5, 256), np.int64), np.empty((5, 256), np.int64), np.empty((6, 256), np.int64), np.empty((6, 256), np.int64), np.empty((6, 256), np.int64)
    head, form, n, tries, number = np.empty((cap, 5), np.int32), np.zeros((cap, 256), np.int8), 0, 0, np.zeros((count, 2), np.int32)
    for k in range(count):
        tries += sign(A, s1, s2, t, t0, at, sg, z, low, near, w, e, work); number[k, 0] = near.sum()
        for r in range(6):      # from here on only c, LowBits(Az - ct) and the flags are read
            for i in range(256):
                u = G2 - low[r, i]; side = u > G2; d = u - (G - 512 if side else 511)
                number[k, 1] += d > FAR if side else d < -FAR
                if abs(d) <= FAR:
                    assert n < cap
                    head[n, 0], head[n, 1], head[n, 2], head[n, 3], head[n, 4] = k, r, d, side, near[r, i]
                    for j in range(49): form[n, (i - at[j]) % 256] = sg[j] if at[j] <= i else -sg[j]
                    n += 1
    return head[:n], form[:n], tries, number


@njit
def pooled(s2, count, cap):
    """The same lines for the places that the index of the first mark tells: it leaves no room for a near place among those within FAR of an edge."""
    np.random.seed(8)
    order, sg, head, form, n = np.arange(256), np.empty(49, np.int64), np.empty((cap, 5), np.int32), np.zeros((cap, 256), np.int8), 0
    for k in range(count):
        listed, first, room = np.random.binomial(1536, 2 * (2 * FAR + 1) / (G - 393)), n, np.random.geometric(393 / 1021) - 1
        assert n + listed <= cap
        if listed:
            for j in range(49): x = np.random.randint(j, 256); order[j], order[x] = order[x], order[j]; sg[j] = 2 * np.random.randint(0, 2) - 1
        for _ in range(listed):
            r, i, d, side, e = np.random.randint(0, 6), np.random.randint(0, 256), np.random.randint(-FAR, FAR + 1), np.random.randint(0, 2), 0
            for j in range(49): e += sg[j] * s2[r, 256 - order[j] + i]
            room += e <= d if side else e >= d
            if abs(d) <= EDGE:
                head[n, 0], head[n, 1], head[n, 2], head[n, 3], head[n, 4] = k, r, d, side, 0; form[n] = 0
                for j in range(49): form[n, (i - order[j]) % 256] = sg[j] if order[j] <= i else -sg[j]
                n += 1
        if room: n = first      # the index, less the places further inside, is not zero
    return head[:n], form[:n]


def bounds(head, form, flag):
    """At the low edge a place is near exactly if e >= d, and at the high edge if e <= d. Gives M and b with M s >= b."""
    d, up = head[:, 2], flag != (head[:, 3] == 1)
    return form * np.where(up, 1, -1)[:, None].astype(np.int8), np.where(up, d, -d) + ~flag
def fit(M, b):
    """Approximate message passing with damping, for coefficients that are uniform on -4 .. 4. Gives the rounded point that misses the bounds by the least sum."""
    F = csr_matrix(M, dtype=float); S = abs(F); x, v, g, best, vals = np.zeros(256), np.full(256, 20 / 3), np.zeros(len(b)), (np.inf, None), np.arange(-4, 5.)
    for step in range(300):
        V = S @ v + 0.05; a = (F @ x - V * g - b + 0.5) / np.sqrt(V); lam = np.exp(-a * a / 2 - np.log(2 * np.pi) / 2 - log_ndtr(a))
        g = (g + lam / np.sqrt(V)) / 2; w = 1 / np.maximum(S.T @ (lam * (a + lam) / V), 1e-9); L = -(vals - (x + w * (F.T @ g))[:, None])**2 / (2 * w[:, None])
        L = np.exp(L - L.max(1, keepdims=True)); L /= L.sum(1, keepdims=True); x, v = (x + L @ vals) / 2, (v + L @ vals**2 - (L @ vals)**2) / 2
        y = np.rint(x); miss = -np.minimum(F @ y - b, 0).sum()
        if miss < best[0]: best = miss, y.astype(np.int64)
        if not miss: break
    return best[1]
def repair(M, b, x):
    """Moves one coefficient by one as long as this lowers the sum by which bounds are missed."""
    x = x.copy()
    while (miss := -np.minimum(g := M @ x - b, 0).sum()):
        tight = g < 1; after = np.array([np.where(abs(x + s) > 4, miss, -np.minimum(g[tight, None] + s * M[tight], 0).sum(0)) for s in (1, -1)])
        if after.min() >= miss: break
        s, i = np.unravel_index(after.argmin(), after.shape); x[i] += 1 - 2 * s
    return x


def times(c, s): ext = np.concatenate([-s, s], 1); return sum(c[i] * ext[:, 256 - i:512 - i] for i in np.nonzero(c)[0])
def both_parts(A, t, s2):
    """s1 from t - s2 = A s1, slot by slot on five of the six rows, and s2 again from a short s1."""
    for out in range(6):
        rows = [r for r in range(6) if r != out]; M = np.concatenate([A[rows].transpose(2, 0, 1), ntt(t - s2)[rows].T[:, :, None]], 2)
        for c in range(5):
            M[:, c] = M[:, c] * np.array([pow(int(x), -1, Q) for x in M[:, c, c]])[:, None] % Q
            for r in set(range(5)) - {c}: M[:, r] = (M[:, r] - M[:, r, c][:, None] * M[:, c]) % Q
        if abs(s1 := centre(intt(M[:, :, 5].T))).max() <= 4: return s1, centre(t - intt(mat(A, ntt(s1))))
    return s1, s2
def forged(pk, A, t0, s1, s2, msg):
    """Whether OpenSSL accepts a signature that the stock signer makes with this key."""
    rng = np.random.default_rng(1)
    for _ in range(200):
        y = rng.integers(1 - G1, G1 + 1, (5, 256)); w = intt(mat(A, ntt(y))); ct = challenge(message_rep(pk, msg), high_bits(w)); c = sample_in_ball(ct)
        z, r = y + times(c, s1), (w - times(c, s2)) % Q; h = high_bits(r + times(c, t0)) != high_bits(r)
        if abs(z).max() < G1 - BETA and abs(centre(r - G * high_bits(r))).max() < G2 - BETA and h.sum() <= 55:
            try: mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(ct, z, h), msg); return True
            except Exception: return False
    return False


rng = np.random.default_rng(5); rho = rng.bytes(32); A = expand_a(rho); s1, s2 = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256))
t = (intt(mat(A, ntt(s1))) + s2) % Q; t1, t0 = power2round(t); pk = pk_encode(rho, t1); ext = lambda s: np.concatenate([-s, s], 1)
v, out = rng.integers(-G1, G1, (5, 256)), np.empty((6, 256), np.int64); times_a(A, v, out, np.empty((5, 256), np.int64))
say("the product by A", (out == intt(mat(A, ntt(v)))).all(), "it equals that of _fips204.py")
n = 2**17; head, form, tries, number = collect(A, ext(s1), ext(s2), ext(t), ext(t0), n, n * 4 // 3); close = abs(head[:, 2]) <= EDGE
say("signatures", abs(tries / n - 5.14) < 0.05, f"{n} releases at {tries / n:.2f} passes each, with {number[:, 0].mean():.2f} near places and {close.sum() / n:.2f} places within {EDGE} of an edge in the mean")
def key(name, power, head, form, flag, use, want):
    rows = [bounds(head[k], form[k], flag[k]) for r in range(6) for k in [use & (head[:, 0] < 2**power) & (head[:, 1] == r)]]
    got = np.array([repair(M, b, fit(M, b)) for M, b in rows]); whole = int((got == s2).all(1).sum()); x1, x2 = both_parts(A, t, got); new = forged(pk, A, t0, x1, x2, b"a message that nobody signed")
    say(f"{name}, 2^{power} signatures", ((x1 == s1).all() and (x2 == s2).all()) == new == (whole >= 5) == want,
        f"{whole} of 6 polynomials of s2 are whole; " + ("the key follows, and OpenSSL accepts a new signature" if new else "no key follows"))
    return got
for power, want in ((15.5, False), (16, True)): key("1. sets", power, head, form, head[:, 4] == 1, close, want)
other = rng.integers(-4, 5, (6, 256)); e = np.concatenate([(form[i:i + 4096] * other[head[i:i + 4096, 1]]).sum(1) for i in range(0, len(head), 4096)])
got = key("   control, the sets that another s2 would give", 17, head, form, np.where(head[:, 3] == 1, e <= head[:, 2], e >= head[:, 2]), close, False)
say("   the fit follows the sets", (got == other).all() and abs(np.corrcoef(got.ravel(), s2.ravel())[0, 1]) < 0.1, "it gives this other s2")
rest, listed = (number[:, 0] - number[:, 1])[head[:, 0]], np.bincount(head[:, 0], minlength=n)[head[:, 0]]; told = close & ((rest == 0) | (rest == listed))
print(f"     the number alone tells the flag at {told.sum() / close.sum():.2f} of the places within {EDGE}")
for power, want in ((16.5, False), (17, True)): key("2. numbers", power, head, form, rest > 0, told, want)
head, form = pooled(ext(s2), 2**20, 2**20 // 12)
for power, want in ((19, False), (20, True)): key("3. the first mark", power, head, form, head[:, 4] == 1, head[:, 0] >= 0, want)
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
