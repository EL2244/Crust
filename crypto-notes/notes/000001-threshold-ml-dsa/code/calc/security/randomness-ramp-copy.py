"""Rime on a ramp under copies and repeats: what shows, how fast, and what bound sessions cost and stop.

Run: python3 randomness-ramp-copy.py   (about three minutes)
Models: the rows and tables of specs/rime-wider.md, with real Gaussians, at the complex roots of X^256 + 1. Part 2 runs
true rejection by the table on one polynomial of the second part. Part 3 stands for many accept bits by their mean, with
normal errors of the variance that part 1 derives, and ends in the verifier. Part 5 runs the session's hashes with a name
in place of each nonce, on equal bytes under one name.
Controls: fresh nonces, too few bits or snapshots, and three signers of four. In part 5 all rules together are the mend.
The counts of part 3 hold for its estimator, and a finer one needs fewer.
"""
import hashlib
import re
from itertools import combinations
from math import comb, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.stats import norm

from _mldsa65 import Key, Q, centre, forges, intt, ntt, report, solve

SRC = (Path(__file__).resolve().parents[2] / "rime-wider/src/tables.rs").read_text()
table = lambda name: np.array([int(x, 16) / 2**64 for x in re.findall(r"0x[0-9a-f]{16}", SRC.split(name)[1].split("];")[0])])
# T, N, f, piece and noise variances (grid steps squared), weights, V, B, bits, K, table, sessions per signature
ROWS = [(7, 10, 3, (8738330, 347056), (28620558, 1136706), (231694, 112516, 77813), 66.5e6, 0.0414, 10, 6, "FOUR_7_10", 1.607),
        (9, 13, 4, (3324659, 132044), (70630292, 2805182), (102376, 48276, 33214), 55.5e6, 0.0415, 10, 9, "RAMP_9_13", None),
        (13, 19, 6, (359523, 14279), (243070389, 9653884), (33003, 14348, 9865), 41.6e6, 0.0419, 11, 20, "RAMP_13_19", None),
        (17, 25, 8, (29849, 1186), (580856828, 23069550), (14840, 5904, 4184), 33.2e6, 0.0427, 11, 50, "RAMP_17_25", 1.66)]
RHO, rng = (7.04, 1.403), np.random.default_rng(7)


def rest(T, N, piece, noise, beta):
    """The variance of a rest in each part."""
    g, b = N - T + 1, [x / 2**20 for x in beta]
    w = lambda k: sum(b[a] * comb(k - 1, a) * comb(g - k, 2 - a) for a in range(3))
    one = sum(comb(T - 1, k - 1) * comb(N - T, g - k) * (1 / k - w(k))**2 for k in range(1, g + 1))
    two = sum(comb(T - 1, a) * comb(N - T, 2 - a) * b[a]**2 for a in range(3))
    return [(one * v + two * u) / 2**20 for v, u in zip(piece, noise)]


def moments(tab):
    """The pass rate and the covariance of bit and score."""
    edge = np.concatenate([[-np.inf], np.linspace(-10, 10, len(tab) - 1), [np.inf]])
    return tab @ np.diff(norm.cdf(edge)), tab @ -np.diff(norm.pdf(edge))


def sessions_to_key(p, K, runs=4000):
    out = []
    for _ in range(runs):
        seen, n = np.zeros(K, bool), 0
        while True:
            n += 1
            now = np.flatnonzero(rng.random(K) < p)
            if seen[now].any():
                break
            seen[now[:2]] = True
        out.append(n)
    return np.mean(out)


print("1. rates: pass rate; some attempt passes in two given sessions; sessions on one snapshot of all signers until the key;")
print("   log2 of bits for a reading of y* r at signal over noise 1; log2 of releases for an error of 0.1 in the second part,")
print("   with one nonce reused, and with all honest nonces but one")
FACT = {}
for T, N, f, piece, noise, beta, V, B, bits, K, name, _ in ROWS:
    p, cov = moments(table(name))
    r = rest(T, N, piece, noise, beta)
    b2, cell = 49 * (1280 * r[0] / (32 * V) + 1536 * r[1] / V), 4**(23 - bits) / 12
    FACT[T] = p, cov / B, r, b2
    one, last = ((h * (V + cell)) / (49 * 0.01) for h in (T - f - 1, 1))
    print(f"   {T} of {N}: {p:.4f}; {1 - (1 - p**(2 * T))**K:.3f}; {sessions_to_key(p**T, K):.1f}; "
          f"{log2(256 * p * (1 - p) / (cov / B)**2 / b2):.1f}; {log2(one):.1f}, {log2(last):.1f}")
    assert abs(cov / B / p + 1) < 0.01 and 0.5 < b2 / B**2 < 0.8

T, N, f, piece, noise, beta, V, B, bits, K, name, _ = ROWS[0]
p, slope, r, b2 = FACT[T]
TW = np.exp(-1j * np.pi * np.arange(256) / 256)
fft = lambda x: np.fft.fft(x * TW)[..., :128]
cn = lambda *shape: (rng.standard_normal(shape) + 1j * rng.standard_normal(shape)) * sqrt(128)  # roots of standard normal coefficients
C, hit, S0 = (0, 1, 2), 3, tuple(range(7))
holders, groups = list(combinations(range(N), 4)), list(combinations(range(N), 3))


def weights(i, S):
    """The weights of pieces and noises in the rest of i for the signer set S."""
    b = {G: beta[len(set(G) & set(S)) - 1] / 2**20 for G in groups if i in G}
    return np.array([(1 / len(set(U) & set(S)) - sum(x for G, x in b.items() if set(G) <= set(U))) if i in U else 0 for U in holders]
                    + [-b.get(G, 0) for G in groups])


SD = np.sqrt(np.array([[piece[l > 4]] * len(holders) + [noise[l > 4]] * len(groups) for l in range(11)]) / 2**20)
draws = fft(rng.standard_normal((11, SD.shape[1], 256)) * SD[:, :, None])
SIGMA = np.sqrt(np.repeat([32 * V, V], [5, 6]))[:, None]
rests = lambda i, S: np.einsum("d,ldz->lz", weights(i, S), draws)

print("2. reused nonces beside good signers, 7 of 10 with three corrupt: least squares on one polynomial of the second part")
pool = np.zeros((1 << 15, 256))
np.put_along_axis(pool, rng.random(pool.shape).argpartition(49, axis=1)[:, :49], rng.choice([-1.0, 1.0], (len(pool), 49)), axis=1)
pool = fft(pool)
pool = pool[((abs(pool)**2 - 49)**2).mean(axis=1) <= 2 * 1250]
TURN, tab, R = fft(np.eye(256)[1])**np.arange(512)[:, None], table(name), np.array([rests(i, S0) for i in range(3, 7)])
GAMMA, LAST = (abs(R / SIGMA)**2).sum(axis=1), abs(R[:, -1])**2 / V


def least_squares(reused, want=1_000_000):
    fixed = cn(reused, 11, 128) * SIGMA
    h = (fixed.conj() * R[:reused] / SIGMA**2).sum(axis=1)
    n, zc, cc, zs, cs = 0, 0, 0, 0, 0
    while n < want:
        c = pool[rng.integers(len(pool), size=20000)] * TURN[rng.integers(512, size=20000)]
        whole, part = abs(c)**2 @ GAMMA.T / 128, abs(c)**2 @ LAST.T / 128
        a = rng.standard_normal(whole.shape) * np.sqrt(part)  # the reading of this polynomial of a fresh nonce
        score = a + rng.standard_normal(whole.shape) * np.sqrt(B**2 - part)
        score[:, :reused] = (c @ h.T).real / 128 + rng.standard_normal((len(c), reused)) * np.sqrt(B**2 - whole[:, :reused])
        ok = (rng.random(score.shape) < tab[np.clip(np.floor((score / B + 10) * 20).astype(int) + 1, 0, 401)]).all(axis=1)
        c, a, part = c[ok], a[ok], part[ok]
        pull = np.ones((len(c), 4)) + np.where(np.arange(4) < reused, 0, a / part)
        z = c * (pull @ R[:, -1]) + fixed[:, -1].sum(axis=0) + cn(len(c), 128) * sqrt((4 - reused) * (V + 4**13 / 12))
        n, zc, cc, zs, cs = n + len(c), zc + (z * c.conj()).sum(0), cc + (abs(c)**2).sum(0), zs + z.sum(0), cs + c.sum(0)
    return (zc - zs * cs.conj() / n) / (cc - abs(cs)**2 / n)


for reused in (1, 3, 0):
    got, aim = least_squares(reused), R[:max(reused, 1), -1].sum(axis=0)
    slope_, error = (got * aim.conj()).real.sum() / (abs(aim)**2).sum(), sqrt((abs(got - (reused > 0) * aim)**2).mean() / 256)
    model = sqrt((4 - reused) * (V + 4**13 / 12) / 49e6)
    report("event" if reused else "control", f"{reused} reused, 10^6 releases: slope on the rests {slope_:.1f}, error {error:.1f}, model {model:.1f}",
           slope_ > 0.5, ("leaks", "does not leak"))
    assert 0.85 < error / model < 1.2

print("3. accept bits alone, from snapshots of one signer after Commit, over its 84 signer sets, with no co-signer")


def view(i, bad=C):
    """The signer sets of i, the weights of all draws in its rests, and the draws that the cheaters lack."""
    sets = [S for S in combinations(range(N), T) if i in S]
    return sets, np.array([weights(i, S) for S in sets]), np.array([i in X and not set(X) & set(bad) for X in holders + groups])


def from_bits(i, nonces, m):
    """What m resumptions on each set show. truth enters the mean of the bits and the measure of errors, and nothing else."""
    sets, M, hidden = view(i)
    U, rank = np.linalg.svd(M[:, hidden])[0], np.linalg.matrix_rank(M[:, hidden])
    free, span = U[:, rank:], U[:, :rank]
    truth, known = (np.einsum("sd,ldz->zsl", M[:, x], draws[:, x]) / SIGMA.T for x in (slice(None), ~hidden))
    y = cn(128, 11, nonces)
    h = truth @ y.conj() + cn(128, len(sets), nonces) * sqrt(256 * p * (1 - p) / slope**2 / (49 * m))
    guess = np.linalg.pinv(free.T @ known) @ (free.T @ h)
    part = span @ span.T @ (h - known @ guess) @ np.linalg.pinv(guess)
    return sqrt((abs(known + part - truth)[:, :, 5:]**2).mean() * V / 256), sqrt((abs(guess - y.conj())**2).mean() / 256), part * SIGMA.T


sets, M, hidden = view(hit)
rank = np.linalg.matrix_rank(M[:, hidden])
print(f"   hidden draws {hidden.sum()}, rank {rank}, combinations free of them {len(sets) - rank}")
for kind, snaps, m in (("control", 4, 2**14), ("control", 1, 2**28), ("event", 4, 2**23), ("event", 16, 2**21)):
    e, ey, _ = from_bits(hit, snaps * K, m)
    report(kind, f"{snaps} snapshots, 2^{log2(snaps * m * len(sets)):.1f} resumptions: nonces within {ey:.2f} of a deviation, rests (deviation "
           f"{sqrt(r[1]):.2f}) within {e:.2f}", e < 0.15, ("rests show", "rests do not show"))
print(f"   deviation of the part that the cheaters lack {sqrt((M[:, hidden]**2 @ SD[-1, hidden]**2).mean()):.2f}; free combinations beside 0, 1, 2 and 3 cheaters: "
      + ", ".join(str(len(sets) - np.linalg.matrix_rank(W[:, x])) for _, W, x in (view(hit, C[:c]) for c in range(4))))

back = lambda x: (np.fft.ifft(np.concatenate([x, x[..., ::-1].conj()], -1)) / TW).real
total = back(draws[:, :len(holders)].sum(1))
key = Key(rng, np.floor(total[:5]).astype(np.int64), np.floor(total[5:]).astype(np.int64))
dark, is_piece = np.array([not set(X) & set(C) for X in holders + groups]), np.arange(len(holders) + len(groups)) < len(holders)
estimate = np.array([[set(G) <= set(X) for X in holders + groups] for G in groups if not set(G) & set(C)], float)[:, dark]


def key_from_bits(read, m, estimates):
    """The signers of read are read in turn. The sum of the hidden pieces comes from least squares with the prior, on the readings
    and, if given, the estimates, as if the errors of readings were independent and equal. Gives the wrong coefficients of s2,
    and whether a forgery verifies."""
    rows = [view(i)[1][:, dark] * view(i)[2][dark] for i in read] + [estimate] * estimates
    seen = [from_bits(i, 4 * K, m)[2][:, :, 5:] for i in read] + [np.einsum("gd,ldz->zgl", estimate, draws[5:, dark])] * estimates
    noise = np.repeat([0.03 * 2**23 / m] * len(read) + [1e-9] * estimates, list(map(len, rows)))  # 0.03 is 0.11^2 times 84/35
    W, prior = np.concatenate(rows), SD[-1, dark]**2
    gain = np.linalg.solve(W * prior @ W.T + np.diag(noise), W @ (prior * is_piece[dark]))
    found = draws[5:, is_piece & ~dark].sum(1) + np.einsum("s,zsl->lz", gain, np.concatenate(seen, 1))
    s2 = np.rint(back(found) - total[5:] % 1).astype(np.int64)
    for out in range(6):  # t has one polynomial to spare
        rows = [j for j in range(6) if j != out]
        s1 = centre(intt(np.array([solve(key.A[rows, :, z], ntt(key.t - s2)[rows, z])[0] for z in range(256)]).T))
        if abs(s1).max() < 1000:
            return (s2 != key.s2).sum(), forges(key.pk, s1, rng)
    return (s2 != key.s2).sum(), False


for kind, read, more, estimates in (("event", (3, 4, 5, 6), 3, True), ("control", (3, 4, 5, 6), -2, True), ("event", (3, 4, 5, 6), 9, False),
                                    ("control", (3, 4, 5, 6), 5, False), ("control", (3, 4, 5), 20, True)):
    wrong, won = key_from_bits(read, 2**(23 + more), estimates)
    report(kind, f"{len(read)} of the four honest signers of a set, {'given the estimates' if estimates else 'with no estimate'}, each at 2^{log2(4 * 84) + 23 + more:.1f} "
           f"resumptions: {wrong} of 1,536 coefficients of s2 wrong", won, ("forgery", "no forgery"))

print("4. deviation of the hidden sum over that of a hard key, given all estimates and the stores of f + e parties, e = 0, 1, 2, T - f - 1")
for T_, N_, f_, piece_, noise_, *_ in ROWS:
    g = N_ - T_ + 1
    wide = lambda e: (1 / (comb(N_ - f_ - e, g) * piece_[1]) + comb(g, 3)**2 / (comb(N_ - f_ - e, 3) * noise_[1]))**-0.5 / 2**10 / RHO[1]
    print(f"   {T_} of {N_}: " + ", ".join(f"{wide(e):.3f}" for e in (0, 1, 2, T_ - f_ - 1)))
    assert 1 <= wide(0) < 1.001
for T_, N_, f_ in ((7, 10, 3), (9, 13, 4)):
    held = [set(X) for X in combinations(range(f_, N_), N_ - T_ + 1) if f_ in X]
    A = np.array([[1 / len(X & set(S)) for X in held] for S in combinations(range(N_), T_) if f_ in S])
    print(f"   {T_} of {N_}: the shares of one party over its signer sets have rank {np.linalg.matrix_rank(A)} on its {len(held)} hidden pieces")

print("5. bound sessions: bytes per session sent and received, and the share of the bytes sent")
for T_, N_, f_, *_, bits_, K_, name_, runs in ROWS:
    up, down = 48 + 32 * (T_ - 1), 48 * T_ + 32
    print(f"   {T_} of {N_}: {up}; {down}; {100 * up / (64 + 192 * bits_ * K_ + 48 + 3680):.1f}%" + (f"; {up * runs:.0f} and {down * runs:.0f} per signature" if runs else ""))

H = lambda *x: hashlib.shake_256(repr(x).encode()).digest(48)
xor = lambda a, b: bytes(u ^ v for u, v in zip(a, b))
PAIR = {x: rng.bytes(32) for x in combinations(range(7), 2)}
gate = lambda j, i, ssid: H("gate", PAIR[min(i, j), max(i, j)], ssid, j, i)[:32]


class Signer:
    """The hashes of a session. rules lists handles, covers (sd leaves under the gates) and test (Flag tests the sum of the gates)."""

    def __init__(self, i, draw, rules): self.i, self.draw, self.rules = i, H("offer", i, draw), rules
    def offer(self): return H("handle", self.draw)

    def commit(self, hds):
        assert hds[self.i] == self.offer()
        self.hds, self.tk = hds, H("token", self.draw, hds if "handles" in self.rules else None)
        return H("commit", self.i, H("seed", self.tk))

    def reveal(self, cms, msg):
        self.cms, self.ssid, sd = cms, H("session", self.hds, cms, msg), H("seed", self.tk)
        for j in range(7):
            sd = xor(sd, H("cover", gate(j, self.i, self.ssid))) if j != self.i and "covers" in self.rules else sd
        return sd, [gate(self.i, j, self.ssid) if j != self.i else bytes(32) for j in range(7)]

    def flag(self, sds, total):
        whole = len(total) == 32
        for j in range(7):
            total = xor(total, gate(j, self.i, self.ssid)) if j != self.i else total
        good = len(sds) == len(self.cms) == 7 and all(H("commit", j, x) == c for j, (x, c) in enumerate(zip(sds, self.cms)))
        return (self.tk, self.ssid) if good and whole and (not any(total) or "test" not in self.rules) else None


def session(draws_, rules, msg, absent=(), hds=None, known=None):
    """What signer 3 flags. For absent signers the coordinator makes up commitments, seeds and gates, and it knows old seeds."""
    s = [Signer(j, d, rules) for j, d in enumerate(draws_)]
    hds = hds or [x.offer() for x in s]
    cms = [H("commit", j, H("made up", j, msg)) if j in absent else s[j].commit(hds) for j in range(7)]
    out = [(H("made up", j, msg), [bytes(32)] * 7) if j in absent else s[j].reveal(cms, msg) for j in range(7)]
    sds, total = [], bytes(32)
    for i, (sd, gates) in enumerate(out):
        for j in range(7):
            sd = xor(sd, H("cover", out[j][1][i])) if j != i and i not in absent and "covers" in rules else sd
        sds.append((known or {}).get(cms[i], sd))
        total = xor(total, gates[3])
    return s[3].flag(sds, total), hds, dict(zip(cms, sds))


for rules in (("handles", "covers", "test"), ("handles", "covers"), ("covers", "test")):
    old = list(range(7))
    first, hds, known = session(old, rules, 1)
    alone = session(old, rules, 2, absent=(6,), hds=hds, known=known)[0]  # all but signer 6 are corrupt or copied
    joined = session(old[:6] + [99], rules, 2, known=known)[0]  # signer 6 draws anew
    twice = [x is not None and x[0] == first[0] and x[1] != first[1] for x in (alone, joined)]
    report("mend" if len(rules) == 3 else "event", f"rules {', '.join(rules)}: without signer 6 {twice[0]}, in a new session of signer 6 {twice[1]}",
           any(twice), ("one nonce meets two tests", "one test for each nonce"))
for rules in (("handles", "covers", "test"), ("handles", "test")):
    _, hds, _ = session(list(range(7)), rules, 1, absent=(6,))
    early = session(list(range(7)), rules, 2, absent=(6,), hds=hds)[2]
    opened = any(H("commit", 3, sd) == cm for cm, sd in early.items())
    report("mend" if len(rules) == 3 else "event", f"rules {', '.join(rules)}: the seed of signer 3 on a session that signer 6 has not bound", opened, ("opens", "stays shut"))
print("6. figures of the proof: hits borne; log2 of the largest mass of a piece modulo 2^10; bits for a guess of the corrupt set")
for T, N, f, piece, *_ in ROWS:
    v, k = min(piece), np.arange(-8, 9)
    mass = np.exp(-(1024.0 * k)**2 / (2 * v)).sum() / sqrt(2 * np.pi * v)
    print(f"   {T} of {N}: {T - f - 1}; {log2(mass):.2f}; {log2(sum(comb(N, j) for j in range(f + 1))):.1f}")
    assert log2(mass) < -6.4 and 2816 * log2(mass) < -16000
