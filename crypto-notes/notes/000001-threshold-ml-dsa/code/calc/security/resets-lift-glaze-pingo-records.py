"""Pingo with bound pools: records of copies and a later read of f good signers give the key (proofs/resets-lift-glaze.md, section 2.5).

Run: python3 resets-lift-glaze-pingo-records.py   (about three minutes on four cores)
Model: the ramp row of specs/pingo.md at 5 of 5, in blocks of 16 attempts, with nobody corrupt. Two parties are good, and their stores are read after the last release.
The other three are resumed once in the engine of each pool and 15 times at Prove in each block, and no copy lasts. The coordinator uses only the blocks of the turns that
serve it. Keys, latents, nonces, scores, the coin and the window have their true sizes, in floating point and at the roots of X^256 + 1, as in randomness-pingo-copy.py.
The reader is handed what resets-lift-glaze-pingo-play.py opens from such records: the coins, and each direction of a copied signer less the mean of its block. The stores
give the pieces and noises that the good parties hold and the masks of their scores, and no nonce. The reader also sees challenges, rotations, masked coins and scores, and at
a release the second part of the summed response under the rounding of the cells. It fits kappa on the sums of scores of the attempts up to the call, then the rests on the
releases, by least squares. It rounds the 1,280 values that lie nearest to an integer and solves for the first part, with no lattice reduction.
Each block has a call (16 attempts all miss the window with a chance under 0.2%).
Control: records that stay shut, so the directions are those of other blocks, and kappa is handed over.
"""
from itertools import combinations
from multiprocessing import Pool

import numpy as np
from scipy.stats import chi

from _mldsa65 import K, L, N, Q, TAU, apply, centre, expand_a, forges, intt, ntt, pack, power2round, report, solve

STEP, CELL, BLOCK, B = np.log(2) / 256, 5592406, 16, 0.0658
LOW, HIGH, BETA = 396, 2612, (356553 / 2**20, 133444 / 2**20)
V = np.repeat([115000**2 // 3, 20250**2 // 3 - CELL], [5, 6])[:, None]
SETS = list(combinations(range(5), 2))
TWIST = np.exp(-1j * np.pi * np.arange(N) / N)
roots = lambda a: np.fft.fft(a * TWIST)[..., :128]  # one root of each conjugate pair
back = lambda v: (np.fft.ifft(np.concatenate([v, v[..., ::-1].conj()], -1)) / TWIST).real
inner = lambda a, b: (a * b.conj()).real.sum(-1) / 128
unit = lambda v: v / np.linalg.norm(v, axis=-1, keepdims=True)
spread = lambda v: (v[..., :128] + 1j * v[..., 128:256]) * np.float32(128**0.5)  # 256 orthonormal coordinates, at the roots
share = lambda i, A, piece: sum(s / len(set(A) - set(U)) for U, s in piece.items() if i not in U)  # a piece is named by the two parties that lack it


def rest(i, A, piece, noise):
    estimate = lambda G: noise[G] + sum(s for U, s in piece.items() if not set(U) & set(G))
    return share(i, A, piece) - sum(BETA[len(set(G) & set(A)) - 1] * estimate(G) for G in noise if i in G)


rng = np.random.default_rng(11)
grid = lambda one, two: np.rint(rng.standard_normal((11, N)) * np.sqrt(np.repeat([one, two], [5, 6]))[:, None]) / 1024
while True:
    PIECE, NOISE, SHAPE = {U: grid(198298641, 8322213) for U in SETS}, {G: grid(224716716, 9430928) for G in SETS}, {}
    for A in combinations(range(5), 3):
        for i in A:
            x = roots(rest(i, A, PIECE, NOISE))
            gamma = (abs(x)**2 / V).sum(0)
            SHAPE[i, A] = x, gamma, np.sqrt(gamma / (1 - max(32 * 1183**2 / V[0, 0], 1200**2 / V[-1, 0]))) * 1.001
    if all(49 * (k**2).mean() + 44.76 * (k**2).std() <= B * B for _, _, k in SHAPE.values()):
        break
KEY, RHO = np.floor(sum(PIECE.values())).astype(np.int64), rng.bytes(32)
FRACTION, MATRIX = sum(PIECE.values()) - KEY, expand_a(RHO)
T = (apply(MATRIX, KEY[:L]) + KEY[L:]) % Q
PK = RHO + pack(power2round(T)[0], 10)
POOL = []
while len(POOL) < 20000:
    c = np.zeros(N)
    c[rng.choice(N, TAU, replace=False)] = rng.choice([-1, 1], TAU)
    if (abs(roots(c))**2).std() <= 44.76:
        POOL.append(roots(c))
POOL, TURN = np.array(POOL, dtype=np.complex64), roots(np.eye(N)).astype(np.complex64)
RADII = chi.isf(2.0**-86 + rng.random(1 << 20), 257).astype(np.float32)
a = unit(rng.standard_normal((1 << 12, BLOCK, 257)))
diff = a - a.mean(1, keepdims=True)
ALONG = (diff * a).sum(-1).ravel().astype(np.float32)  # a direction less the mean of its block: the part along the direction, and the length of the other part
ACROSS = np.sqrt((diff**2).sum(-1).ravel() - ALONG**2).astype(np.float32)


def chunk(job):
    """Attempts of one turn, each the next of its block until one lies in the window. Gives the sums of the two regressions."""
    A, GOOD, seed, m = job
    r, key = np.random.default_rng(seed), tuple(sorted(A))
    normal = lambda *s: r.standard_normal(s, dtype=np.float32)
    white = lambda *s: spread(normal(*s, 256))
    c = POOL[r.integers(len(POOL), size=m)] * TURN[r.integers(N, size=m)]
    theta, latent, seen = {}, {}, {}
    for i in A:
        w = unit(normal(m, 257))  # the rotated direction
        kc = SHAPE[i, key][2].astype(np.float32) * c
        latent[i] = RADII[r.integers(len(RADII), size=m), None] * w
        theta[i] = -(inner(kc, spread(latent[i])) + np.sqrt(B * B - inner(kc, kc)) * latent[i][:, 256]) - B * B / 2
        if i not in GOOD:
            other, at = normal(m, 257), r.integers(len(ALONG), size=m)
            seen[i] = ALONG[at, None] * w + ACROSS[at, None] * unit(other - (other * w).sum(-1, keepdims=True) * w)
    score = {i: (lambda y: np.floor(y) + (r.random(m) < np.expm1(STEP * (y - np.floor(y))) / np.expm1(STEP)))(x / STEP).astype(np.int64) for i, x in theta.items()}
    coin, mask = np.floor(r.exponential(size=m) / STEP).astype(np.int64), {i: r.integers(0, 2**13, m) for i in A}
    coin[coin >= 256 * 12] += 5376 - 256 * (coin[coin >= 256 * 12] // 256)
    d, sent = (coin + sum(mask.values())) % 2**13, {i: (score[i] - mask[i]) % 2**13 for i in A}
    v = (d + sum(sent.values())) % 2**13
    called = np.flatnonzero((LOW <= v) & (v < HIGH))
    z = white(len(called), 6) * np.sqrt(CELL * 3)
    for i in A:
        x, gamma, kappa = SHAPE[i, key]
        n0 = white(len(called), 11) * np.sqrt(V)
        pull = spread(latent[i][called]) / kappa - (1 - np.sqrt(1 - gamma / kappa**2)) / gamma * (x.conj() * n0 / V).sum(1)
        z = z + (n0 + x * pull[:, None] + c[called, None] * roots(share(i, A, PIECE)))[:, L:]
    # The reader.
    total = centre(d - coin + sum(sent[i] if i not in GOOD else -mask[i] for i in A), 2**12) * STEP + len(seen) * B * B / 2
    F = -RADII.mean() * np.concatenate([np.concatenate([(c * spread(g).conj()).real / 128, g[:, 256:]], -1) for g in seen.values()], -1).astype(np.float64)
    g = [RADII.mean() * spread(np.stack([x[called] for x in seen.values()]))]
    g.append(np.roll(g[0], 1, 1))
    return len(called), F.T @ F, F.T @ total, np.array([np.einsum("bjr,ibr->ijr", z, y.conj()) for y in g]), np.array([(abs(y)**2).sum(1) for y in g])


def weights(good, counts):
    """The combination of rests with the least error that gives the hidden piece and cancels the hidden noises."""
    hidden = [(good, None)] + [(None, G) for G in SETS if not set(G) & set(good)]
    M = np.array([[rest(i, A, {U: float(U == X) for U in SETS}, {G: float(G == Y) for G in SETS}) for A in counts for i in A if i not in good] for X, Y in hidden])
    n = np.array([counts[A] for A in counts for i in A if i not in good], float)
    return n * (M.T @ np.linalg.pinv(M @ (n[:, None] * M.T))[:, 0])


def first_part(guess):
    """s1 from the 1,280 surest values of the second part. Five polynomials fix s1, and the sure places of the sixth give the errors at their 256 or fewer unsure places."""
    right, unsure = (T - np.rint(guess).astype(np.int64)) % Q, np.zeros(K * N, bool)
    unsure[np.argsort(-abs(guess - np.rint(guess)).ravel(), kind="stable")[:N]] = True
    unsure = unsure.reshape(K, N)
    last = np.array([solve(MATRIX[:L, :, p].T, MATRIX[L, :, p])[0] for p in range(N)]).T  # the sixth row of A as a combination of the other five
    turn = lambda m, t: np.concatenate([-m[N - t:], m[:N - t]])
    columns = np.array([turn(intt(last[j]), t) for j, t in zip(*np.nonzero(unsure[:L]))]).T
    errors = solve(columns[~unsure[L]], (intt((last * ntt(right[:L]) % Q).sum(0)) - right[L])[~unsure[L]])[0]
    right[:L][unsure[:L]] -= errors
    return centre(intt(np.array([solve(MATRIX[:L, :, p], y)[0] for p, y in enumerate(ntt(right[:L]).T)]).T))


def attack(good, sums, shut):
    piece = {U: s * (U != good) for U, s in PIECE.items()}
    noise = {G: s * bool(set(G) & set(good)) for G, s in NOISE.items()}
    rests, off = [], []
    for A, (_, gram, right, top, bottom) in sums.items():
        for n, i in enumerate(i for i in A if i not in good):
            true = SHAPE[i, tuple(sorted(A))][2]
            kappa = true if shut else np.linalg.solve(gram, right)[129 * n:129 * n + 128]
            rests.append(back(kappa * top[shut, n] / bottom[shut, n]) - rest(i, A, piece, noise)[L:])
            off.append((kappa / true - 1).std())
    guess = sum(w * x for w, x in zip(weights(good, {A: x[0] for A, x in sums.items()}), rests)) + (sum(piece.values()) - FRACTION)[L:]
    return (guess - KEY[L:]).std(), max(off), forges(PK, first_part(guess), np.random.default_rng(0))


def play(pool, good, turns, steps):
    """turns gives the share of each turn that is used, in chunks of attempts."""
    sums, at = {}, 0
    print(f"parties {good[0]} and {good[1]} are good; turns and shares {turns}; weights on the rests of the copied signers {np.round(weights(good, turns), 2) + 0}")
    for n, step in enumerate(steps):
        jobs = [(A, good, (*good, *A, k), 4000) for A, share_ in turns.items() for k in range(at * share_, (at + step) * share_)]
        for (A, *_), out in zip(jobs, pool.imap(chunk, jobs)):
            sums[A] = [x + y for x, y in zip(sums[A], out)] if A in sums else out
        at += step
        error, off, got = attack(good, sums, 0)
        count = sum(x[0] for x in sums.values())
        text = f"{count / 1000:.0f} thousand releases (2^{np.log2(count):.1f}), error {error:.2f} on the second part, kappa within {100 * off:.1f}%"
        if n < len(steps) - 1:
            print(f"        | {text} | {'forged' if got else 'no forgery'}", flush=True)
    report("event", text, got, ("forged", "no forgery"))
    error, _, got = attack(good, sums, 1)
    report("control", f"the same releases, error {error:.1f}", got, ("forged", "no forgery"))


if __name__ == "__main__":
    with Pool(4) as pool:
        play(pool, (0, 1), {(0, 1, 2): 1, (1, 2, 3): 1, (3, 4, 0): 1, (4, 0, 1): 1}, (25, 10, 10, 15))
        play(pool, (0, 2), {(0, 1, 2): 4, (1, 2, 3): 3, (4, 0, 1): 3}, (14, 6, 6, 8))
