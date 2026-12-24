"""Pingo: copies of one honest signer after Commit give its rests, and at three active signers of five the key.

Run: python3 randomness-pingo-copy.py   (about five minutes on four cores)
Models: specs/pingo.md at 5 of 5 with parties 0 and 2 corrupt, on four keys for each row. Party 1 is copied after Commit in
each pool, and parties 3 and 4 run once. Blocks have 8 attempts. Keys, latents, nonces, scores, the coin and the window have
their true sizes, in floating point and at the roots of X^256 + 1. A rotation enters through the images of the three vectors
that are read. The attacker sees challenges, rotations, and at a release the second part of the honest sum under the rounding
of the cells. Messages, masks of entries and proofs are left out, and two routes read the latents.
By proofs: a snapshot is resumed 20 times. Eight runs prove each attempt once, and each of 12 more proves an attempt whose
new score is rounded the other way. The attacker is handed what such proofs show (randomness-pingo-proofs.py): each direction
less the mean of its block, and on the attempts with both roundings the inner product of the score on 256 of 257 coordinates.
By other contents: once its sd has shown, the copy scores under 300 other challenges and one mask, with no proof. Least
squares on these masked scores is played on 60 attempts of each turn. In the releases the attacker is handed kappa times
the latent under normal noise of the measured size.
The last step rounds the second part and leaves out one polynomial, or solves for its least certain coefficients (_first_part.py).
Controls: a new mask for each content; the directions of other blocks. The rules of the bound form, which stop both routes,
are not modelled. code/glaze/shared/tests/copies.rs tests them on the crate.
"""
from itertools import combinations
from multiprocessing import Pool

import numpy as np
from scipy.stats import chi

from _first_part import by_erasures, by_rounding
from _mldsa65 import *

rng, STEP, CELL, BLOCK = np.random.default_rng(7), np.log(2) / 256, 5592406, 8
TWIST = np.exp(-1j * np.pi * np.arange(N) / N)
roots = lambda a: np.fft.fft(a * TWIST)[..., :128]  # one root of each conjugate pair
back = lambda v: (np.fft.ifft(np.concatenate([v, v[..., ::-1].conj()], -1)) / TWIST).real
inner = lambda a, b: (a * b.conj()).real.sum(-1) / 128
normal = lambda *s: rng.standard_normal(s, dtype=np.float32)
unit = lambda v: v / np.linalg.norm(v, axis=-1, keepdims=True)
spread = lambda v: (v[..., :128] + 1j * v[..., 128:256]) * np.float32(128**0.5)  # 256 orthonormal coordinates, at the roots
white = lambda *s: spread(normal(*s, 256))
assert np.allclose(back(roots(np.arange(N))), np.arange(N))

POOL = []
while len(POOL) < 20000:
    c = np.zeros(N)
    c[rng.choice(N, TAU, replace=False)] = rng.choice([-1, 1], TAU)
    if (abs(roots(c))**2).std() <= 44.76:
        POOL.append(roots(c))
POOL, TURN = np.array(POOL, dtype=np.complex64), roots(np.eye(N)).astype(np.complex64)
RADII = chi.isf(2.0**-86 + rng.random(1 << 20), 257).astype(np.float32)


class Row:
    def __init__(self, first, second, B, level, piece, noise=None, beta=()):
        self.B, self.low, self.high = B, np.ceil(level / STEP), np.ceil((level + 6) / STEP)
        self.V = np.repeat([first**2 // 3, second**2 // 3 - CELL], [5, 6])[:, None]
        reserve = max(32 * 1183**2 / self.V[0, 0], 1200**2 / self.V[-1, 0])
        sets = list(combinations(range(5), 2))
        while True:
            self.piece, self.noise, self.beta = {V: piece() for V in sets}, {G: noise() if noise else 0 for G in sets}, beta
            self.shape = {}
            for A in combinations(range(5), 3):
                for i in A:
                    x = roots(self.rest(i, A))
                    gamma = (abs(x)**2 / self.V).sum(0)
                    self.shape[i, A] = x, gamma, np.sqrt(gamma / (1 - reserve)) * 1.001
            if all(49 * (k**2).mean() + 44.76 * (k**2).std() <= B * B for _, _, k in self.shape.values()):
                break
        whole = sum(self.piece.values())
        self.key = np.floor(whole).astype(np.int64)
        self.fraction, rho = whole - self.key, rng.bytes(32)
        self.A = expand_a(rho)
        self.t = (apply(self.A, self.key[:L]) + self.key[L:]) % Q
        self.pk = rho + pack(power2round(self.t)[0], 10)

    def share(self, i, A, piece=None):
        return sum(s / len(set(A) - set(V)) for V, s in (piece or self.piece).items() if i not in V)

    def rest(self, i, A, piece=None, noise=None):
        piece, noise = piece or self.piece, noise or self.noise
        est = lambda G: noise[G] + sum(s for V, s in piece.items() if not set(V) & set(G))
        return self.share(i, A, piece) - sum(self.beta[len(set(G) & set(A)) - 1] * est(G) for G in noise if i in G and self.beta)


def rounded(theta):
    y = theta / STEP
    low = np.floor(y)
    return low + (rng.random(y.shape) < np.expm1(STEP * (y - low)) / np.expm1(STEP))


def both_roundings(theta, runs=12):
    """The attempts with proofs on both roundings, if each further run proves one attempt of each block."""
    first, both = rounded(theta), np.zeros(theta.shape, bool)
    for _ in range(runs):
        new = (rounded(theta) != first) & ~both
        both[np.arange(len(new)), new.argmax(1)] |= new.any(1)
    return both


def other_contents(row, A, same_mask, count=300, attempts=60):
    """The relative errors of kappa g_0, read from the masked scores of one attempt under many challenges."""
    kappa, errors = row.shape[1, A][2], []
    for _ in range(attempts):
        g, c = rng.standard_normal(257), POOL[rng.integers(len(POOL), size=count)] * TURN[rng.integers(N, size=count)]
        score = -inner(kappa * c, spread(g)) - np.sqrt(row.B**2 - inner(kappa * c, kappa * c)) * g[256] - row.B**2 / 2
        sent = (rounded(score) - rng.integers(8192, size=1 if same_mask else count)) % 8192
        M = np.concatenate([np.rint(back(c)), np.ones((count, 1))], 1)
        got, true = -np.linalg.solve(M.T @ M, M.T @ centre(sent - sent[0], 8192))[:N] * STEP, back(kappa * spread(g))
        errors.append(np.linalg.norm(got - true) / np.linalg.norm(true))
    return np.array(errors)


class Turn:
    """The sums of the attacker's two regressions in one active set."""

    def __init__(self, row, A, hit=1, corrupt=(0, 2)):
        self.row, self.A, self.hit, self.others = row, A, hit, [j for j in A if j != hit and j not in corrupt]
        self.gram, self.right, self.calls = np.zeros((129, 129)), np.zeros(129), 0
        self.top, self.bottom = np.zeros((3, 6, 128), dtype=complex), np.zeros((3, 128))
        self.energy, self.count, self.pairs = np.zeros(128), 0, 0
        self.errors = other_contents(row, A, True)
        self.blur = (self.errors**2).mean()**0.5

    def run(self, blocks, size=2000):
        for _ in range(blocks // size):
            self.chunk(size)

    def chunk(self, m):
        row, B = self.row, self.row.B
        x, gamma, kappa = row.shape[self.hit, self.A]
        a = unit(normal(m, BLOCK, 257))
        diff = a - a.mean(1, keepdims=True)
        # O a, O diff and O e_256 for a uniform rotation O: a uniform orthonormal triple against the Gram-Schmidt basis
        along = (diff * a).sum(-1, keepdims=True)
        second = diff - along * a
        length = np.linalg.norm(second, axis=-1, keepdims=True)
        e1, e2 = a[..., 256:], second[..., 256:] / length
        w1 = unit(normal(m, BLOCK, 257))
        w2 = normal(m, BLOCK, 257)
        w2 = unit(w2 - (w2 * w1).sum(-1, keepdims=True) * w1)
        w3 = normal(m, BLOCK, 257)
        w3 = unit(w3 - (w3 * w1).sum(-1, keepdims=True) * w1 - (w3 * w2).sum(-1, keepdims=True) * w2)
        seen, last = along * w1 + length * w2, e1 * w1 + e2 * w2 + np.sqrt(1 - e1**2 - e2**2) * w3
        c = POOL[rng.integers(len(POOL), size=(m, BLOCK))] * TURN[rng.integers(N, size=(m, BLOCK))]
        kc = kappa.astype(np.float32) * c
        pad = np.sqrt(B * B - inner(kc, kc))
        dot = lambda v: inner(kc, spread(v)) + pad * v[..., 256]
        radius = RADII[rng.integers(len(RADII), size=(m, BLOCK))]
        # kappa from the inner products on 256 coordinates
        part = seen - diff[..., 256:] * last
        both = both_roundings(-radius * dot(w1) - B * B / 2)
        F = np.concatenate([(c * spread(part).conj()).real / 128, part[..., 256:]], -1)[both]
        self.gram += F.T @ F
        self.right += F.T @ dot(w1 - e1 * last)[both]
        self.pairs += both.sum()
        read = kappa.astype(np.float32) * radius[..., None] * spread(w1) + np.float32(self.blur * (kappa**2).mean()**0.5) * white(m, BLOCK)
        self.energy += (abs(read)**2).sum((0, 1))
        self.count += m * BLOCK
        # the call: the first attempt of a block whose sum lies in the window
        theta = B * normal(2, m, BLOCK) - B * B / 2
        v = rounded(-radius * dot(w1) - B * B / 2) + rounded(theta).sum(0) + np.floor(rng.exponential(size=(m, BLOCK)) / STEP)
        ok = (row.low <= v) & (v < row.high)
        b = np.flatnonzero(ok.any(1))
        k = ok[b].argmax(1)
        c, n0 = c[b, k][:, None], white(len(b), 11) * np.sqrt(row.V)
        phi = (1 - np.sqrt(1 - gamma / kappa**2)) / gamma
        pull = radius[b, k, None] * spread(w1[b, k]) / kappa - phi * (x.conj() * n0 / row.V).sum(1)
        z = n0 + x * pull[:, None] + c * roots(row.share(self.hit, self.A))
        for n, j in enumerate(self.others):  # another honest nonce, drawn given its score
            shift, y = c * row.shape[j, self.A][0] / np.sqrt(row.V), white(len(b), 11)
            size = inner(shift, shift).sum(1)
            lean = (theta[n, b, k] + B * B / 2) / B**2 + inner(y, shift).sum(1) * (1 - np.sqrt(1 - size / B**2)) / size
            z += (y - shift * lean[:, None, None]) * np.sqrt(row.V) + c * roots(row.share(j, self.A))
        z = z[:, L:] + white(len(b), 6) * np.sqrt(CELL * (1 + len(self.others)))
        shown = spread(seen[b, k]) * RADII.mean()
        for n, g in enumerate((shown, read[b, k], np.roll(shown, 1, 0))):
            self.top[n] += np.einsum("bjr,br->jr", z, g.conj())
            self.bottom[n] += (abs(g)**2).sum(0)
        self.calls += len(b)

    def kappa(self):
        return np.linalg.solve(self.gram, self.right)[:128]

    def rest(self, n):
        """The second part of the rest by proofs (0), by other contents (1), and on the directions of other blocks (2)."""
        if n == 1:  # the slope on kappa g is x / kappa^2, and the error of the reading cancels against the mean square
            return back(self.energy / (256 * self.count) * self.top[1] / self.bottom[1])
        return back(self.kappa() * self.top[n] / self.bottom[n])


def weights(row, turns):
    """The combination of rests that gives the hidden piece and cancels the hidden noises."""
    hidden = [((0, 2), None)] + ([(None, G) for G in ((1, 3), (1, 4))] if row.beta else [])
    column = lambda V, G: [row.rest(1, t.A, {U: float(U == V) for U in row.piece}, {H: float(H == G) for H in row.noise}) for t in turns]
    return np.linalg.pinv(np.array([column(*h) for h in hidden]).T)[0]


def attack(row, turns, n):
    zero = lambda d, out: {U: s * (U not in out) for U, s in d.items()}
    piece, noise = zero(row.piece, [(0, 2)]), zero(row.noise, [(1, 3), (1, 4), (3, 4)])
    hidden = sum(w * (t.rest(n) - row.rest(1, t.A, piece, noise)[L:]) for w, t in zip(weights(row, turns), turns))
    guess = hidden + (sum(piece.values()) - row.fraction)[L:]
    return [(guess - row.key[L:]).std()] + [forges(row.pk, step(row.A, row.t, guess), rng) for step in (by_rounding, by_erasures)]


grid = lambda one, two: lambda: np.rint(rng.standard_normal((11, N)) * np.sqrt(np.repeat([one, two], [5, 6]))[:, None]) / 1024
PLAYS = {  # the row, the active sets, and the blocks that each step adds
    "stock pieces, the active set 0, 1, 2": (lambda: Row(107500, 21750, 0.1060, 1.73, lambda: rng.integers(-4, 5, (11, N)).astype(float)),
                                             [(0, 1, 2)], [(2000,), (2000,), (4000,), (8000,)]),
    "ramp, the three turns of party 1": (lambda: Row(115000, 20250, 0.0658, 1.07, grid(198298641, 8322213), grid(224716716, 9430928), (356553 / 2**20, 133444 / 2**20)),
                                         [(0, 1, 4), (0, 1, 2), (1, 2, 3)], [(38000, 26000, 38000), (38000, 24000, 38000), (38000, 26000, 38000)]),
}


def play(job):
    global rng
    name, seed = job
    rng = np.random.default_rng([7, seed])
    make, sets, steps = PLAYS[name]
    row = make()
    turns, out = [Turn(row, A) for A in sets], []
    for step in steps:
        for t, blocks in zip(turns, step):
            t.run(blocks)
        pools = -(-max(t.count for t in turns) * 5 // 2**16)  # a turn takes one block in five, and a pool has 2^16 attempts
        out.append([sum(t.calls for t in turns), pools, *attack(row, turns, 0), *attack(row, turns, 1)])
    return dict(weights=weights(row, turns), read=np.concatenate([t.errors for t in turns]), fresh=other_contents(row, sets[0], False, attempts=15), steps=out,
                control=attack(row, turns, 2), kappa=[t.kappa() / row.shape[1, t.A][2] - 1 for t in turns], pairs=[BLOCK * t.pairs / t.count for t in turns])


rms = lambda x: np.mean(np.square(x))**0.5
with Pool(4) as pool:
    for name in PLAYS:
        runs = pool.map(play, [(name, seed) for seed in range(4)])
        part = lambda what: np.array([r[what] for r in runs], dtype=float)
        print(f"{name}: weights on the rests {np.round(runs[0]['weights'], 2)}, norm {np.linalg.norm(runs[0]['weights']):.1f}")
        read, fresh, steps, control = part("read"), part("fresh"), part("steps"), part("control")
        report("event", f"scores on 300 contents: error on kappa times the latent {100 * rms(read):.0f}% in the root mean square, {100 * read.max():.0f}% at worst", read.max() < 0.25)
        report("control", f"the same under a new mask for each content: off by {fresh.min():.0f} times its length or more", fresh.min() < 0.25)
        print("        | releases; then for each route the error on the second part, and the keys forged by rounding and by erasures")
        for n in range(steps.shape[1]):
            s = steps[:, n]
            route = lambda at: f"{rms(s[:, at]):.2f}, {s[:, at + 1].sum():.0f} and {s[:, at + 2].sum():.0f} of 4"
            text = f"{s[:, 0].mean() / 1000:.1f} thousand in {s[0, 1]:.0f} pools; by proofs {route(2)}; by other contents {route(5)}"
            if n < steps.shape[1] - 1:
                print(f"        | {text}")
        report("event", text, s[:, [4, 7]].all(), ("forged", "no forgery"))
        report("control", f"the same releases on the directions of other blocks: error {rms(control[:, 0]):.1f}", control[:, 1:].any(), ("forged", "no forgery"))
        print(f"        | by proofs, {part('pairs').mean():.1f} attempts of a block have both roundings, and kappa is off by {100 * rms(part('kappa')):.1f}% in the root mean square")
