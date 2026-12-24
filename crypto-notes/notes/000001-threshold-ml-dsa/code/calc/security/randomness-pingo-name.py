"""Pingo, plain form: repeats of the bytes of Name give the key by least squares on releases.

Run: python3 randomness-pingo-name.py   (about five minutes)
Models: specs/pingo.md at 5 of 5 with three active signers, a ramp key and blocks of one attempt. Pieces, noises, rests,
latents, nonces, scores, the coin and the window have their true sizes, in floating point at the roots of X^256 + 1.
Rotations are uniform, challenges come from a stock that passes the test of Steer, and the rounding of cells is a normal.
A release shows the challenge and, from the opened cells and the public t, the second part of the summed response. The
adversary takes out what corrupt signers added.
The move: a signer whose bytes of Name repeat runs an old pool seven more times, on new bytes from Roots on, and approves
each block again. As a keeper it passes test (C7) of Score only if each idle signer is corrupt, or repeats in the same run
and approves too. There the masks of its leaf and of its score return. The script does not play these steps. It hands the
adversary what they show: the eight directions less their mean under their public rotations, the challenges, and seven
scores under one mask. Scores give kappa, directions and old releases give the rest, and releases give the estimated parts
of the shares. One release in 16 is replayed, which is more than the least count needs.
The counts for the key are near 2^28 and 2^29 releases, too many to run. The script measures the error at 2^16 and 2^18
beside the rule 1/sqrt(n). It also measures the two leans that no count would remove: the slope of each read rest, and the
part of the rests that stays in the read parts, the latter on releases with no n0 and no cells. It keeps both leans as
measured, shrinks what is left of the error by the rule to the count that it names, rounds, solves for s1 and signs.
Controls: the same on a quarter of the count, and on directions of other blocks; new bytes at Name, with all estimates
handed out exactly.
"""
from itertools import combinations

import numpy as np
from scipy.optimize import linprog

from _mldsa65 import *

STEP, CELL, B, RUNS, GOAL, SHARE = np.log(2) / 256, 5592406, 0.0658, 7, 0.12, 16
LOW, HIGH = 396, 2612
V1, V2 = 115000**2 // 3, 20250**2 // 3 - CELL
BETAS = (356553 / 2**20, 133444 / 2**20)
PAIRS, TURNS = list(combinations(range(5), 2)), [tuple((j + k) % 5 for k in range(3)) for j in range(5)]
RADIUS = 16.0156  # the mean of chi with 257 degrees of freedom

rng = np.random.default_rng(11)
TWIST = np.exp(-1j * np.pi * np.arange(N) / N)
roots = lambda a: np.fft.fft(a * TWIST)[..., :128]  # one root of each conjugate pair
back = lambda v: (np.fft.ifft(np.concatenate([v, v[..., ::-1].conj()], -1)) / TWIST).real
normal = lambda *s: rng.standard_normal(s, dtype=np.float32)
unit = lambda v: v / np.linalg.norm(v, axis=-1, keepdims=True)
spread = lambda v: (v[..., :128] + 1j * v[..., 128:256]) * np.float32(128**0.5)  # 256 orthonormal coordinates, at the roots
white = lambda *s: spread(normal(*s, 256))

STOCK = []
while len(STOCK) < 20000:
    c = np.zeros(N)
    c[rng.choice(N, TAU, replace=False)] = rng.choice([-1, 1], TAU)
    if (np.rint(back(abs(roots(c))**2))[1:128]**2).sum() <= 1001:
        STOCK.append(roots(c))
STOCK, MONOMIAL = np.array(STOCK), roots(np.eye(N))
challenges = lambda *s: STOCK[rng.integers(len(STOCK), size=s)] * MONOMIAL[rng.integers(N, size=s)]


# The key. A piece is named by the two parties that lack it, and a noise by its group.
def share(i, A, piece):
    return sum(s / len(set(A) - set(V)) for V, s in piece.items() if i not in V)


def part(i, A, piece, noise):
    estimate = lambda G: noise[G] + sum(s for V, s in piece.items() if not set(V) & set(G))
    return sum(BETAS[len(set(G) & set(A)) - 1] * estimate(G) for G in PAIRS if i in G)


class Group:
    def __init__(self):
        grid = lambda one, two: np.rint(rng.standard_normal((11, N)) * np.sqrt(np.repeat([one, two], [5, 6]))[:, None]) / 1024
        V, reserve = np.repeat([V1, V2], [5, 6])[:, None], max(32 * 1183**2 / V1, 1200**2 / V2)
        while True:
            self.piece, self.noise = {U: grid(198298641, 8322213) for U in PAIRS}, {G: grid(224716716, 9430928) for G in PAIRS}
            self.shape = {}
            for A in combinations(range(5), 3):
                for i in A:
                    x = roots(share(i, A, self.piece) - part(i, A, self.piece, self.noise))
                    gamma = abs(x)**2 / V
                    self.shape[i, A] = x[L:], gamma[:L].sum(0), gamma.sum(0), np.sqrt(gamma.sum(0) / (1 - reserve)) * 1.001
            if all(49 * (k**2).mean() + 44.76 * (k**2).std() <= B * B for *_, k in self.shape.values()):
                break
        whole, rho = sum(self.piece.values()), rng.bytes(32)
        self.key = np.floor(whole).astype(np.int64)
        self.fraction, self.A = whole - self.key, expand_a(rho)
        self.t = (apply(self.A, self.key[:L]) + self.key[L:]) % Q
        self.pk = rho + pack(power2round(self.t)[0], 10)


def rounded(theta):
    y = theta / STEP
    low = np.floor(y)
    return low + (rng.random(y.shape) < np.expm1(STEP * (y - low)) / np.expm1(STEP))


def score(kappa, c, g):
    """Score of section 7 on the latent g, in units of STEP."""
    kc = kappa * c
    return rounded(-(kc * spread(g).conj()).real.sum(-1) / 128 - np.sqrt(B * B - (abs(kc)**2).sum(-1) / 128) * g[..., 256] - B * B / 2)


def turned(image, d, a):
    """O d for a uniform rotation O with O a = image, for unit vectors a and image."""
    along = (d * a).sum(-1, keepdims=True)
    w = normal(*image.shape)
    return along * image + np.sqrt((d * d).sum(-1, keepdims=True) - along**2) * unit(w - (w * image).sum(-1, keepdims=True) * image)


def scores_again(i, A, corrupt, hit):
    """All three active signers are keepers, so sd opens only under a gate of each idle signer on the new content."""
    return i in hit and i in A and set(range(5)) - set(A) <= set(corrupt) | set(hit)


class Turn:
    """Releases in one turn, and the sums that the adversary keeps."""

    def __init__(self, group, A, corrupt, hit, quiet=False):
        self.group, self.A, self.honest = group, tuple(sorted(A)), [j for j in A if j not in corrupt]
        self.open, self.quiet = [i for i in A if scores_again(i, A, corrupt, hit)], quiet
        self.shares = roots(sum(share(j, A, group.piece) for j in self.honest)[L:])
        self.top, self.bottom, self.count, self.replayed = np.zeros((K, 128), complex), np.zeros(128), 0, 0
        self.sums = {i: [np.zeros((129, 129)), np.zeros(129), np.zeros((2, K, 128), complex), np.zeros(128)] for i in self.open}

    def run(self, count, replayed=0, size=3000):
        while self.count < count:
            c, g, z = self.releases(size)
            self.top += np.einsum("bjr,br->jr", z, c.conj())
            self.bottom += (abs(c)**2).sum(0)
            self.count += len(c)
            m = min(len(c), replayed - self.replayed)
            if m > 0:
                self.replayed += m
                for i in self.open:
                    self.replay(i, g[i][:m], z[:m])

    def releases(self, m):
        c, g = challenges(m), {j: normal(m, 257) for j in self.honest}
        total = sum(score(self.group.shape[j, self.A][3], c, g[j]) for j in self.honest) + np.floor(rng.exponential(size=m) / STEP)
        total += rounded(B * rng.standard_normal((3 - len(self.honest), m)) - B * B / 2).sum(0)  # corrupt signers score truly
        called = (LOW <= total) & (total < HIGH)
        c, g = c[called].astype(np.complex64), {j: v[called] for j, v in g.items()}
        z = c[:, None] * self.shares.astype(np.complex64)
        if not self.quiet:
            z += white(len(c), K) * np.float32((CELL * len(self.honest))**0.5)
        for j in self.honest:  # Nonce of section 7; the first part of n0 enters through its one sum
            x, first, gamma, kappa = (v.astype(np.complex64 if np.iscomplexobj(v) else np.float32) for v in self.group.shape[j, self.A])
            z += x * (spread(g[j]) / kappa)[:, None]
            if not self.quiet:
                n0 = white(len(c), K) * np.float32(V2**0.5)
                w = white(len(c)) * np.sqrt(first) + (x.conj() * n0).sum(1) / np.float32(V2)
                z += n0 - x * ((1 - np.sqrt(1 - gamma / kappa**2)) / gamma * w)[:, None]
        return c, g, z

    def replay(self, i, g, z):
        m, (gram, right, top, bottom) = len(g), self.sums[i]
        a = unit(normal(m, RUNS + 1, 257))  # the old direction, then the new ones
        d = a - a.mean(1, keepdims=True)
        fresh, c, mask = normal(m, RUNS, 257), challenges(m, RUNS), rng.integers(0, 2**13, (m, 1))
        sent = (score(self.group.shape[i, self.A][3], c, fresh).astype(np.int64) - mask) % 2**13
        old, new = RADIUS * turned(unit(g), d[:, 0], a[:, 0]), RADIUS * turned(unit(fresh), d[:, 1:], a[:, 1:])
        # from here on the adversary's side: z, c, sent, old and new
        y = STEP * centre(sent - sent[:, :1], 2**13)
        F = -np.concatenate([(c * spread(new).conj()).real / 128, new[..., 256:]], -1)
        F, y = (F - F.mean(1, keepdims=True)).reshape(-1, 129), (y - y.mean(1, keepdims=True)).ravel()
        gram += F.T @ F
        right += F.T @ y
        for n, v in enumerate((spread(old), np.roll(spread(old), 1, 0))):
            top[n] += np.einsum("bjr,br->jr", z, v.conj())
        bottom += (abs(spread(old))**2).sum(0)

    def parts(self):
        return back(self.top / self.bottom)

    def rest(self, i, n=0):
        gram, right, top, bottom = self.sums[i]
        return back(np.linalg.solve(gram, right)[:128] * top[n] / bottom)


def signs(group, s2):
    """Rounds, solves five of the six rows of t - s2 = A s1, and signs a new message."""
    right = ntt((group.t - np.rint(s2).astype(np.int64)) % Q)
    for out in range(K):
        rows = [r for r in range(K) if r != out]
        s1 = centre(intt(np.array([solve(group.A[rows][:, :, p], right[rows, p])[0] for p in range(N)]).T))
        if abs(s1).max() < 1000:
            return forges(group.pk, s1, rng)
    return False


def play(name, group, corrupt, hit):
    pieces, noises = [V for V in PAIRS if set(corrupt) <= set(V)], [G for G in PAIRS if not set(corrupt) & set(G)]
    units = [({U: float(U == V) for U in PAIRS}, dict.fromkeys(PAIRS, 0.0)) for V in pieces]
    units += [(dict.fromkeys(PAIRS, 0.0), {H: float(H == G) for H in PAIRS}) for G in noises]
    known = {V: s * (V not in pieces) for V, s in group.piece.items()}, {G: s * (G not in noises) for G, s in group.noise.items()}
    turns = [Turn(group, A, corrupt, hit) for A in TURNS]
    forms = [(t, None) for t in turns] + [(t, i) for t in turns for i in t.open]
    value = lambda t, i, p, n: sum(part(j, t.A, p, n) for j in t.honest) if i is None else share(i, t.A, p) - part(i, t.A, p, n)
    kappa = (256 * 1.5015 * (5 * 7.2**2 / V1 + 6 * 1.475**2 / V2) / (1 - 1200**2 / V2))**0.5
    cost = np.array([20250 * (len(t.honest) / 3)**0.5 * (1 / 7 if i is None else kappa / (256 * RUNS / (RUNS + 1))**0.5) for t, i in forms])
    M, goal = np.array([[value(t, i, *u) for t, i in forms] for u in units]), np.repeat([1.0, 0.0], [len(pieces), len(noises)])
    lp = linprog(np.tile(cost, 2), A_eq=np.hstack([M, -M]), b_eq=goal)
    w = lp.x[:len(forms)] - lp.x[len(forms):]
    used = [n for n in range(len(forms)) if abs(w[n]) > 1e-9]
    quota = {t: sum(abs(w[n]) * cost[n] for n in used if forms[n][0] is t) / lp.fun for t in turns}
    opened = {forms[n][0] for n in used if forms[n][1] is not None}
    print(f"{name}: weights " + ", ".join(f"{w[n]:.2f} on the {'parts' if forms[n][1] is None else 'rest of ' + str(forms[n][1])} in {forms[n][0].A}" for n in used))
    truth, hidden = group.key[L:], sum(group.piece[V] for V in pieces)[L:]

    true = lambda t, i: value(t, i, group.piece, group.noise)[L:]
    read = lambda t, i, shuffled=0: t.parts() if i is None else t.rest(i, shuffled)
    guess = lambda values: sum(w[n] * (values[n] - value(*forms[n], *known)[L:]) for n in used) + (sum(known[0].values()) - group.fraction)[L:]
    fit = lambda error, on: (error * on).sum() / (on**2).sum()

    for n in (2**16, 2**18):
        for t in turns:
            replayed = n // (SHARE * len(opened)) if t in opened else 0
            t.run(max(n * quota[t], replayed), replayed)
        count = sum(t.count for t in turns)
        rule = sum((w[k] * cost[k])**2 / (forms[k][0].count if forms[k][1] is None else forms[k][0].replayed) for k in used)**0.5
        error = guess({k: read(*forms[k]) for k in used}) - truth
        print(f"        | {count} releases: error {error.std():.2f}, by the rule {rule:.2f}; slope on the hidden sum {1 + fit(error, hidden):.2f}", flush=True)
        assert abs(error.std() / rule - 1) < 0.08 and abs(fit(error, hidden)) < 3.5 * rule / hidden.std() / 1536**0.5
    stays = {}
    for k in used:
        t, i = forms[k]
        if i is None:
            quiet, rests = Turn(group, t.A, corrupt, hit, True), sum(true(t, j) for j in t.honest)
            quiet.run(2**21 // len(t.honest), size=12000)
            stays[k] = fit(quiet.parts() - true(t, None), rests) * rests
            print(f"        | the parts in {t.A}, on {quiet.count} releases with no n0 and no cells: lean on the rests {abs(fit(stays[k], rests)):.2f}", flush=True)
        else:
            off = (np.linalg.solve(*t.sums[i][:2])[:128] / group.shape[i, t.A][3] - 1).std()
            print(f"        | the rest of {i} in {t.A}: error {(t.rest(i) - true(t, i)).std():.2f} on a deviation of {true(t, i).std():.2f}, slope {fit(t.rest(i), true(t, i)):.3f}; kappa within {100 * off:.1f}%")

    def scaled(need, shuffled=0):
        values = {}
        for k in used:
            x, got = true(*forms[k]), read(*forms[k], shuffled)
            lean = stays[k] if k in stays else fit(got - x, x) * x
            values[k] = x + lean + (got - x - (0 if k in stays else lean)) * (count / need)**0.5
        return guess(values)

    need, words = count * (rule / GOAL)**2, ("forged", "no forgery")
    for kind, text, s2 in (("event", f"scaled to 2^{np.log2(need):.1f} releases", scaled(need)), ("control", "a quarter of this count", scaled(need / 4)),
                           ("control", "the whole count, on directions of other blocks", scaled(need, 1))):
        report(kind, f"{text}, error {(s2 - truth).std():.2f}", signs(group, s2), words)
    bare = np.array([[float(not set(V) & set(G)) for V in pieces] + [float(G == H) for H in noises] for G in noises])
    prior = np.repeat([8322213 / 2**20, 9430928 / 2**20], [len(pieces), len(noises)])
    draws = np.array([group.piece[V][L:] for V in pieces] + [group.noise[G][L:] for G in noises])
    best = (goal * prior) @ bare.T @ np.linalg.inv(bare * prior @ bare.T)
    mean = np.tensordot(best @ bare, draws, 1) + (sum(known[0].values()) - group.fraction)[L:]
    report("control", f"new bytes at Name, all estimates exact, error {(mean - truth).std():.2f}", signs(group, mean), words)


group = Group()
for corrupt, hit in (((0, 2), 1), ((0, 1), 2), ((0, 1), 3)):
    print(f"parties {corrupt} corrupt, {hit} repeats: turns in which it scores again {[A for A in TURNS if scores_again(hit, A, corrupt, [hit])]}")
play("parties 0 and 1 corrupt, 2 repeats", group, (0, 1), [2])
play("nobody corrupt, all repeat", group, (), range(5))
