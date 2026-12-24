#!/usr/bin/env python3
"""The bound on decisional second-preimage resistance (SM-DSPR) of Appendix H.

A target is "lone" if it has no second preimage. R and W are the probabilities that the attacker
rightly and wrongly names a target as lone, and its advantage is R - W.

1-3. Checks the inequality of each step of the quantum proof, against attackers that meet it.
4.   Compares the theorem with attacks, and shows attacks that win when a hypothesis is dropped.
5.   Evaluates Kudinov's bound for SHRINCS with and without the theorem.

    python3 dspr.py    (needs numpy and scipy)
"""

from itertools import product
from math import asin, cos, exp, factorial, log2, pi, sqrt

import numpy as np
from scipy.linalg import expm
from scipy.stats import binom

rng = np.random.default_rng(1)


def lone(n, messages=None):
    """The probability that a fixed input is lone, with n outputs."""
    return (1 - 1 / n) ** ((messages or n) - 1)


def query(tables):
    """Each one-bit oracle's query, as a permutation of the basis states (point, answer bit). One more
    point, the idle one, stands for every input that does not matter."""
    padded = np.pad(tables, ((0, 0), (0, 1)))
    return (2 * np.arange(padded.shape[1])[:, None] + (padded[:, :, None] ^ np.arange(2))).reshape(len(tables), -1)


def idle(points):
    """The idle point, with the answer bit in the state that turns a query into a sign."""
    return np.r_[np.zeros(2 * points), sqrt(0.5), -sqrt(0.5)] + 0j


def aimed(points, angle, chosen=None):
    """A rotation from the idle point towards an equal superposition of the chosen points."""
    spread = np.zeros((points + 1, 2))
    spread[np.arange(points) if chosen is None else chosen] = 1, -1
    spread = spread.ravel() / np.linalg.norm(spread)
    return expm(angle * (np.outer(idle(points), spread) - np.outer(spread, idle(points))))


def drawn(points, angle):
    """A random unitary, close to the identity if the angle is small."""
    a = rng.normal(size=(2 * points + 2,) * 2) + 1j * rng.normal(size=(2 * points + 2,) * 2)
    return expm(angle * (a - a.conj().T))


def mass(state):
    return abs(state) ** 2


N = 2  # in parts 1 and 2, where two outputs let an attacker meet the hybrid bound

print("1. Step 1, over every oracle with two outputs, three seeds, one tweak and three messages")
SEEDS, MESSAGES = 3, 3
POINTS = SEEDS * MESSAGES
WORLDS = np.array(list(product(range(SEEDS), *[range(N)] * (POINTS + MESSAGES))))
SEED, H, FRESH = WORLDS[:, 0], WORLDS[:, 1:-MESSAGES], WORLDS[:, -MESSAGES:]
UNDER = SEED[:, None] * MESSAGES + np.arange(MESSAGES)  # the points under the hidden seed
COPY = H.copy()
np.put_along_axis(COPY, UNDER, FRESH, 1)
REQUESTED = np.take_along_axis(H, UNDER, 1)[:, 0]  # the hash of message 0 under the hidden seed


def first_stage(oracle, view, unitaries):
    """The final state, the queries' weight away from the idle point, their weight on the hidden seed,
    and their weight where the copy differs. The unitary before each query depends on the view."""
    state, weight = np.tile(idle(POINTS), (len(WORLDS), 1)), np.zeros(3)
    for step in unitaries:
        for seen, u in enumerate(step):
            state[view == seen] = state[view == seen] @ u
        at = mass(state[:, :-2]).reshape(-1, POINTS, 2).sum(2)
        weight += at.sum(1).mean(), np.take_along_axis(at, UNDER, 1).sum(1).mean(), (at * (H != COPY)).sum(1).mean()
        state = np.take_along_axis(state, query(oracle), 1)
    return state, weight


def step_1(view, unitaries):
    """The seed's share of the weight in the real and modified games, times the number of seeds, and
    the ratio of the squared distance to the hybrid bound."""
    (a, real), (b, modified) = (first_stage(oracle, view, unitaries) for oracle in (H, COPY))
    distance = mass(a - b).sum(1).mean()
    return SEEDS * real[1] / real[0], SEEDS * modified[1] / modified[0], distance / (4 * len(unitaries) * modified[2])


for q in (1, 2, 3):
    runs = [step_1(REQUESTED, [[aimed(POINTS, 0.01)] * N] * q)] + [
        step_1(REQUESTED, [[drawn(POINTS, a) for _ in range(N)] for _ in range(q)]) for a in np.geomspace(0.01, 1, 8)
    ]
    real, modified, ratio = np.transpose(runs)
    assert np.allclose(modified, 1) and ratio.max() <= 1 + 1e-9 and (q > 1 or ratio.max() > 0.999)
    print(
        f"   q = {q}: the hidden seed's share of the queries is even in the modified game, and up to "
        f"{real.max():.2f} times that in the real one; the hybrid bound is reached to {ratio.max():.3f}"
    )
told = [aimed(POINTS, 0.01, seed * MESSAGES + np.arange(MESSAGES)) for seed in range(SEEDS)]
print(f"   control: {step_1(SEED, [told])[1]:.2f} times an even share if the first stage knows the seed")

print("\n2. Step 2, over every oracle with two outputs, three targets and three other messages each")
TARGETS, OTHERS = 3, 3  # a target's own hash is 0
POINTS = TARGETS * OTHERS
PI = lone(N, OTHERS + 1)
r = PI / (1 - PI)
ORACLES = np.array(list(product(range(N), repeat=POINTS)))
PLACE, QUERY = N ** np.arange(POINTS)[::-1], query(ORACLES)
IS_LONE = (ORACLES.reshape(-1, TARGETS, OTHERS) != 0).all(2)


def plantings():
    """Yield (target, oracles in which it is lone, the same after planting, probability)."""
    for j in range(TARGETS):
        own = np.arange(j * OTHERS, (j + 1) * OTHERS)
        before = np.flatnonzero(IS_LONE[:, j])
        for chosen in list(product((False, True), repeat=OTHERS))[1:]:
            after, size = ORACLES[before].copy(), sum(chosen)
            after[:, own[list(chosen)]] = 0
            yield j, before, after @ PLACE, N**-size * (1 - 1 / N) ** (OTHERS - size) / (1 - PI) / len(ORACLES)


PLANTINGS = list(plantings())
planted = np.zeros(IS_LONE.shape)
for j, _, after, p in PLANTINGS:
    np.add.at(planted[:, j], after, p)
assert np.allclose(planted, r * ~IS_LONE / len(ORACLES))
print("   planting in a lone target gives exactly the distribution of a target that is not lone")


def step_2(unitaries):
    """The ratio of the squared distance to the hybrid bound, and of the largest R - W to the bound that
    follows. Both count only the weight on targets that are lone, which is at most the w_j of (2)."""
    state, weight, q = np.tile(idle(POINTS), (len(ORACLES), 1)), 0, len(unitaries)
    for u in unitaries:
        state = state @ u
        weight += (mass(state[:, :-2]).reshape(-1, TARGETS, 2 * OTHERS).sum(2) * IS_LONE).sum(1).mean()
        state = np.take_along_axis(state, QUERY, 1)
    bound = 4 * (1 + r) * q * weight / N
    distance = sum(p * mass(state[x] - state[y]).sum() for _, x, y, p in PLANTINGS)
    # The best measurement for each target. The proof does not need the claims to exclude each other.
    values = [np.linalg.eigvalsh(state.conj().T * gain @ state) for gain in np.where(IS_LONE, 1, -1).T]
    return distance / bound, np.maximum(values, 0).sum() / len(ORACLES) / (bound / (1 - r))


for q in (1, 2, 3, 4):
    # A query flips the signs under a lone target, and a rotation through twice the angle restores them.
    runs = [step_2([aimed(POINTS, a)] + [aimed(POINTS, 2 * a)] * (q - 1)) for a in np.geomspace(0.001, 1, 30)]
    runs += [step_2([drawn(POINTS, a) for _ in range(q)]) for a in np.geomspace(0.003, 1, 50)]
    ratio, advantage = np.max(runs, 0)
    assert 0.999 < ratio <= 1 + 1e-9 and advantage <= 1
    print(f"   q = {q}: the hybrid bound is reached to {ratio:.3f}, and the bound on R - W to {advantage:.2f}")

print("\n3. Step 3")
assert all(lone(2**bits) <= 3 / 8 for bits in range(5, 40)) and lone(2**4) > 3 / 8
r = 3 / 5
share, turn, w = np.meshgrid(np.linspace(0, 1, 101), np.linspace(0, pi / 2, 101), np.linspace(0, 10, 401))
hide, plant = np.sqrt(4 * share), np.sqrt(4 * (1 + r) * (1 - share))  # (1) and (2), for q1 = share * q
most = ((hide * np.cos(turn) + plant + sqrt(r) * (w + hide * np.sin(turn))) ** 2 - w**2).max()
assert 31.9 < most <= 32
print(f"   with odds 3/5, the largest R - W that (1) and (2) allow is {most:.1f} q^2/N")
alone = ((sqrt(4 * (1 + r)) + sqrt(r) * np.linspace(0, 10, 4001)) ** 2 - np.linspace(0, 10, 4001) ** 2).max()
assert 15.9 < alone <= 16
print(f"   with one stage, as in DM-DSPR, (2) alone allows {alone:.1f} q^2/N")

print("\n4. Attacks")
n = 2**20
best, steps = max(
    (
        sum(
            (1 if k == 0 else -1) * binom.pmf(k, n - 1, 1 / n) * cos(2 * t * asin(sqrt(k / (n - 1)))) ** 2
            for k in range(20)
        ),
        t,
    )
    for t in range(0, 1024, 8)
)
print(
    "   quantum: claim that the target is lone if Grover iterations leave the state unchanged\n"
    f"     advantage {best:.2f} with {2 * steps / sqrt(n):.1f} sqrt(N) queries, two per iteration; "
    f"the theorem requires {sqrt(best / 32):.2f} sqrt(N)"
)
n = 1024
value, gains = np.maximum(0, 2 * (1 - 1 / n) ** (n - 1 - np.arange(n)) - 1), []  # by the number of misses so far
stop = value.copy()
for q in range(n):
    gains.append(value[0])
    assert value[0] <= (0 if q + 1 <= 0.3 * n else (q + 1) / n)
    value = np.maximum(stop, np.r_[(1 - 1 / n) * value[1:] + value[0] / n, 1])
print(
    "   classical: search under one target's tweak, change target at a collision, claim when it pays best\n"
    f"     no advantage below {np.flatnonzero(gains)[0] / n:.3f} N queries, and {gains[-1]:.2f} at N - 1"
)
print("   with a hypothesis dropped, and no queries")
print(f"     N/2 messages, always claim: advantage {2 * lone(n, n // 2) - 1:.2f}")
print(f"     requests under the targets' tweaks, ten targets: advantage {1 - (1 - lone(n)) ** 10:.2f}")

print("\n5. Kudinov's Theorem 4.1, both modes: log2 of the queries at which its bound reaches 1")
# How often each property occurs, its price in Table 6, and its loss in Lemma 4.1. Each is given by the
# coefficients of q/2^128 (classical), and of q^2/2^128 and q/2^64 (quantum). The terms left out, which
# bounds.py includes, change no printed digit at 2^40 stateless and 2^20 stateful signatures.
TARGETS = 2**45 * 10 * 2**13  # one per few-time secret
load = 2**40 / 2**45
gamma = 2**128 * sum(exp(-load) * load**k / factorial(k) * (1 - (1 - 2**-13) ** k) ** 10 for k in range(1, 60))
TERMS = {
    "PRF": (2, (1, 0, 2), (0, 0, 0)),
    "SM-UD": (16 + 16, (1, 4, 0), (2, 0, 4)),
    "SM-TCR and S-TCR": (8 + 4, (4, 32, 4), (2, 0, 2)),
    "SM-PRE": (1 + 1, (2, 12, 0), (2, 0, 2)),
    "SM-TCR-EXCL": (1, (2, 8, 2), (2, 0, 2)),
    "message hashes": (1, (2 + gamma, 16 * gamma, 0), (0, 0, 0)),
}
rest = sum(count * np.array(price) for count, price, _ in TERMS.values())
loss = sum(count * np.array(extra) for count, _, extra in TERMS.values())
for name, (c, a, b) in (
    ("with the conjectured SM-DSPR row, as published", rest + (2, 32, 0)),
    ("with the theorem", rest + (1, 32, 0)),
    ("and with Lemma 4.1 in place of Conjecture 4.1", rest + loss + (1, 32, 0)),
):
    classical, quantum = 128 - log2(c), 64 + log2(2 / (b + sqrt(b * b + 4 * a)))
    assert "published" not in name or (0 <= classical - 121.47 < 0.01 and 0 <= quantum - 58.0 < 0.1)  # its Table 5
    print(f"   {name}: {classical:.2f} / {quantum:.2f}")
c, a, b = rest + (0, 32.0 * TARGETS, 0)
print("   with a bound for one target multiplied by the number of targets")
print(f"     quantum, from 32q^2/N: {64 + log2(2 / (b + sqrt(b * b + 4 * a))):.2f}")
low, high = 0, 128  # bisect, with the classical proof's bound at x = q/N
while high - low > 1e-6:
    x = 2 ** ((low + high) / 2 - 128)
    over = c * x + TARGETS * max(0, 2 * exp(x - 1) - 1) >= 1
    low, high = (low, (low + high) / 2) if over else ((low + high) / 2, high)
assert low > 121.47
print(f"     classical, from max(0, 2e^(q/N - 1) - 1), which is 0 below 2^{128 + log2(0.3):.2f} queries: {low:.2f}")
print(f"   SM-DSPR targets: 2^{log2(TARGETS):.1f}; other terms that allow requests:", end=" ")
print(sum(count for count, _, extra in TERMS.values() if any(extra)))
ways = np.array([1], object)
for _ in range(32):
    ways = np.convolve(ways, np.ones(16, object))
fail = 2**16 * log2(1 - ways[240] / 2**128)
print(
    f"   a counter search fails with probability 2^{fail:.0f}, and some search, over all 2^128 seeds, "
    f"2^72 positions and 2^256 digests, with at most 2^{fail + 128 + 72 + 256:.0f}"
)
