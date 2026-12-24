"""Two ways to save on the proofs or the level of Glaze, and what T - 1 cheaters read of the honest signer's key in each.

Run: python3 attacks-glaze-proof-shortcuts.py   (a few minutes on four cores)
Text: proofs/short-kills.md, section 5, for the first play. Model, with its ideal parts: _glaze_alone.py, at 17 of 17 on ML-DSA-87's
narrow key. E is an exact exponential that nobody knows. The cheaters regress the second part of the released responses on a
polynomial that they form from their view, round, solve for the first part and sign.
Now and then: the honest signer asks for the proofs of a call with chance one half. The cheaters see score + E before they send
  their scores. They wait until it is under its quantile at 1/W, and send a total that puts the sum into the window. If proofs
  are asked for, they stay silent, and silence is not counted as a catch. (If it is, a rate of one half leaves one release in the
  mean before the first catch.) An unchecked lie releases a response whose score has the ideal distribution cut at
  score + E. Controls: too few releases; each call is proved, so the cheaters send true scores and call the lowest passes.
Caps: scores are proved, signer j's rule refuses if the total of the others passes a cap, and the level falls to the cap plus the
  tail of one score. The script takes 8B, two deviations of this total, and 9B. One joint
  verdict opens. The rules of the cheaters put an edge on the honest score at 8B - a + their least score, where a is their total.
  They call passes whose edge is under B / 2. Control: Glaze's level and no caps, with the same choice and weights.
"""
import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr

from _glaze_alone import *

BATCH = 200000
row = Row(87, 17, 1.0, (110000, 20750), 0.0619, 2.456, 2048)
world, T, B = World(row, 1), row.T, row.B
inside = lambda v, level=row.level: (level <= v) & (v < level + WINDOW)


# Now and then.
def under(v):
    """The logarithm of the chance that score + E is under v."""
    a, b = log_ndtr((v + B * B / 2) / B), -v + log_ndtr((v - B * B / 2) / B)
    return a + np.log1p(-np.exp(b - a))


quantile = lambda wait: brentq(lambda v: under(v) + np.log(float(wait)), -14 * B, 3)


def covert_batch(world, rng, wait, rate):
    u, score = world.signer.scores(rng, BATCH)
    part = score + rng.exponential(size=BATCH)
    true = rng.normal(-(T - 1) * B * B / 2, B * (T - 1)**0.5, BATCH)
    call = np.flatnonzero(part < quantile(wait))
    claimed = row.level + WINDOW / 2 - part[call]
    asked = rng.random(len(call)) < rate
    answered = inside(part[call] + claimed) & (~asked | (claimed == true[call]))
    return u[call[answered]], part[call[answered]], len(call)


def covert(wait, rate):
    def play(world, rng, count):
        def batch():
            u, part, _ = covert_batch(world, rng, wait, rate)
            return BATCH, u, lean(row, cut_mean(B * B / 2, B, -np.inf, part))
        return answers(world, rng, count, batch)
    return play


def lowest(world, rng, count):
    def batch():
        u, score = world.signer.scores(rng, BATCH)
        part = score + rng.exponential(size=BATCH)
        passed = np.flatnonzero(inside(part + rng.normal(-(T - 1) * B * B / 2, B * (T - 1)**0.5, BATCH)))
        call = passed[part[passed] < np.quantile(part[passed], 0.01)]
        return BATCH, u[call], np.ones(len(call))
    return answers(world, rng, count, batch)


def untested(world, rng, count):
    return answers(world, rng, count, lambda: (BATCH, world.signer.scores(rng, BATCH)[0], np.ones(BATCH)))


signer, c = world.signer, world.public.pool
shift = np.sqrt((abs(signer.x)**2 / row.V).sum(0) @ (abs(c)**2).mean(0) / 128)
print(f"The shift c x has {shift:.4f} deviations, and B = {B}.")
_, (_, share, within) = show("measure", "no test at all", world, untested, 24000, True)
print(f"  with no test a response holds {share:.2f} +- {within:.2f} of the shift")
for wait, count, kind in ((2**6, 6000, "measure"), (2**10, 6000, "control"), (2**10, 24000, "event"), (2**14, 2000, "measure")):
    _, (_, share, within) = show(kind, f"now and then, half of the calls proved, wait {wait}", world, covert(wait, 0.5), count, True)
    print(f"  a response holds {share:.1f} +- {within:.1f} times the shift, which is {share * shift:.2f} deviations")
rng = np.random.default_rng(3)
for rate in (0.5, 1.0):
    runs = [covert_batch(world, rng, 2**10, rate) for _ in range(100)]
    print(f"  proofs asked at rate {rate}: {sum(r[2] for r in runs)} lies, {sum(len(r[0]) for r in runs)} answered, and silence after the others, since the ideal proof refuses each lie")
show("control", "each call proved, true scores, the lowest hundredth of the passes called", world, lowest, 24000, False)
print("At the quantile v of a wait: the lean over the shift, in deviations, and the factor 1 / Phi((v - B^2/2) / B) over the ideal distribution of the score")
for wait in (60, 2**10, 2**20, 2**64):
    v = quantile(wait)
    ratio = (v - B * B / 2) / B
    times = np.exp(-ratio * ratio / 2 - log_ndtr(ratio)) / (2 * np.pi)**0.5 / B
    print(f"  wait 2^{np.log2(float(wait)):.1f}: {times:.1f} times the shift, {times * shift:.2f} deviations, factor 2^{-log_ndtr(ratio) / np.log(2):.2f}")
for wait in (60, 2**10):
    ideal = rng.normal(B * B / 2, B, 4000000)
    seen = (-B * rng.standard_normal(4000000) - B * B / 2 + rng.exponential(size=4000000) < quantile(wait)).mean()
    print(f"  drawn, wait {wait}: score + E is under v once in {1 / seen:.0f}, and an ideal score once in 2^{-np.log2((ideal < quantile(wait)).mean()):.2f}")


# Caps.
def caps(dropped, choose=True):
    def play(world, rng, count):
        def batch():
            u, score = world.signer.scores(rng, BATCH)
            theirs = rng.normal(-B * B / 2, B, (BATCH, T - 1))
            a, coin = theirs.sum(1), rng.exponential(size=BATCH)
            if dropped:
                verdict = inside(score + a + coin, 17 * B) & (a <= 8 * B) & (score + a - theirs.min(1) <= 8 * B)
            else:
                verdict = inside(score + a + coin)
            edge = 8 * B - a + theirs.min(1)
            call = verdict & (-2 * B < edge) & (edge < B / 2) if choose else verdict
            return BATCH, u[call], lean(row, cut_mean(B * B / 2, B, -np.inf, np.minimum(edge[call], 9 * B)))
        return answers(world, rng, count, batch)
    return play


show("control", "caps, a quarter of the releases", world, caps(True), 30000, True)
show("event", "caps", world, caps(True), 120000, True)
show("control", "no caps, Glaze's level", world, caps(False), 120000, False)
show("measure", "caps, each pass called as in honest play", world, caps(True, False), 30000, True)
print(f"  e^(17 B) is {np.exp(17 * B):.1f} at this B, and {np.exp(17 * 17**0.5 * 0.02028):.1f} at B = 0.02028 sqrt(17), the reference widths of proofs/lower-bounds/reject-checked.md")
