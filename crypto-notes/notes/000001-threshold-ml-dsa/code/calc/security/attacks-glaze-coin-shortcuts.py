"""Four ways to save on Glaze's secret exponential E, and how T - 1 cheaters read the key of the honest signer in each.

Run: python3 attacks-glaze-coin-shortcuts.py   (a few minutes on four cores)
Text: proofs/short-kills.md, section 4, for the first play. Model, with its ideal parts: _glaze_alone.py. E is an exact exponential.
In each play the cheaters send true, proved scores. They only choose which passing attempts the coordinator calls, weigh each
release by the mean that their view gives the honest score, regress the second part of the response on weight times
challenge, round, solve for the first part and sign. One control has a quarter of the releases, and one runs the same choice and
the same weights on Glaze's coin.
Least: each signer draws an exponential of mean T, E is the least of them, and only the verdict opens. The cheaters know their
  total a and their least term M. A pass needs score >= level - a - M, so they call attempts with this edge in the upper tail.
Sum: each signer draws a gamma variable of shape 1/T and adds it to its score. The honest term is mostly near 0, so the
  honest score shows, and the cheaters call the passes with the largest weights.
Twice: two sets of 17 of 25 share the 16 cheaters and spend one coin. The second set opens its sum and releases nothing. The
  difference of the two honest parts is the difference of the two honest scores. This gives the rest. The forgery also takes
  share less rest, which no test hides and which shows more slowly, so the script measures this count too.
Shared end: two attempts share the bits of the chain above the fourth. If both reach them, the other opened sum shows the
  multiple of ln 2, and the honest score lies in an interval of length ln 2. The cheaters call only pairs whose honest parts both
  pass 4 ln 2 + 4B. A run on all pairs shows that both attempts have then reached the shared bits, so the play draws only such
  pairs and counts the other 255 of 256. The row is 16 of 16 with a chain of 19. variants/glaze_menu_bound.py has the chances
  for later bits at 17 signers.
"""
import numpy as np
from scipy.special import gammainc, ndtr

from _glaze_alone import *

LN2, BATCH = np.log(2), 200000
inside = lambda row, v: (row.level <= v) & (v < row.level + WINDOW)
total = lambda rng, row, n: rng.normal(-(row.T - 1) * row.B**2 / 2, row.B * (row.T - 1)**0.5, n)  # the cheaters' proved scores


def least(dropped):
    def play(world, rng, count):
        row = world.row
        def batch():
            u, score = world.signer.scores(rng, BATCH)
            a, theirs = total(rng, row, BATCH), rng.exponential(row.T / (row.T - 1), BATCH)
            coin = np.minimum(theirs, rng.exponential(row.T, BATCH)) if dropped else rng.exponential(size=BATCH)
            verdict = inside(row, score + a + coin)
            edge = row.level - a - theirs
            call = verdict & (0.5 * row.B < edge) & (edge < 3 * row.B)
            return BATCH, u[call], lean(row, cut_mean(row.B**2 * (1 / row.T - 0.5), row.B, edge[call], np.inf))
        return answers(world, rng, count, batch)
    return play


def summed(dropped):
    def play(world, rng, count):
        row = world.row
        # The mean of the score given score plus gamma term, on a grid: the term in cells of B / 20, by its exact masses.
        step = row.B / 20
        ends = np.arange(0, 12, step)
        mass, seen = np.diff(gammainc(1 / row.T, ends)), np.arange(-8 * row.B, 8, row.B / 10)
        score = seen[:, None] - np.append(0, ends[1:-1] + step / 2)
        density = mass * np.exp(-(score + row.B**2 / 2)**2 / (2 * row.B**2))
        table = (density * score).sum(1) / density.sum(1)
        def batch():
            u, score = world.signer.scores(rng, BATCH)
            a, theirs = total(rng, row, BATCH), rng.gamma((row.T - 1) / row.T, size=BATCH)
            # The honest part of the opened sum. On Glaze's coin the cheaters' own terms are masks that say nothing on E.
            part = score + (rng.gamma(1 / row.T, size=BATCH) if dropped else rng.exponential(size=BATCH))
            passed = np.flatnonzero(inside(row, part + a + theirs * dropped))
            weight = lean(row, np.interp(part[passed], seen, table))
            call = abs(weight) >= np.quantile(abs(weight), 0.85)
            return BATCH, u[passed[call]], weight[call]
        return answers(world, rng, count, batch)
    return play


def twice(dropped):
    def play(world, rng, count):
        row = world.row
        def batch():
            u, score = world.signer.scores(rng, BATCH)
            coin = rng.exponential(size=BATCH)
            first = score + coin
            second = world.signer.scores(rng, BATCH)[1] + (coin if dropped else rng.exponential(size=BATCH))
            gap = np.clip(first - second - row.B**2, -6 * row.B, 6 * row.B)
            call = inside(row, first + total(rng, row, BATCH)) & (abs(gap) > 2 * row.B)
            return 2 * BATCH, u[call], lean(row, row.B**2 / 2 + gap[call] / 2)
        return answers(world, rng, count, batch)
    return play


def shared_end(dropped, chain=19, tally=None):
    def play(world, rng, count):
        row = world.row
        rest = lambda: -np.log1p(-rng.random(BATCH) / 2)  # the remainder, an exponential within [0, ln 2)
        ones = lambda: rng.geometric(0.5, BATCH) - 1
        def batch():
            u, score = world.signer.scores(rng, BATCH)
            end = ones()
            other_end = end if dropped else ones()
            own = [np.minimum(ones(), 4) if tally else np.full(BATCH, 4) for _ in range(2)]
            coin = lambda own, end: np.where(own < 4, own, np.where(4 + end < chain, 4 + end, 1e3)) * LN2 + rest()
            first, second = score + coin(own[0], end), world.signer.scores(rng, BATCH)[1] + coin(own[1], other_end)
            passed = np.flatnonzero(inside(row, first + total(rng, row, BATCH)))
            k = np.maximum(np.floor(first[passed] / LN2)[:, None] + np.arange(-1, 2), 4)
            low = lambda part: part[passed, None] - (k + 1) * LN2
            fits = lambda part: np.maximum(ndtr((low(part) + LN2 - row.B**2 / 2) / row.B) - ndtr((low(part) - row.B**2 / 2) / row.B), 1e-300)
            chance = 2.0**k * fits(first) * fits(second) * (np.diff(k, prepend=0) > 0)
            mean = (chance * cut_mean(row.B**2 / 2, row.B, low(first), low(first) + LN2)).sum(1) / chance.sum(1)
            weight = np.clip(lean(row, mean), -4 / row.B, 4 / row.B)
            call = (abs(weight) > 1.2 / row.B) & (np.minimum(first, second)[passed] > 4 * LN2 + 4 * row.B)
            if tally:
                return np.array([len(passed), (own[1][passed] == 4).sum(), call.sum(), (own[0] + own[1] == 8)[passed[call]].sum()])
            return 512 * BATCH, u[passed[call]], weight[call]
        return sum(batch() for _ in range(count)) if tally else answers(world, rng, count, batch)
    return play


narrow = World(Row(87, 17, 1.0, (110000, 20750), 0.0619, 2.456, 2048), 1)
wide = World(Row(87, 17, 2.40, (120000, 22750), 0.0908, 3.565, 2048), 2)
stock = World(Row(65, 16, 1.0, (127500, 23250), 0.116, 4.39, 1024), 3)
for name, world, make, counts in (
        ("least, 17 of 17 on ML-DSA-87", narrow, least, (12000, 48000)),
        ("sum, 17 of 17 on ML-DSA-87", narrow, summed, (11000, 44000)),
        ("twice, 17 of 25 on ML-DSA-87, share less rest given", wide, twice, (40000, 160000)),
        ("shared end, 16 of 16 on ML-DSA-65", stock, shared_end, (60000, 240000))):
    for kind, dropped, count in (("control", True, counts[0]), ("event", True, counts[1]), ("control", False, counts[1])):
        what = ("" if kind == "event" else ", a quarter of the releases") if dropped else ", Glaze's coin"
        show(kind, name + what, world, make(dropped), count * (4 if make is summed and not dropped else 1), dropped)
rest, other, _, done = run(wide, twice(True), 40000, 7, given=False)
error = (other - wide.known[wide.row.L:]).std()
print(f"Twice, with share less rest not given, {done} releases: error {judge(wide, rest)[0]:.3f} on the rest and {error:.2f} on share less rest, where 0.125 takes 2^{np.log2(done * (error / 0.125)**2):.1f} releases")
passes, other, calls, both = shared_end(True, tally=True)(stock, np.random.default_rng(9), 400)
print(f"Shared end on all pairs: the other attempt has reached the shared bits in one pass of {passes / other:.1f}, and both have in {both} of {calls} calls")
assert both >= 0.99 * calls
