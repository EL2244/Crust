"""Numbers for proofs/atlas-estimates.md: one joint test on local pieces when under half of the signers are corrupt.

Run:  python3 joint-test-majority.py              prints the tables and checks each printed figure
      python3 joint-test-majority.py --controls   lengthens every shift by a quarter; each check must then fail

Sections 1 and 2 use the model behind Table 1 of ideas/test-hidden/glaze.md, with no centred row and with coins on Shamir shares.
A signer's padded score has deviation B, set by the variance of its rest (_rests.py), the nonce widths and the cap of the
key check. The level L keeps the clipped mass of the summed score under 0.25 nats over 2^72 attempts. Honest scores are
Gaussian, and a cheater takes the better end of the shell that the coin names (proofs/glaze.md, Lemma 3). A session
prepares 1.58 attempts for each one used, at 1.93 kB and a secret exponential on Shamir shares, and a release takes a proof
of the score and 3.7 kB. The curve of hints and the fits of the cap are those of variants/_capped_joint_glaze.py and capped_joint.py.
variants/glaze_hint_rates.py and variants/key_check_cap.py give their errors, and section 1 sets the model beside printed rows. Section 2 counts as variants/glaze_ramp_rows.py does for a ramp key: whole blocks of
the sizes of its rows, and f verifiers for each proof. It tests the count against that script's prices, whose rows the
text prints.
Section 3 drops the proofs. Three signers with one corrupt draw three pieces, each from a coin that one pair tosses ahead, so
both holders know the score. A pair tests the key piece that the third signer lacks and a third of the two pieces that all hold.
Scores are padded, and their sum opens under the secret exponential. Each signer sends two thirds of a commitment and of a masked
response. Sessions are counted as in rime/_table.py, with 0.3 kB more for the coins and tags of a session. The low end takes B
from the model of section 1, and the high end from the longest shifts of Rime at 3 of 3 (rime/constants.out).
"""
import importlib
import sys
from math import comb, exp, expm1, log, sqrt
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import gammaln, log_ndtr, ndtr, ndtri
from scipy.stats import chi

from _rests import rest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
rime_row = importlib.import_module("_table").row

CONTROLS = "--controls" in sys.argv
STRETCH = 1.25 if CONTROLS else 1.0
Q, TAU, BOUND, WINDOW = 8380417, 49, 2 ** 19 - 196, 3.5
KEY = (7.2 * 1.0033, 1.475 * 1.0033)                        # deviations of the hidden part, widened for a loss of 0.7 bit
CELL, SMOOTH, PAD = (Q / 1024) ** 2 / 12, 1200.0, 0.016     # rounding of a commitment, smoothing width, least pad
WIDTHS = np.arange(21000, 26001, 500.0)                     # nodes of the curve of hints, constants of the model
RATES = np.array([.9695, .9541, .9372, .9157, .8880, .8506, .8114, .7688, .7169, .6604, .6053])
HINTS = np.polyfit(WIDTHS, ndtri(RATES), 2)
CAP = (0.00088877, 0.0376128, 1.2740586)                    # the cap of a rest against the normal quantile, up to 0.02 low at the shapes of the rows
STOCK_CAP = (0.00116394, 0.0504631, 1.3415686)              # the same for keys of one width in both parts
PROOF = 55.5                                                # kB for the proof of a score with its leaf, as in ideas/test-hidden/glaze.md
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def near(value, printed, within=0.04):
    return abs(value / printed - 1) <= within


def level(spread, log2_attempts):
    """The least L with E(exp(x - L) - 1)+ <= 0.25 / attempts, for x normal with mean -spread^2/2 and deviation spread."""
    def clipped(top):
        k = (top - spread ** 2 / 2) / spread
        first, second = -top + log_ndtr(-k), log_ndtr(-(k + spread))
        return first + log(-expm1(second - first)) + log2_attempts * log(2) - log(0.25)
    return brentq(clipped, 2 * spread, 30 * spread)


def cheater():
    """A grid, and the logarithm of the chance that a cheater's score over B falls there: 63 shells in 257 dimensions."""
    tails = [1 - k / 32 for k in range(32)] + [(1 - k / 32) / 32 for k in range(1, 32)]
    chances = [1 / 32] * 31 + [1 / 1024] * 32
    edges = np.append(chi.isf(np.array(tails), 257), chi.isf(2.0 ** -78, 257))
    edges[0] = chi.ppf(2.0 ** -78, 257)
    grid = np.arange(-26, 26, 0.004)
    mass = np.full(grid.shape, -np.inf)
    for shell, chance in enumerate(chances):
        radius = np.where(grid > 0, edges[shell + 1], edges[shell]) * (1 + 5 / 4096)
        cosine = grid / radius
        density = gammaln(257 / 2) - gammaln(128) - log(np.pi) / 2 + 127 * np.log(np.maximum(1 - cosine ** 2, 1e-300)) - np.log(radius)
        mass = np.logaddexp(mass, np.where(np.abs(cosine) < 1, density, -np.inf) + log(chance))
    return grid, mass + log(0.004)


GRID, MASS = cheater()


def level_with_cheaters(signers, corrupt, pad):
    """As level, at 2^72 attempts, for honest scores and cheaters' scores, by a convolution tilted to the place of the clip."""
    def clipped(top):
        tilt, step, size = (top + signers * pad ** 2 / 2) / (signers * pad), 0.004, 1 << 16
        weight = MASS + tilt * GRID
        tilted = np.exp(weight - weight.max())
        norm = weight.max() + log(tilted.sum())
        tilted /= tilted.sum()
        centre = int(round(((tilted * GRID).sum() - GRID[0]) / step))
        padded = np.roll(np.concatenate([tilted, np.zeros(size - len(tilted))]), -centre)
        frequency = np.fft.rfftfreq(size, step) * 2 * np.pi
        total = np.maximum(np.fft.irfft(np.fft.rfft(padded) ** corrupt * np.exp(-(signers - corrupt) * frequency ** 2 / 2), size), 0)
        index = np.arange(size)
        place = corrupt * GRID[centre] + (signers - corrupt) * tilt + np.where(index > size // 2, index - size, index) * step
        over = pad * place - signers * pad ** 2 / 2 + 0.004 * corrupt - top
        keep = over > 0
        start = place[keep].min()
        mass = (total[keep] * np.exp(-tilt * (place[keep] - start)) * np.expm1(over[keep])).sum()
        return log(max(mass, 1e-300)) - tilt * start + corrupt * norm + (signers - corrupt) * tilt ** 2 / 2 + 72 * log(2) - log(0.25)
    return brentq(clipped, 2.4 * sqrt(signers) * pad, 30 * sqrt(signers) * pad, xtol=1e-4)


def exponential(spread, top):
    """kB for one secret exponential: a chain of fair bits long enough for small totals, seven bits of index, and MACs."""
    lack = lambda e: quad(lambda a: exp(-top - a) * ndtr(-(e - top - a + spread ** 2 / 2) / spread), 0, WINDOW)[0]
    chain = next(m for m in range(1, 99) if lack(m * log(2)) * 2.0 ** 72 <= 0.03) + 1
    return 88 * (2 * chain + 26) / 8000 + 0.01


def at_widths(signers, parties, variance, first, second, key=KEY, fit=CAP):
    """(B, chance that the format passes) at these total widths."""
    piece = second ** 2 / signers - CELL
    smooth = max(SMOOTH ** 2 / piece, 32 * 1183 ** 2 * signers / first ** 2)
    cap = np.polyval(fit, -ndtri(0.02 / (parties * comb(parties - 1, signers - 1))))
    squared = STRETCH ** 2 * TAU * variance * cap * (1280 * key[0] ** 2 * signers / first ** 2 + 1536 * key[1] ** 2 / piece)
    pad = sqrt(max(squared * 1.005 / (1 - smooth), squared + PAD ** 2))
    return pad, float(ndtr(np.polyval(HINTS, second))) * (1 - 2 * ndtr(-BOUND / first)) ** 1280


def glaze(signers, parties, corrupt, variance, verifiers=None, block=None, proof=PROOF, chosen=70.0):
    """(attempts, kB sent, kB received, chance that the format passes) at the widths of the printed rows: those that move the
    fewest bytes with a proof of chosen kB. A signer checks the proofs of all others unless a number of verifiers is given."""
    verifiers = verifiers or signers - 1
    rows = []
    for first in range(95000, 140001, 2500):
        for second in range(20000, 27001, 250):
            if second ** 2 / signers - CELL > 2 * SMOOTH ** 2:
                pad, passes = at_widths(signers, parties, variance, first, second)
                rough = exp(9.2 * pad * sqrt(signers) + signers * pad ** 2 / 2 + 0.1)
                rows.append(((rough * 8.5 + (verifiers + 1) * chosen) / passes, pad, passes))
    priced = []
    for _, pad, passes in sorted(rows)[:6]:                    # the six best by a rough count are priced in full
        top = level_with_cheaters(signers, corrupt, pad)
        number = exp(top) / -expm1(-WINDOW) / passes
        coin, prepared = exponential(pad * sqrt(signers), top), number / -expm1(-1)
        if block:
            prepared = block / (1 - (1 - 1 / (number * passes)) ** block) / passes
        priced.append((number, prepared * (1.93 + coin) + (proof + 3.7) / passes,
                       prepared * (1.92 + coin + 0.006 * signers) + verifiers * proof / passes, passes))
    return min(priced, key=lambda row: row[1] + row[2] + (verifiers + 1) * (chosen - proof) / row[3])


print("1. The model beside printed rows")
for (signers, parties, variance, first, second), printed in (((5, 7, 1.66, 115000, 20250), (0.091, 2.00, 0.98)), ((7, 10, 1.86, 120000, 21250), (0.110, 2.79, 0.95)),
                                                             ((13, 19, 2.25, 132500, 24250), (0.152, 5.15, 0.72))):
    pad, passes = at_widths(signers, parties, variance, first, second)
    found = pad, level_with_cheaters(signers, signers - 1, pad), passes
    print(f"   {signers} of {parties}: B {found[0]:.3f}, L {found[1]:.2f}, format {found[2]:.2f}")
    check(f"{signers} of {parties} returns {printed} of proofs/glaze.md, Table 3", all(near(a, b, 0.015) for a, b in zip(found, printed)))
for signers, parties, widen, printed in ((3, 5, 1, 74), (5, 9, 1, 95), (13, 25, 1.01, 1570), (9, 17, 1, 287)):
    found = glaze(signers, parties, signers - 1, widen * rest(signers, signers, parties, signers - 1, range(1, parties - signers + 1)))
    print(f"   with helpers, {signers} of {parties}: {found[0]:.3g} attempts, {found[1]:.0f} kB sent, {found[2]:.0f} received")
    check(f"with helpers, {signers} of {parties}: {printed} kB" + (", as in ideas/test-hidden/glaze.md" if parties != 17 else ""), near(found[1], printed, 0.015))

print("\n2. The joint test on a ramp key (variants/glaze_ramp_rows.out), beside local tests on it (variants/rime_wider_costs.out)")
levels = {}
for signers, parties, corrupt, block, local, printed, even in (
        (3, 5, 1, 2, (2.5, 13.2), (2.22, 66.6, 63.5, 119.8), 3), (7, 10, 3, 4, (6.3, 23.9), (3.66, 73.3, 183.9, 353.0), 7), (9, 13, 4, 4, (9.9, 35.9), (4.56, 75.4, 242.9, 468.2), 17),
        (13, 19, 6, 6, (21.7, 79.3), (6.61, 83.8, 365.7, 704.6), 51), (17, 25, 8, 9, (51.0, 179), (9.76, 96.2, 492.1, 943.6), 137)):
    sizes = [size for size in (2, 3) if size < parties - signers + 1]
    variance = 1.01 * rest(signers, signers, parties, corrupt, sizes)
    number, up, down, passes = glaze(signers, parties, corrupt, variance, corrupt, block)
    from_all = down + (signers - 1 - corrupt) * PROOF / passes
    levels[signers] = [PROOF - (sent - local[1]) * passes for sent in (up, printed[1])]   # the size of a proof at which both send the same
    print(f"   {signers} of {parties}, {corrupt} corrupt: {number:.2f} attempts, {up:.0f} kB sent, {down:.0f} received, or {from_all:.0f} with a proof from all others; "
          f"local tests {local[0]} attempts, {local[1]} kB; level at a proof of {levels[signers][0]:.1f} kB, or {levels[signers][1]:.1f} on the printed row")
    check(f"{signers} of {parties} returns {printed} within 2%, and the printed row is level at a proof of {even} kB",
          all(near(a, b, 0.02) for a, b in zip((number, up, down, from_all), printed)) and round(levels[signers][1]) == even)

# variants/vole_stores.py: a message of 5.15 kB (0.56 its verifier's own), 0.24 kB for path, roots and names at blocks of four, and the correlations
pairwise = lambda verifiers: STRETCH * verifiers * (5.15 + 0.24 + 1.47)
shared = lambda verifiers: STRETCH * (5.15 - 0.56 + 0.24 + verifiers * (0.56 + 1.66))
print(f"   a proof by vector OLE: {pairwise(4):.1f} kB for four verifiers and {pairwise(8):.1f} for eight; for a fixed set {shared(3):.1f} for three, {shared(4):.1f} and {shared(8):.1f}")
check("a proof by vector OLE sends 27 kB for four verifiers and 55 for eight, or 14 and 23 for a fixed set; only the 14 lies under the level at 9 of 13, and none at 7 of 10",
      [round(x) for x in (pairwise(4), pairwise(8), shared(4), shared(8))] == [27, 55, 14, 23] and shared(4) < min(levels[9]) and max(levels[9]) < shared(8) and shared(3) > max(levels[7]))

print("\n3. Three pieces on pair coins, with no proofs")


def session(size, accepts, combines, attempt, response, fixed):
    """(kB sent, rounds) for a signature, in sessions of this many attempts with at most four responses."""
    joint = [comb(size, j) * accepts ** j * (1 - accepts) ** (size - j) for j in range(size + 1)]
    fail = sum(x * (1 - combines) ** min(j, 4) for j, x in enumerate(joint))
    sent = fixed + attempt * size + response * sum(x * min(j, 4) for j, x in enumerate(joint))
    return sent / (1 - fail), (3 - joint[0] + fail) / (1 - fail)


def on_pair_coins(pad, combines):
    """(attempts, kB sent, rounds) in sessions of three, for three honest scores of deviation pad."""
    top = level(sqrt(3) * pad, 72)
    accepts = exp(-top) * -expm1(-WINDOW)
    return (1 / (accepts * combines), *session(3, accepts, combines, 1.92 * 2 / 3 + exponential(sqrt(3) * pad, top) + 0.012, 3.68 * 2 / 3, 0.177 + 0.3))


REST = 1 + 2 / 9
pair = rime_row("STOCK_65", 2, 5)
named = session(3, pair.M ** (-2 * STRETCH), pair.c, 1.92, 3.68, 0.177), session(3, 2.4 ** -STRETCH, 0.96, 1.92, 3.68, 0.177)
print(f"   in sessions of three: Rime on a key for 2 of 5 sends {named[0][0]:.1f} kB in {named[0][1]:.1f} rounds, and a signer with the ramp's 2.5 attempts {named[1][0]:.1f} kB")
check("Rime sends 15 kB in 5 rounds at 2 of 5, and the ramp's rate gives 13.4 kB, near its printed 13", near(named[0][0], 15.1, 0.01) and round(named[0][1]) == 5 and near(named[1][0], 13.4, 0.01))
gaussian = rime_row("MASKED_65", 2, 5)
others = [session(3, m ** (-2 * STRETCH), c, 1.92, 3.68, 0.177)[0] for m, c in ((1.768, pair.c), (gaussian.M, 0.945))]   # rime/shaped_rows.out; 0.950 in rime/_variant_rates.txt, less 0.005
print(f"   the same with shaped nonces {others[0]:.1f} kB, and on Gaussian pieces {others[1]:.1f} kB")
check("Rime at 2 of 5 sends 14.6 kB with shaped nonces and 13.6 kB on Gaussian pieces", near(others[0], 14.6, 0.004) and near(others[1], 13.6, 0.006))
for name, key, fit, longest, combines, printed in (("stock pieces, rung 2", (2.582, 2.582), STOCK_CAP, 0.0751, 0.888, (4.0, 13.7, 4.5, 14.7)),
                                                   ("Gaussian pieces, rung 3", KEY, CAP, 0.0540, 0.945, (2.8, 11.7, 3.0, 11.9))):
    low = min(on_pair_coins(*at_widths(3, 5, REST, first, second, key, fit)) for first in range(95000, 140001, 2500) for second in range(20000, 27001, 250))
    high = on_pair_coins(sqrt(STRETCH ** 2 * REST * longest ** 2 + PAD ** 2), combines)
    print(f"   {name}: {low[0]:.2f} to {high[0]:.2f} attempts, {low[1]:.1f} to {high[1]:.1f} kB, {low[2]:.1f} to {high[2]:.1f} rounds")
    check(f"{name}: {printed[0]} to {printed[2]} attempts, {printed[1]} to {printed[3]} kB", all(near(a, b, 0.02) for a, b in zip((*low[:2], *high[:2]), printed)))
spread = STRETCH * 10 * sqrt(1 + 4 / 16 + 1 / 100) * 0.0513 / sqrt(3)      # 0.0513 is the shift that Rime's constant pays for at 3 of 3
print(f"   five signers of seven, two corrupt, ten pieces on coins of triples, rung 3: {exp(level(spread, 70)):.3g} attempts before refusals")
check("ten pieces take over 20 attempts", 20 < exp(level(spread, 70)) < 25)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
