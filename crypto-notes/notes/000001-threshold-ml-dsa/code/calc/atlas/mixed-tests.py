"""Numbers for proofs/atlas-estimates.md: signers test their own pieces of z, and the low bits of w are tested in secret.

Run:  python3 mixed-tests.py              prints the tables and checks each printed figure
      python3 mixed-tests.py --controls   leaves w open, so that each test also hides c s2, halves the price of a rounding and
                                          changes one input of each figure taken from other notes; each check must then fail

Model. T signers draw Gaussian pieces of the nonce, of total deviation sigma on 1,280 coefficients. Each tests its response
against its rest of s1, whose variance is m times that of the hidden part (_rests.py). The commitment w is rounded in secret,
and s2 lies in shares modulo q, so it enters the secret test alone. The deviations (rho2, rho1) of s2 and of the hidden part
of s1 lie on the broken line of hard pairs of proofs/lower-bounds/reject-gauss.md. An attempt passes three filters.
 1. Local tests. The shift is nu = 7 sqrt(1280 m T) rho1 / sigma deviations of a piece, and a signer passes exp(-k nu - nu^2/2).
    The slope k is that of the plain cut at an error of 2^-64 (reject-gauss.py, "limit"), or that of a matched table beside
    nine or thirteen honest signers: the tables of variants/local_cores_tables.py, moved to the shift by the fit of local_cores_costs.py.
 2. The low bits. Each of 1,536 coefficients passes 1 - (b + step) / gamma2, for a margin b on c s2 and the step of the rounding.
 3. The verifier's bound on z.
The lower count takes b as the least margin that moves 2^-64 of a pass in the mean over keys, scaled by rho2. It serves a
secret test that also refuses a shift across the cut. The high count takes the standard's b = 196 and lengthens the shift by
1.235, the factor at which the cut gives Rime's printed M at 3 of 3.
Bytes: each attempt takes one rounding and the 768 bytes of w1. An attempt that passes the local tests takes a secret test,
priced at 40/62 of a rounding (ten binary places at four bits, beside the 62 bits of ideas/test-opened/nunatak.md), and one that passes
both opens z. Among three parties on pair seeds a signer sends two thirds of w1 and of the response. The prices and steps of
a rounding are those of _roundings.py. Where helpers lead, a helper sends its part of roundings, secret tests, cores, kept tags
and batches and opens nothing, and each total is that of the busier role. Tags, checks and MACs are left out, so these figures err low.
The window count (parts 6 and 7) prices the window form. The low part opens, and s2 is uniform on [-eta, eta] with the full
margin 49 eta. Shifts are 1.3 times longer, which returns the M of Rime's key check and cost (mixed-keys.py), and 7 of 10 takes its own
factor. Matched tables take the room and the filter of local_cores_tables.py and narrow_joined_keys.py. Each signer keeps a
reserve of deviation 6,692 on z and adds noise of deviation 1,673 to w, which costs hints. The low part opens in two stages,
1.6 kB after the local tests and 3.5 kB on a pass. Tags, proofs and links are those of proofs/nunatak-wider.md in batches of
32, and among three parties those that mixed-three.py counts. The engines for all but one corrupt hold theirs in their prices.
Part 8 reuses the dear part of a rounding. A core is the leaders' sum, with no maker's term. An attempt opens w less the core
to 10 to 13 bits, whose errors cost hints, adds this public number with one AND for each place but the first, adds f + 1
dithers of four bits by full adders, and opens w1. A core is spent when its attempt passes the local tests, block by block.
Extracted cores take the matrices of helped Gyre on binary adders, whose dealers enter 26 bits. With all but one corrupt, a
count of products on the tree of adders gives the share of a rounding that an attempt on a core takes.
"""
import importlib
import re
import sys
from functools import lru_cache
from math import comb, erfc, exp, factorial, log, log2, log10, pi, sqrt
from pathlib import Path

from _rests import rest
from _roundings import ENGINES, PRICE, ands, kilobytes, maker_saves

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
rime_row = importlib.import_module("_table").row              # Rime's rows and its count of bytes (code/calc/rime/bytes.py)
shortest = importlib.import_module("_sharing").best           # the shortest linear sharing (code/calc/rime/shares.py)
sys.path.append(str(Path(__file__).resolve().parents[1] / "variants"))
RAMP = importlib.import_module("_ramp_rows")                  # Rime on a ramp (code/calc/variants/rime_wider_costs.out)

CONTROLS = "--controls" in sys.argv
FIRST, SECOND, TAU, GAMMA2, BOUND, ERROR = 1280, 1536, 49, 261888, 2 ** 19 - 196, 2.0 ** -64
HARD = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]     # (rho2, rho1)
STOCK, SLACK, REFERENCE = sqrt(20 / 3), 1.235, 124000
stored = lambda name, pattern: [float(x) for x in re.search(pattern, (Path(__file__).resolve().parents[1] / name).read_text()).groups()]
TABLES = {9: stored("variants/local_cores_tables.out", r"cores, ramp, 9 to 17 honest: ([.\d]+), [.\d]+, ([.\d]+)"),       # honest signers: B and slope
          13: stored("variants/local_cores_tables.out", r"cores, 25 sign, 13 to 25 honest: ([.\d]+), [.\d]+, ([.\d]+)")}
ROOM = {9: sqrt(stored("variants/narrow_joined_keys.out", r"test of a rest leaves ([.\d]+) times")[0]),                      # the longest shift over the mean
        13: sqrt(stored("variants/local_cores_tables.out", r"the table leaves ([.\d]+) times")[0])}
matched_slope = lambda honest, shift: TABLES[honest][1] + 0.22 * log2(shift / TABLES[honest][0])
TEST_SHARE, HIGH_BITS, RESPONSE = 40 / 62, 0.768, 3.2
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def near(value, printed, within=0.06):
    return abs(value - printed) <= within * printed


def tail(x):
    return erfc(x / sqrt(2)) / 2


@lru_cache(None)
def cut_slope(shift):
    """The cut-off, in deviations, at which the plain cut errs by 2^-64 in squared Hellinger distance."""
    low, high = 4.0, 10.0
    for _ in range(50):
        k = (low + high) / 2
        error = tail(k) - 2 * exp(shift * k / 2 + shift ** 2 / 8) * tail(k + shift / 2) + exp(shift * k + shift ** 2 / 2) * tail(k + shift)
        low, high = (k, high) if error > ERROR else (low, k)
    return high


def hard_first(second):
    """rho1 on the broken line at rho2, straight in logarithms."""
    for (a, b), (c, d) in zip(HARD, HARD[1:]):
        if second <= c:
            return b * (second / a) ** (log(d / b) / log(c / a))


def least_margin(error=ERROR):
    """The least b at which a shift c s2 beyond b, for s2 uniform on [-4, 4], moves 2^-64 of the mass of a pass or less."""
    mass_of = {0: 1.0}
    for _ in range(TAU):
        step = {}
        for total, chance in mass_of.items():
            for value in range(-4, 5):
                step[total + value] = step.get(total + value, 0) + chance / 9
        mass_of = step
    excess = lambda b: SECOND * sum(chance * (abs(total) - b) for total, chance in mass_of.items() if abs(total) > b) / (2 * (GAMMA2 - b))
    return next(b for b in range(100, 197) if excess(b) <= error)


MARGIN = least_margin()


def filters(signers, variance, second, first, width, high=False, matched=False):
    """The pass chance of the local tests, the margin on c s2, and the pass chance of the bound on z."""
    squared = FIRST * first ** 2 / width ** 2 + (SECOND * second ** 2 / 24500 ** 2 if CONTROLS else 0)
    shift = sqrt(TAU * variance * signers * squared) * (SLACK if high else 1)
    slope = matched_slope(matched, shift) if matched else cut_slope(shift)
    margin = (196 if high else MARGIN) * second / STOCK
    return exp(-signers * (slope * shift + shift ** 2 / 2)), margin, (1 - 2 * tail(BOUND / width)) ** FIRST


def best(signers, variance, engine, matched=False, free=True, share=TEST_SHARE, high=False, scale=1.0):
    """The width, the places of the adder and, if the key is free, the hard pair that send least: (kB, attempts, rounding, rho2, width)."""
    pairs = [(x / 20, hard_first(x / 20)) for x in range(30, 161, 2)] if free else [(STOCK, STOCK)]
    part, less = 2 / 3 if engine == "three parties" else 1, maker_saves(engine)
    rows = []
    for second, first in pairs:
        for width in range(110000, 156000, 2000):
            local, margin, verifier = filters(signers, variance, second, first, width, high, matched)
            for rounding, step in ENGINES[engine]:
                low = (1 - (margin + step) / GAMMA2) ** SECOND
                number = 1 / (local * low * verifier)
                own = scale * (rounding - (less or 0))
                each = own + part * HIGH_BITS + local * (share * own + low * part * RESPONSE)
                each = each if less is None else max(each, scale * rounding * (1 + local * share))
                rows.append((number * each, number, rounding, second, width))
    return min(rows)


print("1. The filters")
margin = least_margin(2.0 ** -40) if CONTROLS else MARGIN
low_pass, high_pass = (1 - margin / GAMMA2) ** SECOND, (1 - 196 / GAMMA2) ** SECOND
print(f"   least margin on c s2 {margin}; with no step the low bits pass {low_pass:.3f} there and {high_pass:.3f} at 196")
rime = exp(cut_slope(0.0565 * SLACK) * 0.0565 * SLACK + (0.0565 * SLACK) ** 2 / 2)      # reject.out: hidden shift 0.0565, M = 1.746
print(f"   the cut at 1.235 times Rime's shift at 3 of 3 gives M = {rime:.3f}")
check("the low bits pass 0.43 at a margin of 143 and 0.32 at 196, and the slack returns Rime's M within 1%",
      margin == 143 and near(low_pass, 0.43, 0.01) and near(high_pass, 0.317, 0.01) and near(rime, 1.746, 0.01))

print("\n2. Rests, in units of the hidden variance")
RESTS = {"three signers on pair seeds, key for 2 of 5": 1 + 2 / 9,      # a pair tests the piece that the third lacks, and a third of two more
         "3 of 5, even split": rest(3, 3, 5, 2), "all five sign, a whole piece each": 1.0, "7 of 10, even split": rest(7, 7, 10, 6),
         "17 of 25 on a ramp, 8 corrupt": rest(17, 17, 25, 8, (2, 3)), "13 of 25, groups": rest(13, 13, 25, 12, range(1, 13)),
         "all 25 sign, 12 corrupt": rest(25, 25, 25, 12), "17 of 25, groups": rest(17, 17, 25, 16, range(1, 9))}
for name, value in RESTS.items():
    print(f"   {name}: {value:.3f}")
check("the rests return 0.139 (ideas/test-split/rime-wider.md), 2.4 (ideas/test-hidden/glaze-more-signers.md) and 1.86 at 7 of 10 (proofs/glaze.md)",
      near(RESTS["17 of 25 on a ramp, 8 corrupt"], 0.139, 0.01) and near(RESTS["17 of 25, groups"], 2.40, 0.015)
      and near(rest(7, 7, 10, 6, (1, 2) if CONTROLS else (1, 2, 3)), 1.86, 0.01))

print("\n3. The choice that sends least, and the same on the high count")
SETTINGS = [  # name, signers, rest, engine, honest signers of a matched table, key free (rung 3), printed: attempts, rounding, kB; kB on the high count
    ("few, majority", 3, "three signers on pair seeds, key for 2 of 5", "three parties", False, False, (3.3, 4.2, 25, 34)),
    ("few, majority, rung 3", 3, "three signers on pair seeds, key for 2 of 5", "three parties", False, True, (3.0, 4.2, 22, 28)),
    ("few, helped", 3, "3 of 5, even split", "leaders, 3 of 5", False, False, (3.3, 12.5, 63, 89)),
    ("few, helped, all five sign", 5, "all five sign, a whole piece each", "leaders, all five make pieces", False, False, (3.9, 13.7, 81, 118)),
    ("few, unaided, transfers", 3, "3 of 5, even split", "transfers, 3 signers", False, False, (3.2, 2500, 12000, 17000)),
    ("few, unaided, silent squares", 3, "3 of 5, even split", "silent squares, 3 signers", False, False, (3.2, 340, 1600, 2300)),
    ("many, majority", 17, "17 of 25 on a ramp, 8 corrupt", "leaders, 8 corrupt, 25 in turns", 9, True, (4.6, 28, 180, 270)),
    ("many, majority, 17 alone", 17, "17 of 25 on a ramp, 8 corrupt", "leaders, 8 corrupt, 17 alone", 9, True, (4.6, 39, 250, 375)),
    ("many, helped, 13 sign", 13, "13 of 25, groups", "leaders, 13 of 25", False, True, (23, 54, 1420, 3400)),
    ("many, helped, all 25 sign", 25, "all 25 sign, 12 corrupt", "leaders, all 25 sign", 13, True, (5.4, 55, 400, 630)),
    ("many, unaided, silent squares", 17, "17 of 25, groups", "silent squares, 17 signers", False, True, (41, 870, 39000, 113000)),
    ("many, unaided, transfers", 17, "17 of 25, groups", "transfers, 17 signers", False, True, (41, 32000, 1.43e6, 4.1e6))]
least = {}
for name, signers, kind, engine, matched, free, printed in SETTINGS:
    least[name] = kb, number, rounding, second, width = best(signers, RESTS[kind], engine, matched, free)
    high = best(signers, RESTS[kind], engine, matched, free, high=True)
    print(f"   {name}: {kb:.3g} kB in {number:.3g} attempts, rounding {rounding:.3g} kB, rho2 {second:.2f}, sigma {width}; high count {high[0]:.3g} kB in {high[1]:.3g}")
    check(f"{name}: as printed", all(near(a, b) for a, b in zip((number, rounding, kb, high[0]), printed)))
seeds = [comb(24, f) for f in ((7, 11) if CONTROLS else (8, 12))]
work = log10(seeds[1] * SECOND * ands(12, 17))
print(f"   seeds of a party among 25: {seeds[0] * 32 / 1e6:.0f} and {seeds[1] * 32 / 1e6:.0f} MB; a rounding at 12 corrupt expands 10^{work:.1f} bits")
check("24 and 87 MB of seeds, and about 10^12 bits for a rounding", near(seeds[0] * 32, 24e6, 0.03) and near(seeds[1] * 32, 87e6, 0.02) and round(work) == 12)

print("\n4. Beside the named designs")
small, full = {}, {}
for threshold in (2, 3):                                       # specs/rime.md, "Fewer attempts": sessions of T + 1 attempts
    row = rime_row("STOCK_65", threshold, 5)
    full[threshold] = usual = row.session("flags")
    row.more = [threshold + (4 if CONTROLS else 1)]
    small[threshold] = row.session("flags")
    print(f"   Rime with accept bits first, {threshold} of 5: {usual[2] / 1000:.1f} kB in {usual[3]:.1f} rounds, and {small[threshold][2] / 1000:.1f} kB in "
          f"{small[threshold][3]:.1f} rounds in small sessions")
check("Rime sends 15 kB in 5 rounds at 2 of 5 and 35 kB in 12 rounds at 3 of 5, or 26 and 71 kB in its usual sessions, 6 and 14% above the lower counts",
      all(near(full[t][2], kb, 0.02) and near(full[t][2] / 1000 / least[name][0], over, 0.01) for t, kb, name, over in ((2, 26000, "few, majority", 1.06), (3, 71000, "few, helped", 1.14)))
      and near(small[2][2], 15000, 0.02) and near(small[3][2], 35500, 0.02) and round(small[2][3]) == 5 and round(small[3][3]) == 12)


def session(mean, size, accepted):
    """kB for sessions of the given size: a commitment for each attempt, and a masked response for each that all pass."""
    return (size * (2.5 if CONTROLS else 2.112) + 0.3 + 3.7 * size / mean / accepted) / (1 - (1 - 1 / mean) ** size)


printed = (Path(__file__).resolve().parents[1] / "all-live" / "sessions.out").read_text().split("narrow 17 of 25, K 374: ")[1]
tries, sent, tests = float(printed.split()[0]), int(printed.split("sent ")[1].split()[0]), 222.06      # with nine honest parties; attempts until all tests pass
fits = tests / tries
live = tests ** sqrt(9 / 13) / fits                            # the exponent of the tests falls as the root of the honest parties
ramp, all_live = [session(RAMP.ATTEMPTS[17], size, RAMP.FITS[17]) for size in (round(RAMP.ATTEMPTS[17]), 18)], (session(tries, round(tries), fits), session(live, round(live), fits), session(live, 26, fits))
print(f"   Rime on a ramp: {ramp[0]:.0f} kB, {ramp[1]:.0f} in sessions of 18; all-live: {all_live[0]:.0f} kB beside 16 corrupt, "
      f"{all_live[1]:.0f} beside 12 ({live:.0f} attempts), {all_live[2]:.0f} in sessions of 26")
check(f"the count of sessions returns {RAMP.SENT[17]:.0f} kB and {sent:,} kB within 5%, and gives {RAMP.SMALL:.0f} kB, 0.52 MB and 0.36 MB",
      near(ramp[0], RAMP.SENT[17], 0.05) and near(all_live[0], sent, 0.05) and near(ramp[1], RAMP.SMALL, 0.03) and near(all_live[1], 520, 0.03) and near(all_live[2], 360, 0.03))
wide = best(7, RESTS["7 of 10, even split"], "transfers, 7 signers", free=False)
print(f"   7 of 10 on stock pieces and transfers: {wide[1]:.3g} attempts, rounding {wide[2] / 1000:.2g} MB, {wide[0] / 1000:.3g} MB")
check("7 of 10 on stock pieces takes about 28 attempts, roundings of 9.9 MB and 295 MB, beside Nunatak's 74 MB",
      near(wide[1], 28) and near(wide[2], 9900, 0.03) and near(wide[0], 295000, 0.03))
for share, words, printed in ((0, "nothing", (17.5, 44, 135, 1250, 310)), (1, "a whole rounding", (28, 73, 200, 1510, 450))):
    rows = [best(signers, RESTS[kind], engine, matched, free, share)[0] for _, signers, kind, engine, matched, free, _ in
            (SETTINGS[k] for k in (0, 2, 6, 8, 9))]
    print(f"   kB if the secret test costs {words}: " + ", ".join(f"{value:.3g}" for value in rows))
    check(f"the five rows with a majority of holders, if the secret test costs {words}", all(near(a, b, 0.04) for a, b in zip(rows, printed)))
level = []
for index, other in ((0, small[2][2] / 1000), (2, small[3][2] / 1000)):
    _, signers, kind, engine, *_ = SETTINGS[index]
    level.append(next((k / 100 for k in range(100, 0, -1) if best(signers, RESTS[kind], engine, free=False, scale=k / 100)[0] <= other), 0))
print(f"   share of the price of roundings and tests at which the two small rows draw level with Rime: {level[0]:.2f}, {level[1]:.2f}")
check("they draw level at about half of these prices", near(level[0], 0.54, 0.03) and near(level[1], 0.52, 0.03))

print("\n5. The bound for key-free proofs on the local tests alone, T = 17, s2 at the stock width (reject-gauss.py, 'lower')")
unit = sqrt(TAU * (FIRST * hard_first(STOCK) ** 2 / REFERENCE ** 2 + (SECOND * STOCK ** 2 / 24500 ** 2 if CONTROLS else 0)))
discount = 1 - 2 * TAU / (5 * 256)                            # all weight on the five polynomials of s1


def lower(k, signers=17):
    miss = sqrt(ERROR) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))
    return signers * (min(2.0, (k + k / (k * k + 2)) * sqrt(discount * signers) * unit) + 2 * log(1 - miss)) if miss < 1 else 0.0


bound = exp(max(lower(k / 100) for k in range(600, 900)))
print(f"   shift {unit:.5f}, at least {bound:.2f} attempts, or {bound / low_pass:.0f} with the low bits")
check("about 14 attempts, and over 30 with the low bits", near(bound, 14, 0.01) and 30 < bound / low_pass < 35)

print("\n6. The window count, and the steps that lead to it from the lower count")
Q, REAL, RESERVE, NOISE = 8380417, 1.3, 6692, 1673
FILTER, NARROW = stored("atlas/mixed-keys.out", r"pass the filter: ([.\d]+)")[0], stored("variants/local_cores_tables.out", r"([.\d]+) and [.\d]+ of the challenges pass at 1,700")[0]
AMONG_THREE = stored("atlas/mixed-three.out", r"an attempt takes ([.\d]+) kB")[0]


@lru_cache(None)
def hints_pass(noise):
    """The chance of at most 55 hints, if noise of this variance joins c t0."""
    mean = SECOND * sqrt(2 / pi) * sqrt(TAU * 2 ** 26 / 12 + noise) / (2 * GAMMA2)
    return sum(exp(-mean) * mean ** k / factorial(k) for k in range(56))


def choices(signers, variance, matched, free, real=True, public=True, noise=NOISE, cells=(0,)):
    """For each key, width and cell of a coarse opening: the pass chance of the local tests, the margin on c s2, the pass chance
    of the verifier, and the number of the cell."""
    if public:
        keys = [(sqrt(eta * (eta + 1) / 3), TAU * eta) for eta in (range(2, 13) if free else [4])]
    else:
        keys = [(x / 20, MARGIN * x / 20 / STOCK) for x in range(30, 161, 2)] if free else [(STOCK, MARGIN)]
    for second, margin in keys:
        first = hard_first(second) if free else STOCK
        for width in range(104000, 160000, 2000):
            squared = FIRST * first ** 2 / (width ** 2 - (signers * RESERVE ** 2 if noise else 0)) + (SECOND * second ** 2 / 24500 ** 2 if CONTROLS else 0)
            shift = ((ROOM[matched] if matched else REAL) if real is True else real or 1) * sqrt(TAU * variance * signers * squared)
            slope = matched_slope(matched, shift) if matched else cut_slope(shift)
            local = exp(-signers * (slope * shift + shift ** 2 / 2)) * ((NARROW if matched else FILTER) if noise else 1)
            for index, cell in enumerate(cells):
                hints = hints_pass(signers * (noise ** 2 + cell ** 2 / 12)) / (1 if noise else hints_pass(0))
                yield local, margin, (1 - 2 * tail(BOUND / width)) ** FIRST * hints, index


def low_pass(margin):
    return (1 - margin / GAMMA2) ** SECOND


def tags(signers, corrupt, parties, share, leads=None):
    """kB an attempt: two tags kept for each signer and one share for each other, and for a batch the folded check, a leader's
    link, echoes and the key tags of 8.1 kB. leads: 1 for a helper that leads and sends no share, 0 for a signer beside it."""
    link = corrupt / parties if leads is None else leads
    return PRICE * (0.032 * (2 * signers + (signers - 1) * (leads != 1)) + (5 * share + 15 * link + 0.43 * parties + 8.1 * signers) / 32)


def one_each(signers, variance, roundings, matched=False, free=True, tag=0.0, sizes=(HIGH_BITS, 1.6, 3.5 + 3.68), less=None, lead_tag=0.0, **steps):
    """One rounding in each attempt: (kB, attempts). sizes are the kB of w1, of the first stage and of a pass. less and lead_tag: where helpers lead."""
    rows = []
    for local, margin, fit, _ in choices(signers, variance, matched, free, **steps):
        for rounding, step in roundings:
            number = 1 / (local * low_pass(margin + step) * fit)
            own, secret = rounding - (less or 0), not steps.get("public", True)
            test, end = (TEST_SHARE * own, RESPONSE) if secret else (sizes[1], sizes[2])
            helper = 0 if less is None else number * (rounding * (1 + local * TEST_SHARE * secret) + lead_tag)
            rows.append((max(number * (own + sizes[0] + tag + local * test) + end / fit, helper), number))
    return min(rows)


paid, sized, factors = lambda shift: cut_slope(shift) * shift + shift ** 2 / 2, [], {}
for name, signers in (("two parts", 2), ("three pieces", 3), ("3 of 5", 3), ("4 of 7", 4), ("5 of 9", 5), ("7 of 10", 7)):
    variance, width, checked = stored("atlas/mixed-keys.out", name + r": m ([.\d]+), deviation of z (\d+), .*ln M ([.\d]+)")
    shift = sqrt(TAU * variance * signers * (FIRST * STOCK ** 2 / (width ** 2 - signers * RESERVE ** 2) + (SECOND * STOCK ** 2 / 24500 ** 2 if CONTROLS else 0)))
    sized.append(near(paid(REAL * shift), checked))
    factors[name] = factor = next(k / 100 for k in range(1, 200) if paid(k / 100 * shift) >= checked)
    print(f"   stock pieces, {name}: ln M = {paid(REAL * shift):.4f}, beside {checked:.4f} in mixed-keys.out, which shifts {factor:.2f} times longer reach")
check("the longer shift returns ln M of Rime's key check and cost within 6% on six sharings", all(sized))
THREE = (2 / 3 * HIGH_BITS, 3.072 / 3, (4.416 + 2 * RESPONSE) / 3)   # one side sends 16 bits of the low part, and the other all 23 on a pass
LARGE = {"many, majority": (8, 25, 17 / 25, 28 * 8 / 25), "many, helped, 13 sign": (12, 25, 1, 0), "many, helped, all 25 sign": (12, 25, 1, 28 * 12 / 25),
         "few, helped": (2, 5, 1, 0)}                             # corrupt, parties, share of the ANDs, a signer's bits as a leader in the mean


def roles(name, signers, engine):
    """The tags of a signer, and where helpers lead also those of a helper and what a signer saves on a rounding."""
    if maker_saves(engine) is None:
        return dict(tag=tags(signers, *LARGE[name][:3]))
    return dict(tag=tags(signers, *LARGE[name][:3], 0), less=maker_saves(engine), lead_tag=tags(signers, *LARGE[name][:3], 1))


window = {}
for (name, signers, kind, engine, matched, free, _), printed in zip(SETTINGS, [
        (4.6, 32), (4.0, 28), (5.1, 81), None, (4.8, 12000), (4.8, 1700), (8.7, 320), None, (74, 4300), (9.8, 680), (170, 150000), (170, 5.5e6)]):
    if printed:
        more = dict(tag=PRICE * AMONG_THREE, sizes=THREE) if engine == "three parties" else roles(name, signers, engine) if name in LARGE else {}
        window[name] = one_each(signers, RESTS[kind], ENGINES[engine], matched, free, **more)
        print(f"   {name}: {window[name][0]:.4g} kB in {window[name][1]:.3g} attempts")
        check(f"{name}: window count as printed", near(window[name][1], printed[0], 0.03) and near(window[name][0], printed[1], 0.03))
for name, signers, kind, engine, matched, free, _ in (SETTINGS[k] for k in (8, 10, 11)):
    kb, number = one_each(signers, RESTS[kind], ENGINES[engine], matched, free, real=factors["7 of 10"], **(roles(name, signers, engine) if name in LARGE else {}))
    print(f"   {name}, at the factor of 7 of 10: {kb:.4g} kB in {number:.3g} attempts")
seven = one_each(7, RESTS["7 of 10, even split"], ENGINES["transfers, 7 signers"], free=False, real=factors["7 of 10"])
print(f"   7 of 10 on transfers: {seven[0] / 1000:.3g} MB in {seven[1]:.3g} attempts")
check("7 of 10: 91 attempts and 890 MB", near(seven[1], 91, 0.03) and near(seven[0], 890000, 0.03))
for index, printed in ((6, (4.6, 6.0, 8.2, 8.7)), (8, (23, 35, 70, 74)), (9, (5.4, 6.8, 9.3, 10))):
    name, signers, kind, engine, matched, free, _ = SETTINGS[index]
    rows = [one_each(signers, RESTS[kind], ENGINES[engine], matched, free, less=maker_saves(engine), real=real, public=public, noise=noise)
            for real, public, noise in ((False, False, 0), (True, False, 0), (True, True, 0), (True, True, NOISE))]
    print(f"   {name}: lower count, longer shifts, open window, noise, tags: " + ", ".join(f"{kb:.4g} kB in {number:.3g}" for kb, number in rows + [window[name]]))
    check(f"{name}: the steps start at the lower count, and take the printed attempts",
          near(rows[0][0], least[name][0], 0.01) and all(near(row[1], value, 0.04) for row, value in zip(rows, printed)))

print("\n7. The same count if each signer enters its piece in bits, and beside a count of messages among three parties")


def summands(number, share, entry):
    """Each of the given number of signers enters its piece in bits."""
    return [(PRICE * kilobytes(share * ands(number - 1, places) + entry), (number - 1) * GAMMA2 / 2 ** places) for places in range(13, 21)]


def dealers(number, corrupt, parties, slots):
    """The same on pair keys (proofs/gyre-helped-adders.md, section 1): a dealer tells the points that streams do not give, at
    five bits for three, and each AND and each sum takes an extracted mask."""
    told = parties - (corrupt + slots - 1) - 2
    mask = told / (parties - corrupt)
    packed = (mask + (slots - 1) / (parties - corrupt) + 1) / slots
    gate, own = (1 + mask * 5 / 3, told + 1) if slots == 1 else (packed * 5 / 3, (told + slots) / slots)
    return [(PRICE * kilobytes(own * ((places + 4) * 5 / 3 + 25 - places) + (number - 1) * (places + 3) * gate + 23 * packed + (23 / slots if slots > 1 else 0)),
             (number - 1) * GAMMA2 / 2 ** places) for places in range(13, 21)]


ramp_rest = RESTS["17 of 25 on a ramp, 8 corrupt"]
two_lead = (2 * 3.75 ** (1 / 3) + 1) ** 3 / 27     # two signers lead in turn with rests of 3.75, the third has one piece, and widths go as cube roots
entered = [
    ("on seeds, helpers, 3 of 5, rung 2", one_each(3, two_lead, summands(3, 1, 50 * 2 / 3), free=False, tag=tags(3, 2, 5, 1)), 96),
    ("on seeds, helpers, 7 of 13, the shortest linear sharing", one_each(7, shortest(7, 13), summands(7, 1, 50 * 6 / 7), tag=tags(7, 6, 13, 1)), 460),
    ("on seeds, 17 of 25", one_each(17, ramp_rest, summands(17, 17 / 25, 50), 9, tag=tags(17, 8, 25, 17 / 25)), 560),
    ("on seeds, 13 of 25", one_each(13, RESTS["13 of 25, groups"], summands(13, 1, 50), tag=tags(13, 12, 25, 1)), 4700),
    ("on pair keys, 17 of 25", one_each(17, ramp_rest, dealers(17, 8, 25, 5), 9, tag=tags(17, 8, 25, 17 / 25)), 710),
    ("on pair keys, 13 of 25, the shortest linear sharing", one_each(13, shortest(13, 25), dealers(13, 12, 25, 1), tag=tags(13, 12, 25, 1)), 16000)]
for name, (value, number), _ in entered:
    print(f"   {name}: {value:.4g} kB in {number:.3g} attempts")
check("96 kB, 0.46, 0.56 and 4.7 MB on seeds, and 0.71 and 16 MB on pair keys", all(near(value, printed, 0.02) for _, (value, _), printed in entered))
counted = lambda form: stored("atlas/mixed-three.out", form + r".*: ([.\d]+) attempts; kB: all three ([.\d]+)")
three = one_each(3, 1.0, ENGINES["three parties"][2:3], free=False, tag=PRICE * AMONG_THREE, sizes=(0, 3.072 / 3, (4.416 + RESPONSE) / 3), noise=1183)
tries, sent = counted("16 places, first digit of three")
print(f"   all three of 2 of 3, at 16 places: {3 * three[0]:.4g} kB in {three[1]:.3g} attempts, beside {sent} in {tries} by messages, which give this count its tags and links")
check("the count of messages (mixed-three.py) returns within 3%", near(3 * three[0], sent, 0.03) and near(three[1], tries, 0.03))
row, coarse, wider = rime_row("STOCK_65", 2, 3), counted("4 places, [.\\d]+ names a side")[1] / 3, counted("at the margin 196, 4 places")[1] / 3
row.more = [6 if CONTROLS else 3]
print(f"   the coarse form sends {coarse:.1f} kB in the mean of three at the margin 155 and {wider:.1f} at 196, and Rime at 2 of 3 sends {row.session('flags')[2] / 1000:.1f} kB in small sessions")
check("the coarse form passes under the lower count at the margin 155 and not at 196, and Rime's 14 kB at 2 of 3 lie under all",
      near(row.session("flags")[2], 14000, 0.03) and row.session("flags")[2] / 1000 < coarse < least["few, majority"][0] < wider)

print("\n8. A core that serves until its attempt passes the local tests")
BITS = (10, 11, 12, 13)


def dithers(corrupt):
    """Full adders on the top four places, for the core's top, one carry and corrupt + 1 dithers."""
    total = carries = 0
    for place in range(3):
        carries = (corrupt + 2 + (1 if place == 0 else carries)) // 2
        total += carries
    return total


def reused(signers, variance, matched, free, each, cores, lower, test=TEST_SHARE, blocks=3, release=0.0, helper=None):
    """(kB, attempts, cores). each gives the kB of an attempt by its bits, and cores lists (kB, step, kB of a whole rounding).
    The lower count tests in secret and spends a whole core. The window count opens its blocks in turn. helper: for a helper that
    leads, its kB of an attempt by the bits, and what it sends more for a core and for a whole rounding."""
    steps = dict(real=False, public=False, noise=0) if lower else {}
    rows = []
    for local, margin, fit, index in choices(signers, variance, matched, free, cells=[Q / 2 ** bits for bits in BITS], **steps):
        for core, step, whole in cores:
            low = low_pass(margin + step)
            spent = 1 if lower else sum(low ** (k / blocks) for k in range(blocks)) / blocks
            number = 1 / (local * low * fit)
            signer = number * (each(BITS[index]) + local * (core + test * whole if lower else spent * (core + 1.6))) + (RESPONSE if lower else 3.5 + 3.68) / fit + release
            other = number * (helper[0](BITS[index]) + local * (spent * (core + helper[1]) + lower * test * (whole + helper[2]))) if helper else 0
            rows.append((max(signer, other), number, number * local * spent))
    return min(rows)


def four_counts(setting, cores, fixed, release=0.0, lead=None):
    """The lower count, the window count on three blocks and on whole cores, and the lower count with a free secret test.
    lead: where helpers do not sign, a helper's kB of tags and batch for an attempt, and what it sends more for a core."""
    name, signers, kind, engine, matched, free, _ = setting
    corrupt, _, share, _ = LARGE[name]
    cores, rows = [(core, step, whole - (maker_saves(engine) or 0)) for core, step, whole in cores], []
    for lower, more in ((True, {}), (False, {}), (False, dict(blocks=1)), (True, dict(test=0))):
        gates = lambda bits: kilobytes(share * (bits - 5 + dithers(corrupt)))
        helper = (lambda bits: gates(bits) + (0 if lower else lead[0]), lead[1], maker_saves(engine)) if lead else None
        rows.append(reused(signers, RESTS[kind], matched, free, lambda bits: gates(bits) + kilobytes(bits + 4) + (0 if lower else fixed),
                           cores, lower, release=0 if lower else release, helper=helper, **more))
    print(f"   {name}: " + "; ".join(f"{kb:.4g} kB in {number:.3g} attempts on {spent:.2g} cores" for kb, number, spent in rows))
    return [row[0] for row in rows]


print("   lower count; window count on three blocks; on whole cores; lower count with a free secret test")
again, better = {}, {}
for index, printed in ((2, (59, 61, 69, 39)), (6, (120, 180, 200, 84)), (8, (550, 1320, 1450, 430)), (9, (250, 340, 390, 173))):
    name, signers, _, engine, *_ = SETTINGS[index]
    corrupt, parties, share, lead = LARGE[name]
    cores = [(PRICE * kilobytes(share * ands(corrupt, places) + lead), step, whole) for places, (whole, step) in zip(range(13, 21), ENGINES[engine])]
    role = roles(name, signers, engine)
    again[name] = four_counts(SETTINGS[index], cores, role["tag"], lead=(role["lead_tag"], PRICE * kilobytes(28)) if "less" in role else None)
    check(f"{name}: with reuse, as printed", all(near(a, b, 0.03) for a, b in zip(again[name], printed)))
check(f"the lower counts pass under the ramp's {RAMP.SMALL:.0f} kB, Glaze's 0.86 MB and the all-live signer's 0.35 MB, and the window counts lie within 7% of {RAMP.SENT[17]:.0f} kB, 1.37 and 0.35 MB",
      again["many, majority"][0] < ramp[1] and again["many, helped, 13 sign"][0] < 856 and again["many, helped, all 25 sign"][0] < all_live[2]
      and near(again["many, majority"][1], RAMP.SENT[17], 0.07) and near(again["many, helped, 13 sign"][1], 1370, 0.07) and near(again["many, helped, all 25 sign"][1], all_live[2], 0.07))
print("   the same on extracted cores")
for index, (outputs, dealing, additions, weight), printed in ((6, (5, 21, 26, 13), (105, 116, 128, 67)), (8, (4, 23, 29, 17), (490, 1260, 1370, 360)),
                                                              (9, (4, 23, 29, 17), (208, 205, 233, 130))):
    name, signers, _, engine, *_ = SETTINGS[index]                # the matrices of proofs/gyre-helped-adders.md, section 1
    corrupt, parties, share, _ = LARGE[name]
    cores = [(PRICE * kilobytes(share * additions / outputs * (places + 3) + 26 * dealing / outputs / parties), (weight - 1) * GAMMA2 / 2 ** places, whole)
             for places, (whole, _) in zip(range(13, 21), ENGINES[engine])]
    batch = PRICE * (5 * share + 15 * dealing / parties + 0.43 * parties) / 32
    fixed = batch if signers > 2 * corrupt else batch + PRICE * (0.032 * (3 * signers - 1) + 8.1 * signers / 32)   # a majority tests degrees and needs no tags
    better[name] = four_counts(SETTINGS[index], cores, fixed, 0.128 * (signers - 1), None if maker_saves(engine) is None else (fixed - PRICE * 0.032 * (signers - 1), 0))
    check(f"{name}: on extracted cores, as printed", all(near(a, b, 0.03) for a, b in zip(better[name], printed)))
over = [value / 96 - 1 for value in (better["many, majority"][0], better["many, majority"][1], again["many, majority"][0])]
print("   over the 96 kB of Glaze on a ramp: " + ", ".join(f"{value:.2f}" for value in over))
check("105, 116 and 120 kB lie 9, 21 and 24% above Glaze on a ramp, and a free test passes under its 87 kB",
      all(abs(a - b) < 0.01 for a, b in zip(over, (0.09, 0.21, 0.24))) and again["many, majority"][3] < 87 and better["many, majority"][3] < 87)
corrupt, parties, share, lead = LARGE["many, majority"]          # ideas/test-split/rime-wider.md: on a family of 30,000 holder sets rests grow by up to a half
engine, each_tag = ENGINES["leaders, 8 corrupt, 25 in turns"], tags(17, corrupt, parties, share)
cores = [(PRICE * kilobytes(share * ands(corrupt, places) + lead), step, whole) for places, (whole, step) in zip(range(13, 21), engine)]
family = [one_each(17, 1.5 * ramp_rest, engine, 9, real=False, public=False, noise=0), one_each(17, 1.5 * ramp_rest, engine, 9, tag=each_tag)]
family += [reused(17, 1.5 * ramp_rest, 9, True, lambda bits: kilobytes(bits + share * (bits - 5 + dithers(corrupt)) + 4) + (0 if lower else each_tag), cores, lower)
           for lower in (True, False)]
print("   17 of 25 on a family of holder sets, lower and window count, then on reused cores: " + ", ".join(f"{row[0]:.3g} kB in {row[1]:.3g}" for row in family))
over = [family[1][0] / kb - 1 for kb in (RAMP.SENT["family"], RAMP.CRATE["family"][1])]
check(f"on a family of holder sets 0.20 MB in 5.3 attempts and 0.39 in 11, which lies {over[0]:.0%} over the ramp's {RAMP.SENT['family']:.0f} kB and {over[1]:.0%} over its {RAMP.CRATE['family'][1]:.0f} at the crate's nonces, or 0.13 and 0.21 MB on reused cores",
      all(near(row[0], value, 0.03) for row, value in zip(family, (200, 390, 130, 210))) and min(over) > 0 and near(family[0][1], 5.3, 0.03) and near(family[1][1], 11, 0.05))
step_bits, rounding_bits = 10 + (5 + dithers(1)) * 4 / 3, ENGINES["three parties"][1][0] * 8000 / SECOND * (4 if CONTROLS else 1)
print(f"   three parties: an attempt on a core takes {step_bits:.0f} bits a coefficient from a party, and a rounding {rounding_bits:.0f}")
check("among three parties reuse saves nothing", step_bits > rounding_bits)


def nodes(signers):
    """The balanced tree of proofs/nunatak-ot.md, section 2: the signers under the two sides of each node, the root first."""
    left = (signers + 1) // 2
    return [(left, signers - left)] + nodes(left) + nodes(signers - left) if signers > 1 else []


def products(signers, low, top):
    """Products of two signers' bits in one adder. A first carry multiplies the two sides, and a later one all ordered pairs under
    the node. At the root the top places open as they appear."""
    (a, b), *inner = nodes(signers)
    return sum(x * y + (low + top - 2) * (x + y) * (x + y - 1) for x, y in inner) + top * a * b + (low - 1) * signers * (signers - 1)


def on_core(signers, bits, places):
    """The share of a rounding that an attempt on a core takes: its carries and its sum with the dithers run among all signers."""
    dither = sum(x * y + 2 * (x + y) * (x + y - 1) for x, y in nodes(signers))
    return ((bits - 5 + 3) * signers * (signers - 1) + dither) / products(signers, places, 4)


bit = 150 if CONTROLS else 289
totals = [(5.7 * products(t, b, 4) * SECOND + 1.7 * products(t, a, 3) * FIRST) * bit / 8e6 / t for t, a, b in ((3, 16, 15), (5, 18, 16), (7, 20, 17), (17, 20, 19))]
print("   the tree's products give " + ", ".join(f"{value:.3g}" for value in totals) + " MB, and an attempt on a core at 10 and 11 bits "
      + ", ".join(f"{on_core(t, bits, b):.2f}" for t, b in ((7, 17), (17, 19)) for bits in (10, 11)) + " of a rounding at 7 and 17 signers")
check("the count of products returns 18.6, 43.5, 70 and 226 MB of ideas/test-opened/nunatak-ot.md within a tenth", all(near(a, b, 0.1) for a, b in zip(totals, (18.6, 43.5, 70, 226))))
alone = [reused(signers, RESTS[kind], False, free, lambda bits: part(bits) * whole + kilobytes(bits + 4), [(whole, 0, whole)], True)[0] / 1000
         for signers, kind, whole, free, part in (
             (7, "7 of 10, even split", ENGINES["transfers, 7 signers"][0][0], False, lambda bits: on_core(7, bits, 17)),
             (17, "17 of 25, groups", ENGINES["transfers, 17 signers"][0][0], True, lambda bits: on_core(17, bits, 19)),
             (17, "17 of 25, groups", ENGINES["silent squares, 17 signers"][0][0], True, lambda bits: on_core(17, bits, 19)),
             (17, "17 of 25, groups", ENGINES["silent squares, 17 signers"][0][0], True, lambda bits: 0))]
print("   unaided, lower count on reused cores: " + ", ".join(f"{value:.3g} MB" for value in alone) + ", the last with free products in each attempt")
check("0.16 GB at 7 of 10 and 0.78 GB at 17 of 25 on transfers, and 21 MB on silent squares, or 4.0 with free products",
      all(near(a, b, 0.03) for a, b in zip(alone, (160, 780, 21, 4.0))))

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
