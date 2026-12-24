"""Attempts for one signature at N = T under local tests and under one joint coin (ideas/test-split/stretching-local-rejection.md,
Figure 1 and Table 1), and the pad on an opened sum of scores.

Run: python3 stretching.py   (under a minute on one core)

One model serves all rows. ML-DSA-65, T signers of T, T - 1 corrupt, 2^64 sessions of K attempts, where K is twice the mean count
(accept bits first, as _fit.py fits rows above five parties). Each share is one Gaussian piece of suite 5 at 4 of 4, whose MLWE
instance does not depend on T. Nonces have the variances 32 V and V. The rate c at which an accepted attempt fits the format is
read from the measured curve with Rime's steering. V is chosen for the fewest attempts, and commitments keep 10, 11 or 12 bits,
whichever sends the fewest bits of commitments for a signature (Rime's suites keep 10, and a column gives that count). nu is the mean shift of a signer in deviations of its nonce.

Local tests: ln M is the least value at which Rime's Lambda stays at 1,640 (_renyi.py), and a signature takes M^T / c attempts.
One joint coin: the summed score theta is normal with mean -s^2/2 and deviation s, and the level L is the least at which the
clipped mass E (exp(theta - L) - 1)+ of all attempts keeps a budget. This is the term delta of proofs/glaze.md, Lemma 5.
  bit only    No pad. The honest score is taken at the longest shift that Rime's key check and filter admit. The check bounds the
              mean of exp(tilt x) over challenges for the energy x of one share, so by convexity also for the mean energy of T - 1.
  all         Each score is padded to tau times the largest of the 128 weighed energies of a piece, which bounds every challenge. A
              key check keeps the pieces under a cap. The loss of Rime's row (Lambda / 4,096 and the redraw) is split between
              the redraw and the clipped mass, for the fewest attempts.
  filtered    Each score is padded to the longest shift that Rime's key check and filter admit.
An opened sum must fall in a window of 3.5 nats, as in Glaze.

Ideal or rough: the coin, the samplers and the checks on corrupt signers' draws are exact and free. A column gives the bits that
Rime's sampler and masks would add (Lambda_s of proofs/rime.md, Lemma 4), which large rows must cut by a finer sampler. The rows of the joint coin
count one term of a proof and prove nothing. Rows of local tests past five signers are counts, and Lemma 10's conditions are not tested.
"""
import importlib
import sys
from math import comb, exp, expm1, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import log_ndtr

import _fit
import _keycheck
import _renyi
from _mldsa import SETS, sample_in_ball, times
from _steer import z_rate
from _variant_rows import rows

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "variants"))
GLAZE = {r.t: r for r in importlib.import_module("_glaze_rows").table_3() if r.t == r.n}
PS, SMOOTH, WINDOW, ORDER = SETS[65], _renyi.WIDTH[65, 32], 3.5, 4096
SUITE = {r["T"]: r for r in rows(5) if r["T"] == r["N"]}
CURVE, LOW, HIGH = _fit.hint_curve(65)
failed = []


def check(text, holds):
    print(f"  {text}: {'pass' if holds else 'FAIL'}")
    if not holds:
        failed.append(text)


def fits(t, v, hidden):
    return CURVE(hidden) * z_rate(PS, sqrt(32 * v * t)) - _fit.MARGIN


def widths(t, key, bits, longer=1.0):
    """Rows at each width of the noise that hints absorb, with the rate c. longer stretches every shift."""
    for hidden in range(LOW, HIGH + 1, 125):
        v = hidden**2 / t - _fit.ROUNDING / 4 ** (bits - 10)
        if v > 2 * SMOOTH**2 and 0.05 < fits(t, v, hidden) < 0.98:
            yield _renyi.Row(PS, t, t, None, 1, v, hidden, 1, key["nom"] * longer**2, key["tilt"], key["off"], key["nb"]), fits(t, v, hidden)


def local(t, key, bits, form="flags", longer=1.0):
    best = None
    for row, c in widths(t, key, bits, longer):
        if best and 8.5 * row.b0 * t - log(c) > log(best["tries"]):  # no row has ln M under 8.5 nu
            continue
        lo, hi = 6 * row.b0, 13 * row.b0
        for _ in range(16):
            mid = (lo + hi) / 2
            row.ell, row.k = mid * row.z, _fit.attempts(form, c * exp(-t * mid), t)
            lo, hi = (lo, mid) if _renyi.cost(row, cells=2048)["lam"] <= _fit.BUDGET else (mid, hi)
        assert 8.5 * row.b0 < hi < 12.9 * row.b0
        if best is None or exp(t * hi) / c < best["tries"]:
            best = dict(tries=exp(t * hi) / c, bits=bits, hidden=row.hidden, c=c, nu=row.b0, exponent=t * hi, slope=hi / row.b0 / sqrt(_renyi.x_max(row)))
    return best


def ln_clipped(level, s):
    """ln E (exp(theta - level) - 1)+ for theta normal with mean -s^2/2 and deviation s."""
    k = (level - s * s / 2) / s
    first, second = -level + log_ndtr(-k), log_ndtr(-(k + s))
    return first + np.log(-np.expm1(second - first))


def joint(t, key, bits, pads=None):
    """pads lists (squared pad over the mean shift, budget in nats); None opens the bit alone."""
    best = None
    for row, c in widths(t, key, bits):
        theta, top = SMOOTH**2 / row.v, _renyi.x_max(row)
        keep = c * -expm1(-WINDOW) if pads else c
        count = lambda level: 64 * log(2) + log(2 / keep) + level  # ln of 2^64 K
        for pad, nats in pads or [(None, _fit.BUDGET / ORDER)]:
            if pad:
                s = row.b0 * sqrt(t * pad / (1 - theta))
                mass = lambda level: ln_clipped(level, s)
            else:
                s, x = row.b0 * sqrt(t), top * np.arange(1025) / 1024
                spread = row.b0 * np.sqrt(top / (1 - theta) + (t - 1) * x[1:])
                mass = lambda level: log(8) + row.o + 0.01 + np.max(ln_clipped(level, spread) - row.nu * x[:-1])
            level = brentq(lambda y: mass(y) + count(y) - log(nats), 4 * s, 16 * s)
            if best is None or exp(level) / keep < best["tries"]:
                best = dict(tries=exp(level) / keep, bits=bits, hidden=row.hidden, c=c, nu=row.b0, exponent=level, slope=level / s, pad=sqrt(pad or 1), nats=nats)
    return best


def fewest(count, *args, **more):
    return min((count(*args, bits, **more) for bits in (10, 11, 12)), key=lambda r: r["tries"] * r["bits"])


def sample(key, count, seed):
    """The largest weighed energy of each piece over the nominal mean, and whether the piece passes the row's key check."""
    rng, dist = np.random.default_rng(seed), key and (key["vp1"] / 256, key["vp2"] / 256)
    nom = key["nom"] if key else _keycheck.nominal(PS, None, 4, 4)
    xi = np.concatenate([_keycheck.spectra(PS, _keycheck.draw(PS, dist, 250, rng), np.eye(250)) for _ in range(count // 250)]) / nom
    return PS.tau * xi.max(axis=1), key and _keycheck.statistic(PS, xi, key["tilt"]) <= -key["off"] / 2**30


def sampler(t, tries):
    count = 2.0**64 * 2 * tries
    return ((count * t + 1) * (2816 * 2**-92.43 + 2**-118.1) + count * comb(t, 2) * 1280 * 2**-105.1) / log(2)


def short(x):
    return f"{x:.1f}" if x < 100 else f"{float(f'{x:.3g}'):,.0f}"


print("1. The rows of suite 5 at N = T (two rounds, 10 bits): T | all accept once in | attempts for a signature | the search, on the row's key")
for t, r in SUITE.items():
    every, found = exp(t * r["lnMZ"] / (64 * r["V"])), local(t, r, 10, "masked")["tries"]
    tries = every / fits(t, r["V"], r["hid"])
    check(f"{t} | {every:.2f} | {tries:.2f} | {found:.2f} (within 1%)", abs(found / tries - 1) < 0.01)
found = local(t, r, 10, "masked", 1.02)["tries"]
check(f"control: with shifts 2% longer the search gives {found:.2f} at {t} of {t} (not within 1%)", abs(found / tries - 1) > 0.01)

print("\n2. The pad, as a factor on the mean shift")
KEY, COUNT = SUITE[4], 40000
largest, passes = sample(KEY, COUNT, 1)
rate = float(passes.mean())
at = lambda x, p: sqrt(np.quantile(x, p))
spread = lambda x, p: (at(x, p + sqrt(p * (1 - p) / len(x))) - at(x, p - sqrt(p * (1 - p) / len(x)))) / 2
print(f"  {COUNT:,} pieces of variances {KEY['vp1'] / 256:.1f} and {KEY['vp2'] / 256:.2f}; Rime's key check passes {rate:.3f} +- {sqrt(rate * (1 - rate) / COUNT):.3f}")
print("  for all challenges, if a check keeps this share of the pieces: "
      + "; ".join(f"{p:.2f}: {at(largest, p):.4f} +- {spread(largest, p):.4f}" for p in (0.5, 0.65, rate)))
stock = sample(None, 10000, 2)[0]
print(f"  the same on 10,000 stock pieces, where the second part holds 97% of the energy: 0.50: {at(stock, 0.5):.4f} +- {spread(stock, 0.5):.4f}")
FILTERED = _renyi.x_max(next(widths(4, KEY, 10))[0])
print(f"  for the challenges that Rime's filter admits, under its key check: {sqrt(FILTERED):.3f}")
rng, drawn, aimed = np.random.default_rng(3), [], []
for _ in range(40):
    s = _keycheck.draw(PS, (KEY["vp1"] / 256, KEY["vp2"] / 256), 1, rng)
    xi = _keycheck.spectra(PS, s, np.eye(1))[0]
    wave = np.cos(np.arange(256) * _keycheck.THETA[xi.argmax()])  # a challenge whose signs follow the root of the largest energy
    aim = np.where(abs(wave) >= np.sort(abs(wave))[-PS.tau], np.sign(wave), 0).astype(np.int64)
    aim[np.flatnonzero(aim)[PS.tau:]] = 0
    for c, kept in [(sample_in_ball(PS, rng.bytes(48)), drawn) for _ in range(50)] + [(aim, aimed)]:
        shift = times(c, s.ravel()).astype(float)
        energy = (shift[:PS.n1] ** 2).sum() + 32 * (shift[PS.n1:] ** 2).sum()
        kept.append((sqrt(energy / (PS.tau * xi.mean())), sqrt(xi.max() / xi.mean())))
drawn, aimed = np.array(drawn), np.array(aimed)
check(f"products in the ring on 40 pieces: 2,000 drawn challenges reach {drawn[:, 0].max():.2f} times the mean shift, and one aimed at the largest energy"
      f" {aimed[:, 0].min():.2f} to {aimed[:, 0].max():.2f}; none passes the bound", (drawn[:, 0] <= drawn[:, 1]).all() and (aimed[:, 0] <= aimed[:, 1]).all())
check(f"control: a pad of 1.1 is passed by {int((aimed[:, 0] > 1.1).sum())} of the 40 aimed challenges (over half)", (aimed[:, 0] > 1.1).mean() > 0.5)

print("\n3. The clipped mass")
draws = np.random.default_rng(4).standard_normal(4 * 10**6) * 0.3 - 0.045
for name, level, want in (("at level 0.6 and deviation 0.3", 0.6, True), ("control: against the closed form at level 0.65", 0.65, False)):
    y = np.maximum(np.expm1(draws - 0.6), 0)
    check(f"{name}: sampled {y.mean():.3e} +- {y.std() / sqrt(len(y)):.0e}, closed form {exp(ln_clipped(level, 0.3)):.3e} ({'within' if want else 'outside'} three errors)",
          (abs(y.mean() - exp(ln_clipped(level, 0.3))) < 3 * y.std() / sqrt(len(y))) == want)
for t, r in GLAZE.items():
    s = r.b / 10**4 * sqrt(t)
    level, wrong = (brentq(lambda y: ln_clipped(y, s) + n * log(2) - log(0.25), s, 30 * s) for n in (72, 64))
    check(f"Glaze's B at {t} of {t}, 0.25 nat over 2^72 attempts: level {level:.2f}, where its row has {r.level / 1000:.2f} with the cheaters' choice in a shell (1 to 4% more)",
          1.01 < r.level / 1000 / level < 1.04)
check(f"control: over 2^64 attempts the last level is {wrong:.2f} (over 4% under the row)", r.level / 1000 / wrong > 1.04)

LOSS = _fit.BUDGET / ORDER - log(rate)
split = lambda x, loss: [(np.quantile(x, p), loss + log(p)) for p in np.arange(0.56, 0.95, 0.01) if loss + log(p) > 0]
print(f"\n4. Attempts for a signature. The loss of Rime's row is {_fit.BUDGET / ORDER / log(2):.2f} bit for the tests and {-log2(rate):.2f} for the redraw.")
print("  local tests: T | attempts | bits, hidden width, c | nu | T ln M | over T^1.5 | ln M over the longest shift | attempts at 10 bits | K | bits of the sampler")
table = {}
for t in (4, 6, 8, 10, 12):
    r = table["local", t] = fewest(local, t, KEY)
    print(f"  {t} | {short(r['tries'])} | {r['bits']}, {r['hidden']:,}, {r['c']:.2f} | {r['nu']:.4f} | {r['exponent']:.2f} | {r['exponent'] / t**1.5:.3f} | {r['slope']:.1f}"
          f" | {short(local(t, KEY, 10)['tries'])} | {round(2 * r['tries']):,} | {sampler(t, r['tries']):.2f}")
FORMS = (("bit only", None), ("all", split(largest, LOSS)), ("filtered", [(FILTERED, _fit.BUDGET / ORDER)]))
for name, pads in FORMS:
    print(f"  one joint coin, {name}: T | attempts | bits, hidden width, c | nu | pad | L | over T | L over pad nu sqrt(T) | attempts at 10 bits | bits of the sampler")
    for t in (4, 8, 12, 16, 17, 20, 24, 32):
        r = table[name, t] = fewest(joint, t, KEY, pads=pads)
        print(f"  {t} | {short(r['tries'])} | {r['bits']}, {r['hidden']:,}, {r['c']:.2f} | {r['nu']:.4f} | {r['pad']:.2f} | {r['exponent']:.2f} | {r['exponent'] / t:.3f}"
              f" | {r['exponent'] / (r['pad'] * r['nu'] * sqrt(t)):.1f} | {short(joint(t, KEY, 10, pads)['tries'])} | {sampler(t, r['tries']):.2f}")
half = [(np.quantile(largest, 0.5), _fit.BUDGET / ORDER)]
print("  all, on the better half of the pieces (one bit for the redraw), at 8, 12, 16 and 32: " + ", ".join(short(fewest(joint, t, KEY, pads=half)["tries"]) for t in (8, 12, 16, 32)))
print("  Glaze's rows, on its own key, check and filter, at its levels and widths, 10 bits: "
      + ", ".join(f"{t}: {short(exp(r.level / 1000) / -expm1(-WINDOW) / CURVE(r.dev2) / z_rate(PS, r.dev1))}" for t, r in GLAZE.items()))
wide, ok = sample(SUITE[5], 10000, 5)
print("  on the piece of 5 of 5, the widest at N = T: local tests " + ", ".join(f"{t}: {short(fewest(local, t, SUITE[5])['tries'])}" for t in (8, 12))
      + "; all " + ", ".join(f"{t}: {short(fewest(joint, t, SUITE[5], pads=split(wide, _fit.BUDGET / ORDER - log(ok.mean())))['tries'])}" for t in (8, 32)))
ratio = lambda name, a, b, power: table[name, b]["exponent"] / table[name, a]["exponent"] / (b / a) ** power
check(f"from 4 to 12 local tests the exponent follows T^1.5 (ratio {ratio('local', 4, 12, 1.5):.2f}, within 10% of 1)", abs(ratio("local", 4, 12, 1.5) - 1) < 0.1)
check("from 8 to 32 signers the level follows T (ratios " + ", ".join(f"{ratio(n, 8, 32, 1):.2f}" for n, _ in FORMS) + ", within 10% of 1)",
      all(abs(ratio(n, 8, 32, 1) - 1) < 0.1 for n, _ in FORMS))
check(f"control: the powers swapped give {ratio('local', 4, 12, 1):.2f} and {ratio('all', 8, 32, 1.5):.2f} (not within 10%)",
      min(abs(ratio("local", 4, 12, 1) - 1), abs(ratio("all", 8, 32, 1.5) - 1)) > 0.1)
print("\nall checks pass" if not failed else "\nFAILED: " + "; ".join(failed))
sys.exit(1 if failed else 0)
