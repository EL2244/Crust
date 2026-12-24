"""Levers beside Pingo: stock keys, caps, helpers that work ahead, and several challenges for one nonce.

Run: python3 wider_check_levers.py              (under a minute)
     python3 wider_check_levers.py --controls   lengthens every shift by a tenth; each check of section 1 must then fail
Rounds count from the message on, with spare commitments ready for the repeats of failed sessions and blocks.
"""
from scipy.signal import fftconvolve
from scipy.stats import binom, gamma, hypergeom, norm

import _centred
import _shared_first as base
from _few import _fit, points
from _ramp_rows import ATTEMPTS
from _shared_first import *

STRETCH, failed = (1.1 if "--controls" in sys.argv else 1.0), []
show = lambda pts, rounds=(5, 8): "; ".join("-" if x is None else f"{x:.1f}" for x in (at_rounds(pts, r) for r in rounds))


def check(name, found, printed, within, word="printed"):
    ok = abs(found / printed - 1) <= within
    print("ok  " if ok else "FAIL", name, round(float(found), 3), word, printed)
    failed.extend([] if ok else [name])


def quick(signers, rests, f, active, variance, key, load=None, log_q=72, step=42, cut=1.0, flat=None, extra=0.0, sets=6, count=None, centred=False):
    """The fit of _shared_first.py for 2^log_q prepared attempts, with masks of step 2^(m + step). The chain follows a rule.
    rests: the key check covers all sets of 'active' among this many. extra: kB more for each attempt. sets: active sets in a pool (teams take turns by pool, so one)."""
    base.width = lambda *_: step
    rough, cheats, best = [], min(f, active - 1), None
    for first in range(95000, 140001, 2500):
        for second in range(19000, 28001, 250):
            if second**2 / active - ROUNDING > 2 * 1200**2:
                b, passes = pad(active, rests, variance * STRETCH**2, key, first, second, fit=flat, count=count)
                if passes > 0.3:
                    rough.append(((exp(9.4 * cut * sqrt(log_q / 72) * b * sqrt(active)) * 1.6 * (1.95 + extra) + 7.2) / passes**1.5, ceil(b * 1e4) / 1e4, passes))
    if centred:  # the measured pass, at three widths
        rows = _centred.pads(active, variance, key, lambda x: cap(x, 0.02 / (rests * comb(rests - 1, active - 1))), ROUNDING, 1.002, _fit.MARGIN)
        rough = [((exp(9.4 * b * sqrt(active)) * 1.6 * 1.95 + 7.2) / passes**1.5, ceil(b * 1e4) / 1e4, passes) for b, passes, *_ in rows if passes > 0.3]
    for _, b, passes in sorted(rough)[:2]:
        top = cut * ceil(level(active, cheats, b, MASS, budget=0.265 * 2.0**(72 - log_q)) * 100) / 100
        n = ceil((WINDOW + 2.1 * top) / log(2))
        pts = [(x[0], x[1] + extra * x[6], *x[2:]) for x in schedules(signers, f, active, top, passes, n, load, sets)]
        sent = at_rounds(pts, 5) or np.inf
        if best is None or sent < best["sent"]:
            best = dict(sent=sent, b=b, top=top, n=n, passes=passes, points=pts, attempts=exp(top) / -expm1(-WINDOW) / passes, used=other(pts, 5, 6))
    base.width = lambda *_: 42
    return best


def caps(spread, J, log_q=72, places=False):
    """The mean number of nonces for one pick among J independent normal totals: equal tails at all ranks. places: the caps, in deviations."""
    t = np.arange(0, 14, 0.002)
    tails = [binom.sf(i, J, norm.sf(t)) for i in range(J)]
    def at(log_p):
        k = [min(np.searchsorted(-x, -2.0**log_p), len(t) - 1) for x in tails]
        z = sum(exp(spread * t[j] - spread**2 / 2) for j in k)
        lost = sum((np.exp(spread * t[j:] - spread**2 / 2) * x[j:]).sum() * 0.002 * spread for j, x in zip(k, tails))
        return z, lost / z, t[k]
    log_p = brentq(lambda x: log2(at(x)[1]) + log_q - log2(0.265), -110, -2)
    return at(log_p)[2] if places else at(log_p)[0] / J


ramp = lambda a, n, f: 1.01 * rest(a, a, n, f, range(1, n - f) if a == f + 1 else [s for s in (2, 3) if s < n - a + 1])
print("1. The model beside printed rows (rows by the fit of _shared_first.py), and the count of caps beside the level of one challenge and beside samples")
R17 = quick(17, 25, 8, 17, 0.141, GAUSS)
check("17 of 25, 8 corrupt, kB", R17["sent"], 36.4, 0.02)
check("5 of 9 on the affine plane, kB", quick(5, 9, 2, 3, 7 / 3, STOCK, load=0.6)["sent"], 18.1, 0.02)
check("9 of 13 on a covering, kB", quick(9, 13, 4, 9, 0.668, STOCK)["sent"], 87.1, 0.03)
check("one challenge among 17 honest signers at B = 0.1, nonces by the caps and by the level", caps(STRETCH * 0.1 * sqrt(17), 1), round(exp(level(17, 0, 0.1, MASS)), 1), 0.02, "level")
top, ranks = np.exp(0.4 * caps(0.4, 4, 6, True) - 0.08), np.exp(STRETCH * 0.4 * -np.sort(-np.random.default_rng(1).normal(size=(10**6, 4))) - 0.08)
check("four challenges at a spread of 0.4, the mass lost over 2^6 nonces on 10^6 samples", 64 * np.maximum(ranks - top, 0).sum(1).mean() / top.sum(), 0.265, 0.03, "budget")
if STRETCH > 1:
    print(len(failed), "of 5 checks fail")
    sys.exit(len(failed) != 5)


print("\n2. Stock keys. Any T of N on a covering of m sets for each coefficient: m | variance | B | level | attempts | kB at 5; 8 rounds")
for t, n, f, m in ((9, 13, 4, 19), (13, 19, 6, 51), (13, 19, 6, 72), (17, 25, 8, 141)):  # the La Jolla tables: 51 <= C(19,12,6) <= 72, 141 <= C(25,16,8)
    g = n - t + 1
    v = m * g / n * sum(hypergeom.pmf(j, n - 1, t - 1, g - 1) / (j + 1)**2 for j in range(g))
    r = quick(t, n, f, t, v, STOCK)
    print(f"{t} of {n}, {f} corrupt | {m} | {v:.3f} | {r['b']:.4f} | {r['top']:.2f} | {r['attempts']:.0f} | {show(r['points'])}"
          f" | root of T' times the sum of variances {sqrt(t * t * v):.1f}, lower bound {sqrt(np.e) / 2 * (f + 1):.1f}", flush=True)
print("   f + 1 teams with one stock piece each, one member of each at work: parties | load | B | level | attempts | kB at 5; 8 rounds | received | centred row")
TEAMS = {}
for f, n, load in ((3, 8, 1 / 2), (4, 10, 1 / 2), (6, 14, 1 / 2), (6, 21, 1 / 3), (8, 18, 1 / 2), (8, 27, 1 / 3), (12, 26, 1 / 2)):
    t = 2 * f + 2 if load == 1 / 2 else min(n, 17)
    t = min(t, 18)
    r = TEAMS[f, n] = quick(max(t, 2 * f + 1), f + 1, f, f + 1, 1.0, STOCK, load=load, sets=1)
    c = quick(max(t, 2 * f + 1), f + 1, f, f + 1, 1.0, STOCK, load=load, sets=1, centred=True)["sent"]
    print(f"{f} corrupt | {n} | {load:.2f} | {r['b']:.4f} | {r['top']:.2f} | {r['attempts']:.1f} | {show(r['points'])} | {other(r['points'], 5, 3):.0f} | {c:.1f}", flush=True)
print("   2f + 1 parties as f - 1 pairs and a triangle, f + 2 pieces, load 2/3: one B for all; a B for each role | level | attempts | kB at 5; 8 rounds | received")
for f in (2, 3, 4, 6, 8, 12):
    for name, v in (("one B", 1.25), ("by role", (f + 1.5) / (f + 1))):
        r = quick(min(2 * f + 1, 25), f + 2, f, f + 1, v, STOCK, load=2 / 3, count=f + 5)
        print(f"{f + 1} of {2 * f + 1}, {name} | {r['top']:.2f} | {r['attempts']:.1f} | {show(r['points'])} | {other(r['points'], 5, 3):.0f}", flush=True)
print("   a Gaussian key that lifts to a stock one (deviation 6 for the hidden sum), 2f signers: root of T' times the sum of variances, in units; f + 1 stock pieces")
for f in (6, 8, 12, 16, 20, 24):
    print(f"{f} corrupt: {2 * sqrt(f) * 6:.0f}; {(f + 1) * sqrt(20 / 3):.0f}")

print("\n3. Fewer attempts in the proof: log2 of prepared attempts | step of masks | level | attempts | kB at 5; 8 rounds")
for name, row in (("17 of 25, 8 corrupt", (17, 25, 8, 17, 0.141, GAUSS)), ("7 of 10, 3 corrupt, 4 at work", (7, 10, 3, 4, 1.892, GAUSS)), ("9 pairs, stock", (18, 9, 8, 9, 1.0, STOCK, 0.5))):
    for log_q in (72, 44, 38, 28):
        step = 42 - (72 - log_q) // 2
        r = quick(*row, log_q=log_q, step=step, sets=1)
        print(f"{name} | {log_q} | {step} | {r['top']:.2f} | {r['attempts']:.1f} | {show(r['points'])}", flush=True)

for log_q in (64, 36, 30, 20):  # the slope of nine honest tests is 4.7 at 2^64 responses and 3.1 at 2^24 (capped_joint.out)
    slope = 4.7 - (8 - sqrt(log_q)) * 1.6 / (8 - sqrt(24))
    c = 1 / (ATTEMPTS[17] * 0.8092**17)
    print(f"Rime on a ramp, 17 of 25, at the same widths | 2^{log_q} responses | slope {slope:.2f} | {show(points(0.8092**(17 * slope / 4.7), c, 2.112, RESPONSE, 0.18))}")

print("\n4. Helpers that work only ahead: forms that lose (helpers_ahead_costs.py prices the forms that hold)")
def flat_cap(load, tail):
    """The quantile of the weighted power of a rest at one root, over its mean."""
    x = np.arange(0, 8, 0.001)
    d = fftconvolve(gamma.pdf(x, 5, scale=load / 5), gamma.pdf(x, 6, scale=(1 - load) / 6))[:len(x)] * 1e-6
    return x[np.searchsorted(-np.cumsum(d[::-1])[::-1], -tail)]
for f in (2, 4):
    t, n = f + 1, 2 * f + 1
    v = ramp(t, n, f)
    r = quick(n, n, f, t, v, GAUSS, load=1.0, sets=1)
    free = r["sent"] - 1.05 * 3.2
    top = flat_cap(0.35, 0.02 / (128 * n * comb(n - 1, t - 1)))
    q = quick(n, n, f, t, v, GAUSS, load=1.0, sets=1, flat=[top], extra=3.0 + 2.2 + 2.6)
    print(f"{t} of {n}, each attempt checked ahead, 256 more entries, MACs of 32; 10 B a value, pad free: {free + r['used'] * (5.2 + 8.2):.0f}; {free + r['used'] * (5.2 + 2.6):.0f} kB;"
          f" with a flat public kappa (cap {top:.2f}): {q['attempts']:.1f} attempts, {q['sent'] - 3.4:.0f} kB", flush=True)
r = quick(17, 25, 8, 25, 1.01 / 13, GAUSS, load=1.0, sets=1)
top = level(25, 12, r["b"], MASS)
used = r["used"] * exp(top - r["top"])
print(f"13 of 25, all 25 draw nonces and hand them on: level {top:.2f}, {used:.0f} attempts used")
for name, proof in (("keys of seven", 2), ("keys of five", 3)):
    each = CELLS + 0.15 + 3.2 + proof * (323 + 256) * 0.010 + 2.6
    fl = flat_cap(0.35, 0.02 / (128 * 25))
    q = quick(17, 25, 8, 25, 1.01 / 13, GAUSS, load=1.0, sets=1, flat=[fl], extra=each - CELLS)
    print(f"   {name}: {each:.1f} kB an attempt, {used * each:.0f} kB with the pad free; flat kappa (cap {fl:.2f}) {q['used'] * exp(level(25, 12, q['b'], MASS) - q['top']) * each:.0f} kB", flush=True)

print("\n5. A hidden pick among J challenges on the engine of bits: J | nonces | kB at 8; 10; 12 rounds, beside one challenge | the same with no allowances | B for a challenge; kB more for a proof, with its keys")
def pick(r, signers, f, active, J, load, and_bits=1.0, entry=None, allow=1):
    """Five rounds to the verdict in place of two. The totals take the spread at which one challenge returns the row's level. Three allowances are rough, and allow = 0
    drops them: B grows by 1.5% for each doubling of J, the format passes 1.5% less often, and 4% of tuples fail."""
    share, grow = load or active / signers, allow * log2(J)
    spread = brentq(lambda x: log(caps(x, 1)) - r["top"], 0.1, 1)
    number = caps(spread * (1 + 0.015 * grow), J) / (1 - 0.04 * allow)
    ands = J * (12 * active + 12 + 33 + 12) + 2**min(J, 4) * ceil(J / 4)**2 + 60
    more = (ands * and_bits + J * 8) / 8000 + share * (J - 1) * 0.002
    entries = J * (J + 1) // 2 * 7 + (J - 1) * (7 + 14 + 1)
    longer = share * entries * (entry or 0.0085) + 0.032 * (f + 1)
    out = []
    for K in map(int, np.unique(np.geomspace(1, 5 * number + 4, 40).astype(int))):
        up, *_ = prices(signers, f, active, r["n"], K, load, 1)
        for blocks, want in ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3)):
            out.append(session(blocks, 1 - (1 - 1 / number)**K, r["passes"] * (1 - 0.015 * grow), K * (up[0] + more) + up[2], up[1] + longer, 0, 5, 2, want))
    return number, out, 1e3 * more / J, share * entries * (entry or 0.0085), longer
for name, r, t, f, a, load in (("17 of 25, 8 corrupt", R17, 17, 8, 17, None), ("7 pairs, stock", TEAMS[6, 14], 14, 6, 7, 0.5), ("9 pairs, stock", TEAMS[8, 18], 18, 8, 9, 0.5),
                               ("9 of 13 on a covering", quick(9, 13, 4, 9, 0.668, STOCK), 9, 4, 9, None)):
    print(f"{name}: level {r['top']:.2f}; one challenge {show(r['points'], (5, 8, 10, 12))} at 5; 8; 10; 12 rounds")
    for J in (2, 4, 8, 16):
        number, pts, each, proof, keyed = pick(r, t, f, a, J, load)
        free = pick(r, t, f, a, J, load, allow=0)
        print(f"   {J} | {number:.1f} for {exp(r['top']):.1f} | {show(pts, (8, 10, 12))} | {free[0]:.1f}; {show(free[1], (8, 10, 12))} | {each:.0f}; {proof:.2f}, {keyed:.2f}", flush=True)
sys.exit(bool(failed))
