"""Rows, conditions, losses and prices of Pingo for 2^44 attempts of each party.

Run: python3 sized_pingo_rows.py            (under a minute)
     python3 sized_pingo_rows.py --rows     also writes _sized_pingo_rows.json, which the toy reads
"""
import json
import sys
from functools import reduce
from math import ceil, comb, exp, expm1, log, log2
from pathlib import Path

import numpy as np

import _pingo as model
from _adaptive import F, NEW, OLD, ROWS
from _pingo import at_rounds, other, schedules
from _shared_lack import STEP, WINDOW, add, beyond, cheater, honest
from _sized_pingo import EACH, J, NARROW, WIDE, cases, count, lack, least, loss, sized

PLAIN, POOL = model.prices, model.pool_bytes
PROOF, LATE, LOAD = 305, 310, {"planes 5 5 3": 2 / 3, "planes 5 7 3": 3 / 5, "planes 5 9 3": 3 / 5}
PRINTED = [9.5, 10.0, 14.1, 10.2, 13.7, 16.6, 17.7, 19.4, 26.1, 35.7, 16.4, 13.0, 13.7, 17.9, 39.5, 81.9]


def gates(signers, f, active, n, K, load=None):  # the bytes of the default form, as in shared_late_costs.py
    up, down, few = PLAIN(signers, f, active, n, K, load)
    share = load or active / signers
    toward = share * (active - 1) + (1 - share) * active
    return ([up[0], up[1] + 0.032 * toward, up[2] + 0.032 * (toward - (1 - share) * (f + 1))],
            [down[0], down[1] + share * 0.032 + (1 - share) * 0.004, down[2] + share * 0.032], few)


def echo(signers, *a, **k):
    up, down, rounds = POOL(signers, *a, **k)
    return up + 32 * (signers - 1), down + 32, rounds + 1


def points(name, top, n, step=WIDE, default=False):
    t, _, a = map(int, name.split()[1:])
    model.ENTRIES, model.prices, model.pool_bytes = (NEW, gates, echo) if default else (OLD, PLAIN, POOL)
    with sized(72, step):
        return schedules(t, F[t], a, top, passes(name), n, LOAD.get(name))


passes = lambda name: model.HINTS(ROWS[name][4]) * model.z_rate(model.PS, ROWS[name][3]) - model._fit.MARGIN
both = lambda p: (at_rounds(p, 5), other(p, 5, 3))
kappa = lambda b: (b * 2**14 / STEP / 7)**2 / 4.0**14
proofs = lambda t, n, a, each: min(n * 2.0**each, a * 2.0**count(n, t, F[t], each))  # proofs made, at most


def bits_lost(name, top, chain, step, each=EACH, falls=True, level=192):
    kind, (t, n, a), b = name.split()[0], map(int, name.split()[1:]), ROWS[name][0]
    q = count(n, t, F[t], each)
    c0 = 0.51 * J * proofs(t, n, a, each) * ((LATE if falls else PROOF) + kappa(b)) / 4.0**step
    edge = max(2.0**-9, 2 * proofs(t, n, a, each) * (327 + 128) * 2.0**(-2 * step - 0.9))
    return loss(c0, lack(SUMS[name, falls], top, chain, q), a, F[t], q, 1 + 2.0**-13.9 if kind == "ramp" else 1, uses=(1 + F[t]) * 2.0**q, edge=edge, level=level)


def conditions(name, top, chain):
    """Lemma 9 (c), Game 7 and Theorem C at this level and chain."""
    v0, v1 = ceil(top / STEP), ceil((top + WINDOW) / STEP)
    word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
    far = max(beyond(u, 7.3) + beyond(d, 7.3) for u, d in SUMS[name, True])
    return (min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP > 7.39 and chain * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP
            and far < 2.0**-352 and chain <= 21 and word < 8192)


SUMS = {(k, falls): cases(int(k.split()[3]), F[int(k.split()[1])], v[0], falls) for k, v in ROWS.items() for falls in (False, True)}
print("1. Control: at 2^72 attempts the rule returns level and chain of each printed row, and the model its bytes at five rounds")
for (name, row), printed in zip(ROWS.items(), PRINTED):
    assert list(least(SUMS[name, False], 72)[:2]) == row[1:3] and abs(both(points(name, *row[1:3]))[0] - printed) < 0.06, name
print("   all 16 rows; seen to fail: at 2^70 the rule returns", sum(list(least(SUMS[k, False], 70)[:2]) == v[1:3] for k, v in ROWS.items()), "of them")

print("2. Row | log2 Q | level, chain | Q (Z - 1); Q (Z' - 1); 0.03 lower (control) | level, chain under copies; N Q* (Z - 1) | bits lost: static; under falls;"
      " the same on narrow masks | under copies")
found, first = {}, []
for number, (name, row) in enumerate(ROWS.items(), 1):
    t, n, a = map(int, name.split()[1:])
    q, wide = count(n, t, F[t]), count(n, t, F[t], copies=True)
    top, chain, z = least(SUMS[name, True], q)
    up, long_, z2 = least(SUMS[name, False], wide)
    long_ = max(long_, chain)
    found[name] = [row[0], top, chain, up, long_, row[3], row[4]]
    c0 = 0.51 * J * (2.0**64 * a * LATE + 2.0**62 * (6 if name in LOAD else 1 if a == t else a) * t * kappa(row[0])) / 4.0**WIDE
    copied = lambda level, links: loss(c0, lack(SUMS[name, False], level, links, wide), a, F[t], wide, 1 + 2.0**-13.9, blocks=2.0**64)
    copies = copied(up, long_)
    first.append(copied(top, chain))
    four = [bits_lost(name, top, chain, s, falls=x) for s in (WIDE, NARROW) for x in (False, True)]
    print(f"   {number} {name} | {q:.2f} | {top:.2f}, {chain} | {lack(SUMS[name, False], top, chain, q):.3f}; {z:.3f}; {lack(SUMS[name, True], top - 0.03, chain, q):.2f}"
          f" | {up:.2f}, {long_}; {lack(SUMS[name, False], up, long_, wide):.3f} | " + "; ".join(f"{x:.2f}" for x in four) + f" | {copies:.2f}")
    assert z + a * 2.0**(q - 86) <= 0.28 < lack(SUMS[name, True], top - 0.03, chain, q) and conditions(name, top, chain) and conditions(name, up, long_)
    assert up >= top and lack(SUMS[name, False], up, long_, wide) <= 0.28 and lack(SUMS[name, True], up, long_, q) <= 0.28 and max(four) < 0.62
print("   each row meets the window, the last case, the tail at 7.3 nats and the range of the chain; seen to fail: a chain of 22,", conditions("ramp 5 5 3", 0.9, 22),
      "; a level of 9,", conditions("ramp 5 5 3", 9, 21))

print("3. Row | attempts | kB sent at 4.5; 5; 6; 8 rounds | at five rounds: received, attempts used, log2 signatures in 2^44 attempts, share of the printed bytes saved"
      " | narrow masks: sent; received | default form: printed row, this level, the level under copies, this level on narrow masks")
for name, (b, top, chain, up, long_, *_) in found.items():
    p, old = points(name, top, chain), both(points(name, *ROWS[name][1:3]))
    show = lambda x: f"{x[0]:.1f}; {x[1]:.1f}"
    used = other(p, 5, 6)
    print(f"   {name} | {exp(top) / -expm1(-WINDOW) / passes(name):.1f} | " + "; ".join(f"{at_rounds(p, r):.1f}" for r in (4.5, 5, 6, 8))
          + f" | {both(p)[1]:.1f}, {used:.1f}, {EACH - log2(used):.1f}, {100 * (1 - both(p)[0] / old[0]):.0f}%; {100 * (1 - both(p)[1] / old[1]):.0f}%"
          f" | {show(both(points(name, top, chain, NARROW)))} | {show(both(points(name, *ROWS[name][1:3], WIDE, True)))}, {show(both(points(name, top, chain, WIDE, True)))},"
          f" {show(both(points(name, up, long_, WIDE, True)))}, {show(both(points(name, top, chain, NARROW, True)))}", flush=True)
rise = {name: 100 * (at_rounds(points(name, up, long_, WIDE, True), 5) / at_rounds(points(name, top, chain, WIDE, True), 5) - 1) for name, (b, top, chain, up, long_, *_) in found.items()}
print("   the level under copies adds to the bytes sent in the default form: " + "; ".join(
    f"{min(x):.2f} to {max(x):.2f}% on {what}" for what, x in (("ramp rows", [v for k, v in rise.items() if "ramp" in k]), ("the other rows", [v for k, v in rise.items() if "ramp" not in k]))))

print("4. Lemma 3 at the step 2^(m + w): w | mass of the majorant near the ends | excess over 1/2 | kept pieces times their term, at most | a value does not fit, per proof"
      " | a foreign leaf is short | bytes of entries in a proof, T = 5 and 17")
peak = comb(32, 16) / 2.0**32
for w in (WIDE, NARROW, 24):
    ends = 2.0**-32 * (2.0**(15 - w) + 2.0**(4 - w) + 2.0**(1 - w))**2
    excess = 0.5 * exp(2.0**12 * 31 * 2.0**(4 - w)) * (1 + 2.0**-20 + 961 * 2.0**(4 - w) / J) + 2.0**-32 * log(2.0**(w - 15)) * exp(2.01) / J - 0.5
    kept = max(2 * proofs(*map(int, k.split()[1:]), EACH) * 455 * 2 * ends for k in ROWS)
    miss = max(log2(2 * 311) + max(-(2.0**(model.bits(m, t, f, w) - 1) - 2.0**(m + 4) - comb(t - 1, f) / 2)**2 / (2 * (8 + 1 / 6) * comb(t - 1, f) * 4.0**(m + w)) / log(2)
                                   for m in (0, 9, 63)) for t, f in F.items())
    model.ENTRIES = OLD
    with sized(72, w):
        sizes = [model.proof_bytes(t, F[t], t)[0] for t in (5, 17)]
    print(f"   {w} | 2^{log2(ends):.3f} | {excess:.1e} | 2^{log2(kept):.1f} | 2^{miss:.1f} | 2^{48.7 + 257 * log2(16401 * peak / 2.0**(9 + w)):.0f} | {sizes[0]}, {sizes[1]}"
          + (" (control, seen to fail)" if w == 24 else ""))
    assert (ends < 2.0**(-2 * w - 1.99) and excess < 0.001 and kept < 2.0**-9 and miss < -51) == (w != 24)

most = lambda g: max(g(*map(int, k.split()[1:]), v[0]) for k, v in ROWS.items())
free = lambda t, n, a, b: 2.0**-219 + 2.0**count(n, t, F[t]) * ((2 * a + F[t]) * 2.0**-159 + 2.0**-226 + F[t] * 2.0**-169.9 + 2.0**-350 + 2.0**-368) + 2.0**-417
print(f"   c0 on narrow masks is at most 2^{log2(most(lambda t, n, a, b: 0.51 * J * proofs(t, n, a, EACH) * (LATE + kappa(b)) / 4.0**NARROW)):.2f}, the term for kept pieces"
      f" 2^{log2(most(lambda t, n, a, b: 910 * proofs(t, n, a, EACH))) - 68.9:.2f}, the terms that read no call 2^{log2(most(free)):.1f}, 65 heavy draws 2^{65 * log2(0.28 * np.e / 65):.1f}")

name = "ramp 17 25 17"
print("   17 of 25 at the steps 43, 36 and 34: kB sent; received; bits lost under falls: " + ", ".join(
    "{:.1f}; {:.1f}; {:.3f}".format(*both(points(name, *found[name][1:3], w)), bits_lost(name, *found[name][1:3], w)) for w in (WIDE, 36, NARROW)))

print("5. Past the count: bits lost at 2^44, 2^45, 2^46, 2^48, 2^50 and 2^52 attempts of each party, under falls | the counts up to which 0.77, 0.70 and 192 bits are not lost")
LISTED = list(ROWS)
for name in LISTED:
    for step in (WIDE, NARROW):
        at = lambda each: bits_lost(name, *found[name][1:3], step, each)
        reach = lambda x: next(e / 10 for e in range(400, 600) if at(e / 10) > x) - 0.1
        print(f"   {name}, step {step}: " + ", ".join(f"{at(e):.1f}" for e in (44, 45, 46, 48, 50, 52)) + f" | 2^{reach(0.77):.1f}, 2^{reach(0.70):.1f}, 2^{reach(192):.1f}")
mean = lambda each: max(lack(SUMS[k, True], *v[1:3], count(*map(int, k.split()[2:0:-1]), F[int(k.split()[1])], each)) for k, v in found.items() if k in LISTED)
print("   heavy draws: mean and the least number whose excess has chance under 2^-200: " + ", ".join(
    f"2^{e}: {mean(e):.2g}, {next(n for n in range(8, 9999) if n > mean(e) and n * log2(mean(e) * np.e / n) < -200)}" for e in (44, 46, 48, 50, 52)))

print(f"   under copies the first pairs lose {min(first):.2f} to {max(first):.2f} bits at 2^44; counts of tries that show add {2.0**(80 - 81.6) / log(2):.2f} bit at the cap on latents")

print("6. Other counts, at the printed widths, fitted and not checked further: kB sent; received at five rounds for 2^44 over all parties, and 2^44, 2^54, 2^64 of each party")
for name in ("ramp 5 7 3", "ramp 7 10 4", "ramp 13 19 13", "ramp 17 25 17", "cover 9 13 9"):
    t, n, a = map(int, name.split()[1:])
    row = [both(points(name, *least(SUMS[name, True], q)[:2])) for q in [44] + [count(n, t, F[t], e) for e in (44, 54, 64)]]
    print(f"   {name}: " + ", ".join(f"{x:.1f}; {y:.1f}" for x, y in row))

print("   with widths chosen again on a grid of 2,500 and 250, at the slope of the row (estimated): kB sent")
for name in ("ramp 7 10 4", "ramp 13 19 13", "ramp 17 25 17"):
    (t, n, a), (b, top, chain, *_) = map(int, name.split()[1:]), found[name]
    v = 1.01 * model.rest(a, a, n, F[t], range(1, n - F[t]) if a == F[t] + 1 else (2, 3))
    model.ENTRIES, model.prices, model.pool_bytes = OLD, PLAIN, POOL
    grid = [model.pad(a, n, v, model.GAUSS, ROWS[name][3] + x, ROWS[name][4] + y) for x in (-5000, -2500, 0, 2500) for y in (-1000, -750, -500, -250, 0, 250)]
    print(f"   {name}: {min(at_rounds(schedules(t, F[t], a, top * c / b, p, chain), 5) for c, p in grid):.1f}")

print("7. For 2^44 attempts a party sends for the coins: T, active | PB sent; days at 1 Gbit/s")
for name in ("ramp 5 7 3", "ramp 7 10 4", "ramp 9 13 7", "ramp 13 19 13", "ramp 17 25 17"):
    (t, _, a), chain = map(int, name.split()[1:]), found[name][2]
    coin = model.coin_bits(a, chain) / 8
    print(f"   {t}, {a} | {coin * 2**44 / 1e15:.2f}; {coin * 8 * 2**44 / 1e9 / 86400:.0f}")



def search(name, top):
    """log2 of the attempts after which releases, called where the cheaters' best total is high, lean enough to give the second part of the honest rest within 0.15."""
    (t, _, a), b = map(int, name.split()[1:]), ROWS[name][0]
    f = min(F[t], a - 1)
    power = lambda x, k: reduce(add, [x] * k)
    (start, mass), (low_, bad) = power(honest(b), a - f), power(cheater(b, model.margin(b), 1), f)
    n = start + np.arange(len(mass))
    w = mass * np.exp(STEP * n)
    centre, upto = (w * n).sum() / w.sum(), np.cumsum(w)
    lean = np.where(n > centre, np.append(np.cumsum((w * (n - centre))[::-1])[::-1][1:], 0), -np.cumsum(w * (n - centre))) / np.maximum(upto, 1e-300) * STEP / ((a - f) * b * b)
    reach = np.append(np.cumsum(bad[::-1])[::-1], 0)[np.clip(ceil(top / STEP) - n - low_, 0, len(bad))]
    return log2(44 * ROWS[name][4]**2 * (a - f) / a / 49 / ((1 - 2**(-1 / 256)) * 2.0**(-n / 256) * upto * lean**2 * reach).sum())


print("8. The search among tosses for top scores (estimated): log2 attempts on the base's pairs (control, as in pingo_toss_search.py), the first pairs and the second")
spans = [[search(k, (ROWS[k][1], found[k][1], found[k][3])[j]) for k in LISTED] for j in range(3)]
print("   " + "; ".join(f"{min(x):.0f} to {max(x):.0f}" for x in spans) + f"; at 7 of 10 and 17 of 25 on the first pairs {spans[1][4]:.0f} and {spans[1][9]:.0f}")
assert 100 < min(spans[0]) and max(spans[0]) < 130 and max(spans[1]) < 90

stored = Path(__file__).absolute().parent / "_sized_pingo_rows.json"
if "--rows" in sys.argv:
    stored.write_text(json.dumps(found))
assert found == json.loads(stored.read_text())
