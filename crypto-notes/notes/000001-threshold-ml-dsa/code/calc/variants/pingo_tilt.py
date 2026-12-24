"""The tilted draw of proofs/pingo.md (Lemmas 7 to 11): the lack on each row, and the heavy draw against plain draws.

Run: python3 pingo_tilt.py   (under a minute)
"""
import json
from math import log2
from pathlib import Path

from mpmath import mp, mpf
from scipy.special import betaincinv

from _pingo import margin
from _shared_lack import *

ROWS = json.load(open(Path(__file__).absolute().parent / "_pingo_rows.json"))
F = {5: 2, 7: 3, 9: 4, 13: 6, 17: 8}
mp.prec = 200


def table(ratio, bits):  # rounded masses; the alias tables hold 47 bits
    w = [mpf(2)**(-mpf(j) * ratio / 256) for j in range(16)]
    n = [int(x / sum(w) * 2**bits + 0.5) for x in w]
    n[0] += 2**bits - sum(n)
    return [mpf(x) / 2**bits for x in n]


DIGITS, COARSE = ([a * b for a in table(16, bits) for b in table(1, bits)] for bits in (47, 40))
ripple = [x / 2 / ((1 - mpf(2)**(-mpf(1) / 256)) * mpf(2)**(-mpf(e) / 256)) - 1 for e, x in enumerate(DIGITS)]
print(f"1. The continued coin lies within 2^{log2(max(abs(x) for x in ripple)):.2f} of the geometric masses")
assert max(abs(x) for x in ripple) < EPS
coin = lambda e, digits=DIGITS: 2.0**-(e // 256 + 1) * np.array([float(x) for x in digits])[e % 256]
ends = lambda top: (ceil(top / STEP), ceil((top + WINDOW) / STEP))
last = lambda top: 256 * round((sum(ends(top)) / 2 + 4096 - 128) / 256)

print("2. Row | 2^72 (Z - 1); its part at small totals | the same with the level 0.01; 0.03 lower (control) | total beyond 7.3 nats | room to the last case")
means = []
for name, (b, top, n, *_) in ROWS.items():
    t, a = int(name.split()[1]), int(name.split()[3])
    sums = totals(a, min(F[t], a - 1), b, margin(b))
    means += [(u, d, top, n) for u, d in sums]
    z = lambda x: (1 + 1e-5) * 2.0**72 * max(high(u, x) + low(d, x, n) for u, d in sums)
    far = max(max(beyond(u, 7.3) + beyond(d, 7.3) for u, d in sums), 2.0**-900)
    (v0, v1), word = ends(top), last(top)
    room = min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP
    print(f"   {name} | {z(top):.3f}; {2.0**72 * max(low(d, top, n) for _, d in sums):.0e} | {z(top - 0.01):.3f}; {z(top - 0.03):.2f} | 2^{log2(far):.0f} or less | {room:.2f}")
    assert z(top) + a * 2.0**72 * CUT <= 0.28 < z(top - 0.03) and far < 2.0**-352 and room > 7.39
    assert n * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP and 0.04 < b < 0.17


def lack(total, turned, top, n, out, digits):
    """The continued coin plus a total, summed over K < 0 from the start of the window on and over K >= n below its end, each over its
    term in Z. 'out' moves both cuts outward."""
    (v0, v1), e, least = ends(top), np.arange(4096), -(turned[0] + len(turned[1]) - 1)
    early, late = np.convolve(total[1], coin(e - 4096, digits)), np.convolve(turned[1][::-1], coin(e + 256 * n, digits))
    return (early[total[0] - 4096 + np.arange(len(early)) >= v0 - out].sum() / high(total, top),
            late[least + 256 * n + np.arange(len(late)) < v1 + out].sum() / low(turned, top, n))


print("3. Lemma 9 (d). The mass of the lack over its term in Z: the largest distance from 1 in units of epsilon, for K < 0; for K >= n")
b, top, n = ROWS["stock 5 5 3"][:3]
(start, one), (v0, v1) = honest(b), ends(top)
x = start + np.arange(len(one))
most, least = (sign * (m + np.arange(0, len(p), 50)) for sign in (1, -1) for m, p in [add(*[cheater(b, margin(b), sign)] * 2)])
fixed = [((start + m, one), (-x[-1] - k, one[::-1]), top, n) for m, k in zip(most, least)]
for what, cases in (("all rows and counts of cheaters, in the mean", means), ("row stock 5 5 3, one honest score, two cheaters at fixed extremes", fixed)):
    for how, out, digits in ((what, 0, DIGITS), ("control, both cuts one step outward, the least excess", 1, DIGITS), ("control, tables of 40 bits", 0, COARSE)):
        off = (np.array([lack(*case, out, digits) for case in cases]) - 1) / EPS
        size = off.min(axis=0) if out else abs(off).max(axis=0)
        print(f"   {how}: " + "; ".join(f"{y:.1f}" if y < 1 else f"{y:.2g}" for y in size))
        assert all((size < 1) == (how == what))
print("   Point by point on the window less these extremes: the largest ratio of the continued mass to that of the true coin plus the lack")
e, true = np.arange(-4096, 8192), np.zeros(12288)
for k, chance in enumerate(np.bincount([n - (2**n - 1 - s).bit_length() for s in range(2**n)]) / 2**n):  # leading ones among n fair bits
    true[4096 + (256 * k if k < n else last(top)) + np.arange(256)] = chance * np.array(DIGITS, dtype=float)
whole, real, early, late = (np.convolve(one, y) for y in (coin(e), true, coin(e) * (e < 0), coin(e) * (e >= 256 * n)))
v = start - 4096 + np.arange(len(whole))
for how, lo, hi in (("the lack", 0, 0), ("control, the first cut one step inward", 1, 0), ("control, the second cut one step inward", 0, 1)):
    ratio = lambda first, end, on: (whole[on] / (real + early * (v >= first + lo) + late * (v < end - hi))[on]).max()
    worst = max(ratio(v0 - m, v1 - k, (v >= v0 - m) & (v < v1 - k)) for m in most for k in least)
    print(f"   {how}: {worst:.3g}")
    assert (worst < 1 + 1e-12) == (lo + hi == 0)

print("4. A heavy draw for two cheaters and one honest signer at a low level, against weighted plain draws: mean shell, cosine, total")
rng, v0, s, base = np.random.default_rng(1), ceil(0.3 / STEP), b * (1 + 2.0**-10), -b * b / 2 + margin(b)
(first, bad), weight = cheater(b, margin(b), 1), lambda y: np.expm1(np.maximum(y - v0, 0) * STEP)
m, count = first + np.arange(len(bad)), 4000000
shell, cos = rng.choice(16, (2, count), p=CHANCE), rng.standard_normal((2, count))
cos /= np.sqrt(cos**2 + rng.chisquare(256, (2, count)))
total = np.floor((base + s * ENDS[shell] * np.maximum(cos, 0)) / STEP).sum(axis=0) + rng.choice(x, count, p=one / one.sum())
w = weight(total)
plain = [(w * y).sum() / w.sum() for y in (shell[0], cos[0], total)]
rest = add((first, bad), (start, one))
tail = lambda c: np.where(c > 0, betainc(128, 0.5, np.clip(1 - c * c, 0, 1)) / 2, 1 - betainc(128, 0.5, np.clip(1 - c * c, 0, 1)) / 2)
pick = lambda p: rng.choice(len(p), p=p / p.sum())
outer, found = bad * np.array([(rest[1] * weight(k + rest[0] + np.arange(len(rest[1])))).sum() for k in m]), {True: [], False: []}
inner = {k: (one * weight(k + x)).sum() for k in range(2 * m[0], 2 * m[-1] + 1)}
for _ in range(20000):
    m1 = m[pick(outer)]
    m2 = m[pick(bad * np.array([inner[m1 + k] for k in m]))]
    score = x[pick(one * weight(m1 + m2 + x))]
    lo, hi = (np.full(16, -1.0) if m1 == first else (m1 * STEP - base) / s / ENDS), ((m1 + 1) * STEP - base) / s / ENDS
    l = pick(CHANCE * (tail(lo) - tail(hi)))
    u = rng.uniform(tail(hi)[l], tail(lo)[l])
    c = np.sqrt(1 - betaincinv(128, 0.5, 2 * min(u, 1 - u))) * (1 if u < 0.5 else -1)
    found[True].append((l, c, m1 + m2 + score))
    found[False].append((pick(np.array(CHANCE)), c, m1 + m2 + score))
for ok in found:
    got, err = np.mean(found[ok], axis=0), 5 * np.std(found[ok], axis=0) / 20000**0.5
    print(f"   {'heavy draw' if ok else 'control, shell not drawn given the score'}: {got[0]:.2f}, {got[1]:.3f}, {got[2]:.0f}; plain draws {plain[0]:.2f}, {plain[1]:.3f}, {plain[2]:.0f}")
    assert all(abs(got - plain) < err) == ok
print(f"   mass of the lack: {outer.sum():.5f} by convolution, {w.mean():.5f} by plain draws")
assert abs(outer.sum() / w.mean() - 1) < 0.02

print(f"5. A round of the loop stops with chance 2^-10 or more: 2^18 rounds fail with 2^{2**18 * log2(1 - 2.0**-10 * (1 - 1 / 8380417)**1536):.1f};"
      f" 65 heavy draws 2^{65 * log2(0.28 * np.e / 65):.1f}; scores beyond 30 B weigh 2^{float(mp.log(2 * 17 * mp.exp(33) * mp.ncdf(-(30 - 0.17 - STEP / 0.04)), 2)):.0f}")
