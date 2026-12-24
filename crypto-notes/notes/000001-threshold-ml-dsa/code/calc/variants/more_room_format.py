"""Numbers for ideas/walls/more-room.md: what each changed verifier accepts, and the price of its instances.

Run:  python3 more_room_format.py              checks the hint rule on all residues, and prints sizes, bounds, widths and prices
      python3 more_room_format.py --controls   gives each hint one more value and each bound one unit less, and draws responses
                                               5% wider under five hints less; each check must fail

Prices are core-SVP bits by the method of the round-3 specification (margins/_coresvp.py), which reads one bound for all coordinates.
"""
import sys
from importlib.util import module_from_spec, spec_from_file_location
from math import comb, erf, exp, log2, pi, sqrt
from pathlib import Path

import numpy as np

import _room as R
import _room_verify as V

spec = spec_from_file_location("coresvp", Path(__file__).parent.parent / "margins" / "_coresvp.py")
core = module_from_spec(spec)
spec.loader.exec_module(core)
CONTROLS = "--controls" in sys.argv
Q, failed, count = R.Q, [], 0


def check(name, holds):
    global count
    count += 1
    print("ok  " if holds else "FAIL", name)
    if not holds:
        failed.append(name)


print("The hint rule on all residues")
for f in (R.F1, R.F2A, R.F2, R.F3):
    values = f.L + 1 if CONTROLS else f.L
    far, out, named, back, same = 0, Q, f.m, True, True
    for start in range(0, Q, 1 << 17):
        v = np.arange(start, min(Q, start + (1 << 17)), dtype=np.int32)
        h = np.arange(values + 2, dtype=np.int32)[:, None]  # later values lie farther still, a whole cell for every two
        w1 = V.use_hint(h, v, f)
        gap = np.abs(V.F.centre(f.alpha * w1 - v))
        far, out = max(far, int(gap[:values].max())), min(out, int(gap[values:].min()))
        named = min(named, 1 + int((np.diff(np.sort(w1[:values], axis=0), axis=0) != 0).sum(axis=0).min()))
        back &= bool((V.make_hint(w1[:values], v, f) == h[:values]).all())
        if f is R.F1:
            r1, r0 = V.decompose(v, f)
            same &= bool((w1[1] == np.where(r0 > (1 if CONTROLS else 0), (r1 + 1) % 16, (r1 - 1) % 16)).all())
    print(f"  {f.name}: farthest centre named {far:,}, nearest centre not named {out:,}, centres named {named}", flush=True)
    check(f"{f.name}: moves at most {f.bu:,}, names {f.L} centres, reaches all within {f.bu - 2:,}, and MakeHint inverts it",
          far == f.bu and named == f.L and out == f.bu - 1 and back)
    if f is R.F1:
        check("with two values and 16 cells the rule is FIPS 204's", same)

price = lambda cols, bound: core.sis(1536, 256 * cols, log2(Q), bound, "linf", "classical")["lattice"]["bits"]
print("\nformat: key, signature | bound on z, on the move | forgery bound, price | strong bound, price | second width at 0.99, 0.97, 0.9")
rows = {}
for f in R.LADDER + [R.F220, R.Format("d = 10, bitmap, 12 cells", d=10, m=12), R.Format("d = 10, two bits, 24 cells", d=10, m=24, L=4),
                     R.Format("four bits, 128 cells", m=128, L=16), R.Format("all of t, 55 hints", d=0, omega=55),
                     R.Format("all of t, both responses to the bound", d=0, m=Q, L=2 * 724481 + 1, bz=724480)]:
    rows[f.name] = (f.key, f.sig, f.zeta, price(12, f.zeta), f.zeta2, price(11, f.zeta2), *[f.width(x, 2) for x in (0.99, 0.97, 0.9)])
    k, s, z, p, z2, p2, *w = rows[f.name]
    print(f"  {f.name:38s} {k} {s} | {f.bz:,} {f.bu:,} | {z:,} {p:.1f} | {z2:,} {p2:.1f} | " + " ".join(f"{x:,.0f}" for x in w))
less = 1 if CONTROLS else 0
check("all forgery bounds lie at or under 724,481", all(r[2] <= 724481 - less for r in rows.values()))
check("steps 0, 1, 2 and 4 and the short key with 55 hints keep the strong bound 1,048,184",
      all(f.zeta2 == 1048184 - less for f in (R.F0, R.F1, R.F2A, R.F2, R.F3A, R.F4)))
check("sizes 3,309, 3,440, 3,632, 3,824, 3,309, 3,824, 7,088 and 3,984",
      [f.sig for f in R.LADDER] == [3309, 3440 - less, 3632, 3824, 3309, 3824, 7088, 3984])


def drawn(limit, second, trials=2000):
    """The share of draws of w, c, t0 and a second response of this deviation on which a list of hints under this limit serves."""
    rng, good = np.random.default_rng(1), 0
    for _ in range(trials):
        t0, gap = rng.integers(-4095, 4097, (6, 256)), rng.normal(0, second, (6, 256))
        both = np.hstack([-t0, t0])
        for place, sign in zip(rng.choice(256, 49, replace=False), rng.choice((-1, 1), 49)):
            gap += sign * both[:, 256 - place:512 - place]
        far = np.abs(rng.integers(1 - R.F0.alpha // 2, R.F0.alpha // 2 + 1, (6, 256)) + gap)
        good += (far > R.F0.alpha // 2).sum() <= limit and far.max() <= R.F0.bu
    return good / trials


for f in (R.F0, R.F220):
    p = drawn(f.omega - 5 * less, f.width(0.9, 2) * (1 + 0.05 * less))
    check(f"at the model's width for 0.9 with {f.omega} hints, {f.width(0.9, 2):,.0f}, draws pass with {p:.3f}", abs(p - 0.9) < 0.02)
print(f"  first width at 0.97: {R.F0.width(0.97, 1):,.0f}, and {R.F5.width(0.97, 1):,.0f} at step 5")

print("\nThe reserve")
u = sqrt(20 / 3)
key = core.lwe(1280, log2(Q), [(u, 2816)], "classical")
primal, dual = key["primal"]["bits"], key["dual"]["bits"]
cubes = {b: price(12, b) for b in (524092, 724481)}
print(f"  MLWE {primal:.1f} (primal), {dual:.1f} (dual); cubes " + ", ".join(f"{b:,}: {p:.1f}" for b, p in cubes.items())
      + f"; 524,092 with c fixed: {price(11, 524092):.1f}")
check("the specification's 182, 186 and 176", (round(primal), round(cubes[724481]), round(price(11, 1048184))) == (182 + less, 186, 176))
lo, hi = 724481, 1200000
while hi - lo > 2000:
    mid = (lo + hi) // 2
    lo, hi = (mid, hi) if price(12, mid) >= primal else (lo, mid)
print(f"  the price of forgery meets the primal price of the key near a bound of {round(lo, -4):,}; the strong bound there costs {price(11, 2 * lo):.1f}")
check("wider bounds gain under a fifth before forgery is the cheaper problem", 1.1 < lo / 724481 < 1.2 - 0.1 * less)

print("\nNarrow keys on ML-DSA-87's verifier, at nonce widths 121,900 and 23,200 (steered, from more_room_local.py)")
rival = {}
for a, b in ((1.0, 0.663), (1.6, 0.5)):
    bits = min(x["bits"] for x in core.lwe(1792, log2(Q), [(a, 1792), (b, 2048)], "classical").values())
    rival[a] = sqrt(60 * (1792 * a * a / 121900 ** 2 + 2048 * b * b / (23200 - 3000 * less) ** 2))
    print(f"  widths ({a}, {b}): {bits:.0f} bits, b0 {rival[a]:.4f}")
check("their shifts are 0.0104 and 0.0087", (round(rival[1.0], 4), round(rival[1.6], 4)) == (0.0104, 0.0087))

print("\nThe standard's own test on low bits, on finer cells: " +
      ", ".join(f"{m} cells {(1 - 196 / ((Q - 1) / m / 2)) ** 1536:.3f}" for m in (16, 32, 64)))
print("Hints that 61 bytes can name with an ideal code:", max(w for w in range(300) if log2(sum(comb(1536, i) for i in range(w + 1))) <= 488))


def entropy(f, gap):
    """Bytes of an ideal code for the hints, at a normal gap of this deviation."""
    x = (np.arange(400) + 0.5) / 400 * f.alpha / 2  # distance of the verifier's value from its nearest centre
    cdf = lambda t: 0.5 * (1 + np.vectorize(erf)(t / gap / sqrt(2)))
    p = []
    for h in range(f.L):
        c = (h + 1) // 2 * f.alpha * (1 if h % 2 else -1) - x
        p.append((cdf(c + f.alpha / 2) - cdf(c - f.alpha / 2)).mean())
    return -sum(a * log2(a) for a in p if a > 0) * 192


print("Signatures under an ideal code, at widths that pass with 0.97:")
for f in (R.F1, R.F2A, R.F2, R.F3, R.F5):
    z = 160 * log2(f.width(0.97, 1) * sqrt(2 * pi * exp(1)))
    h = entropy(f, f.gap(f.width(0.97, 2)))
    print(f"  {f.name}: z {z:.0f} B, hints {h:.0f} B, in all {48 + z + h:.0f} B")
print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
