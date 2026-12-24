"""The terms of the theorem in proofs/pingo.md: masks, the loss and the statistical terms. The widths of masks also serve ideas/test-hidden/pingo.md.

Run: python3 pingo_terms.py   (under a minute)
"""
import json
from fractions import Fraction

from _pingo import *

ROWS = {k: v for k, v in json.load(open(Path(__file__).absolute().parent / "_pingo_rows.json")).items()}
F = {5: 2, 7: 3, 9: 4, 13: 6, 17: 8}

print("1. A mask piece: 32 fair bits times the step W, plus two uniform values below W")
mass = [Fraction(comb(32, g), 2**32) for g in range(33)]
J, EDGE = sum(float(b - a) * log(b / a) for a, b in zip(mass, mass[1:])), 2.0**-32 * (2.0**-28 + 2.0**-39 + 2.0**-42)**2
ends = 2 * 2.0**-32 * log(2.0**28) * exp(2.01) / 2
print(f"   J = 1 / {1 / J:.3f}; the deviation is {sqrt(8 + 1 / 6):.3f} W; the majorant near the ends has mass 2^{log2(EDGE):.3f}; the end cells add 2^{log2(ends / J):.1f} of J")
assert 0.5001 + ends / J < 0.501 and EDGE < 2.0**-87.99
W, alpha = 2**18, 16.0  # exact masses at a small step, with the zone at the ends in the same proportion to alpha D: 2^11 D at alpha = 2^12
tri = np.concatenate([np.arange(1, W + 1), np.arange(W - 1, 0, -1)]) / W**2
p = np.zeros(36 * W)
for g, m in enumerate(mass):
    p[(g + 1) * W:(g + 3) * W - 1] += float(m) * tri
low_, high_ = W - 1, 35 * W - 1  # the two ends, where p is zero
for D in (1, 4):
    zone, shifted = int(alpha * D / 2), np.roll(p, D)
    q = p.copy()
    q[low_ - D:low_ + zone], q[high_ - zone + 1:high_ + D + 1] = p[low_:low_ + zone + D], p[high_ - zone + 1 - D:high_ + 1]
    q /= q.sum()
    on = shifted > 0
    cost = log((shifted[on] * (shifted[on] / q[on])**(alpha - 1)).sum()) / (alpha**2 * J * D * D / W**2)
    flat = np.repeat(np.array([float(m) for m in mass]), W) / W  # control: one uniform value leaves steps, and the cost grows as W / D
    steps = ((flat[:-D] - flat[D:])**2 / flat[D:]).sum() / (J * D * D / W**2)
    print(f"   W = 2^18, order 16, D = {D}: the moment costs {cost:.3f} alpha^2 J D^2 / W^2; controls: against p itself the shift has mass"
          f" {shifted[p == 0].sum() > 0} off the support; one uniform value costs {steps:.0f} J D^2 / W^2")
    assert cost < 0.51 and shifted[p == 0].sum() > 0 and steps > 1000

# The bound on the sum of D^2 / 4^m over each class of entries of an honest proof (proofs/pingo-fixed.md)
SQUARES = dict(direction=(NORM + 8)**2 / 4.0**9, rank=1, wrap=1, shell=1, radius=1.01, pad=1, product=0.97, gap_and_root=5.88, parity=13, carry=1,
               norm_squares=4, rank_root=3, rank_squares=3.47, radius_squares=4.41, pad_squares=1.97, gap_second=2.43, gap_rest=2.43)
PROOF, COUNT = sum(SQUARES.values()), sum(n for _, n in ENTRIES.values())
HALVED = PROOF / 2 + sum(n / 2 / 4.0**m for m, n in ENTRIES.values())
FIXED, KEYS, EPS, QS, QP, QA = 2.0**-81.6, 2.0**-66, 2.0**-42.7, 2.0**64, 2.0**62, 2.0**72


def loss(c0, z, a, f, eta, masks=True, level=192, edge=2.0**-9):
    """Bits lost at an advantage of 2^-level: the theorem with all statistical terms at zero, at the best two orders."""
    sampler = QA * a * FIXED + KEYS + QS * (a * a - a + f + 1) * 1280 * 2.0**-105.1
    inner = lambda x: z + a * QA * CUT + (2 * a + 2) * QA * 2.0**-109 + 0.51 * QS * x * EPS**2 + (1 - 1 / x) * (log(eta) - level * log(2))
    core = sampler + (1 - 2.0**-14) * min(inner(x) for x in np.geomspace(2, 2**28, 3000))
    return (min(x * c0 + edge + (1 - 1 / x) * core for x in np.geomspace(2, 2**12, 3000)) if masks else core) / log(2) + level, sampler


print(f"2. A proof has {COUNT} entries; the sum of D^2 / 4^m is at most {PROOF:.1f}, and {HALVED:.1f} on two pieces")
print("   Row | log2 c0 | pieces | bits lost: tilt and cut; masks; samplers; all | half the nonce variance over the smoothing bound")
worst = []
for name, (b, top, n, first, second) in ROWS.items():
    kind, t, a = name.split()[0], int(name.split()[1]), int(name.split()[3])
    f, sets, kappa = F[t], (6 if kind == "planes" else 1 if a == t else a), (b * 2**14 / STEP / 7)**2 / 4.0**KAPPA[0]
    block, pool = max(min(a, t - f) * PROOF, a * HALVED), sets * max((t - f) * kappa, t * (kappa / 2 + 64 / 4.0**14))
    c0, pieces = 0.51 * J * (QS * block + QP * pool) / 4.0**43, 2 * (QS * a * COUNT + QP * t * sets * 128)
    z, eta = exact(a, min(f, a - 1), b)[2], 1 + 2.0**-14 if kind == "ramp" else 1
    (all_, sampler), room = loss(c0, z, a, f, eta), min(first**2 / a / 64, (second**2 / a - ROUNDING) / 2) / 1183**2
    worst.append(all_)
    print(f"   {name} | {log2(c0):.1f} | 2^{log2(pieces):.1f} | {(z + a * QA * CUT) / log(2):.2f}; {all_ - loss(c0, z, a, f, eta, False)[0]:.2f};"
          f" {sampler / log(2) + 192 / 2**14:.3f}; {all_:.2f} | {room:.1f}")
    assert 2 * pieces * EDGE < 2.0**-9 and room > 1 and b * 2**14 / STEP / 7 < 2**18 and exact(a, min(f, a - 1), b)[:2] == (top, n)
print(f"   the loss runs from {min(worst):.2f} to {max(worst):.2f} bit; tables and their power alone {loss(0, 0, 0, 0, 1, False)[0] - 192 / 2**14:.3f};"
      f" control, masks a sixteenth as wide: {loss(256 * c0, z, a, f, eta)[0]:.1f} bits")
assert max(worst) < 0.75 < 2 < loss(256 * c0, z, a, f, eta)[0]

print("   a masked entry does not fit, per proof: " + ", ".join(f"T = {t}: 2^{log2(2 * COUNT) - 4.0**(bits(9, t, f, 43) - 1 - 52) / (2 * (8 + 1 / 6) * comb(t - 1, f)) / log(2):.0f}" for t, f in F.items()))
print(f"   for an entry of size m, log2 of the deviation over 2^m: one piece {43 + log2(8 + 1 / 6) / 2:.1f}; the whole mask " + ", ".join(f"T = {t}: {43 + log2((8 + 1 / 6) * comb(t - 1, f)) / 2:.1f}" for t, f in F.items()))
print(f"   a coefficient of the direction has m = {ENTRIES['direction'][0]} and a root mean square of {NORM / sqrt(257):.0f}; its bits under the mask: " + ", ".join(f"T = {t}: {bits(ENTRIES['direction'][0], t, f, 43)}" for t, f in F.items()))
print("3. Statistical terms at 17 signers")
calls = 2.0**-253 + 2 * 2.0**-254 + 2 * 2.0**-256 + 2 * 2.0**-384 + 2.0**-429
field_ = 17 * 2.0**-245 + 2 * (17 * 9 + 2 * 9) * 19 * 2.0**-255
fixed = 2.0**-219 + QS * 17 * 2.0**-159 + QS * 2.0**-240 + QA * 8 * 2.0**-169.9 + QA * 2.0**-350 + QA * 2.0**-368 + 2.0**-417
print(f"   per call, Game 4: 2^{log2(calls):.2f}; with Games 2 and 3 and the key: 2^{log2(calls + 2.0**-255 + 2.0**-252 + 3 * 2.0**-256):.2f};"
      f" field values per block 2^{log2(field_):.2f}; terms free of calls 2^{log2(fixed):.1f}; fresh inputs 2^{82 + 1536 * log2(65 * 8185 / 8380416):.0f}")
assert calls < 2.0**-251.8 and field_ < 2.0**-240 and fixed < 2.0**-90.5

print("4. Views left out of the pads: a sum over f + 1 views must vanish modulo P, a generalized birthday search")
print("   " + ", ".join(f"f = {f}: 2^{255 / (1 + int(log2(f + 1))) + int(log2(f + 1)):.0f}" for f in (2, 3, 4, 6, 8)))
print("5. Bits of the sum of all terms of each equation, for any entries that have their lengths: T | R1, R2, R3, R4, R5 and R6, R7, R8, R9, R10")
for t, f in list(F.items()) + [(21, 10)]:
    e = lambda m: 2.0**(bits(m, t, f, 43) - 1) + 17 * comb(t - 1, f) * 2.0**(m + 43) + 2.0**32
    k, rank = max(49 * e(14), e(19)), e(31) + 2.0**32 * (1 + e(0))
    sides = [1031 * e(9)**2 + 2**29, 2 * (16 * e(0))**2, 4 * rank * (rank + 2.0**32) + e(31)**2 + 3 * e(16)**2 + 1, 11 * e(15)**2, 1028 * k * k + 8 * k + 2**43 + 3 * e(11)**2,
             e(57) + 257**2 * k * 2**24.01 * e(9), e(63) + 2.0**76 * (3 + e(0)) + e(15) * e(57), 2.0**129 + 2 * e(63)**2 + e(32)**2 + e(33), 2 * (comb(t - 1, f) + 2 * e(0))**2]
    print(f"   {t} | " + ", ".join(f"{ceil(log2(x))}" for x in sides) + (" (control: past the prime)" if t > 17 else ""))
    assert (max(sides) < 2.0**249) == (t <= 17) and (t <= 17 or max(sides) > 2.0**255)
