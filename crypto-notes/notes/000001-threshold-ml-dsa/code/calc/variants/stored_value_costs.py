"""The stored value on helpers (ideas/test-opened/stored-value.md): rates, bytes and rounds per signature.

Run: python3 stored_value_costs.py

A signer opens the low part by top bits of its share, in stages. After a stage with b bits the sum of T shares is known up to
an error of deviation sqrt(T/12) 2^-b of the ring. A coefficient is cleared if it lies k deviations beyond the refused arc,
refused if it lies that far inside, and sent on otherwise. The last stage refuses at k2 deviations inside and clears the rest.
Chances come from true sums of T shares: a plan is picked on one sample and priced on a larger one. Batches have 32 attempts. The controls return printed figures of the two base designs.
"""
import sys
from functools import cache
from math import comb, log2, sqrt

import numpy as np

import _helped_gyre_rows as HG

Q, BETA, G2 = 8380417, 196, 261888
EL = 11 * 23 / 8                                    # one element of the field of q^11 values, in bytes
LOW, RESP, TOP = 1536 * 23 / 8, 1280 * 23 / 8, 308 * 23 / 8
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def kept(up, down, lo, hi, samples=1200):
    """The share of attempts with r in [lo, hi] that have at most 55 counted hints, over sampled t0 and c."""
    r = np.random.default_rng(7)
    e = np.zeros((samples, 6, 256), dtype=np.int64)
    t0 = r.integers(-4095, 4097, e.shape)
    for i in range(samples):
        for j in r.choice(256, 49, replace=False):
            e[i] += r.choice((-1, 1)) * np.concatenate([-t0[i][:, 256 - j:], t0[i][:, :256 - j]], axis=1)
    e = e.reshape(samples, -1)
    pr = (np.clip(hi - (G2 - up - e), 0, None) + np.clip(down - G2 - e - lo + 1, 0, None)) / (hi - lo + 1)
    law = np.zeros((samples, 56))
    law[:, 0] = 1
    for k in range(1536):
        law[:, 1:] = law[:, 1:] * (1 - pr[:, k, None]) + law[:, :-1] * pr[:, k, None]
        law[:, 0] *= 1 - pr[:, k]
    return law.sum(1).mean()


class Core:
    def __init__(s, arc_w, arc_z, ph):
        s.aw, s.az, s.ph = arc_w / Q, arc_z / Q, ph
        s.pw, s.pz = (1 - s.aw) ** 1536, (1 - s.az) ** 1280
        s.p = s.pw * s.pz * ph


edge = G2 - (512 + 16 * BETA) // 16
NUN = Core(2 * 512 + 32 * BETA, 2 * 128 + 16 * BETA, kept(27, 27, -edge, edge))
GYR = Core(Q - 16 * 523366 + sum(max(abs(o) - 144, 0) for o in range(-511, 513)) / 1024, 16 * BETA, kept(9, 8, -261683, 261682))
for name, c in (("three helpers", NUN), ("packed helpers", GYR)):
    print(f"{name}: low part {c.pw:.4f}, hints {c.ph:.4f}, response {c.pz:.4f}; signs with {c.p:.4f}, {1 / c.p:.2f} attempts, {1 / c.pz:.2f} responses")

rng = np.random.default_rng(1)
SMALL, LARGE = 60000, 500000
SH = {(T, N): rng.integers(0, 2**32, (T, N), dtype=np.uint32) for T in (3, 9, 17, 67) for N in (SMALL, LARGE)}
AT = {N: rng.random(N) for N in (SMALL, LARGE)}
SIZE = [SMALL]


@cache
def err(T, b, N):
    return ((SH[T, N] & np.uint32(2 ** (32 - b) - 1)).sum(0, dtype=np.int64) - T * 2 ** (31 - b)) / 2**32


@cache
def coarse(T, arc, stages, k, k2, N):
    """Per coefficient: mean bits, chance of a refusal, chance of a wrong refusal."""
    if stages == (23,):
        return 23, arc, 0.0
    reach, near = min(0.5, 2 * arc + (k + 6) * sqrt(T / 12) / 2 ** stages[0]), 2 * arc
    HALF, u = np.arange(N) % 2 == 0, 2 * AT[N] - 1   # half of the sample lies near the arc, and half beyond it
    x = np.where(HALF, u * near, np.sign(u) * (near + np.abs(u) * (reach - near)))
    wt = np.where(HALF, 4 * near, 4 * (reach - near)) / N
    live, refused, bits = np.ones(N, bool), np.zeros(N, bool), stages[0]
    for j, b in enumerate(stages):
        if j:
            bits += wt[live].sum() * (b - stages[j - 1])
        y = np.abs((x - err(T, b, N) + 0.5) % 1 - 0.5)
        m = (k2 if j == len(stages) - 1 else k) * sqrt(T / 12) / 2**b
        refused |= live & (y <= arc / 2 - m)
        live &= (y > arc / 2 - m) & (y <= arc / 2 + m)
    inside = np.abs(x) <= arc / 2
    f, wrong = wt[refused].sum(), wt[refused & ~inside].sum()
    return bits, (f - wrong) * arc / wt[inside].sum() + wrong, wrong


def opening(T, n, arc, stages, k, k2, per):
    """n polynomials in groups of 'per', up to the first group that refuses: bytes, rounds, request bytes, chance to go on, share of true passes kept, bits."""
    if not stages:
        return 0, 0, 0, 1.0, 1.0, 0
    bits, f, wrong = coarse(T, arc, stages, k, k2, SIZE[0])
    alive, opened, ran = 1.0, 0.0, 0.0
    for i in range(0, n, per):
        s = min(per, n - i)
        opened, ran, alive = opened + alive * s, ran + alive, alive * (1 - f) ** (256 * s)
    return opened * 32 * bits, ran * len(stages), opened * 32 * (len(stages) - 1), alive, (1 - wrong / (1 - arc)) ** (256 * n), bits


def online(c, T, top, keys, last, w, z, value=True):
    """One attempt at a time. top: bytes for the high bits; keys: bytes that open V; last: bytes of the release.
    w and z are (stages, k, k2, per) for the low part and the response. Returns sent, rounds, attempts, responses opened, request bytes."""
    bw, rw, qw, gw, kw, tw = opening(T, 6, c.aw, *w)
    bz, rz, qz, gz, kz, tz = opening(T, 5, c.az, *z)
    n = 1 / (c.p * kw * kz)
    if value:                                       # the rest of five polynomials, on the side that has sent more bits
        rest, more = keys + 160 * (23 - max(tw, tz)), (keys > 0 or max(tw, tz) < 23)
    else:                                           # the lock needs both vectors whole
        rest, more = 192 * (23 - tw) + 160 * (23 - tz), (tw < 23 or tz < 23)
    return n * (top + bw + gw * (bz + gz * rest)) + last, n * (1 + rw + gw * (rz + gz * more)) + 1, n, n * gw, n * (qw + gw * qz)


def helper3(T, made, nonces, seeds=True, key=True, size=32):
    """Mean kB of three helpers: adder, corrections, tags, and once a batch the key, its tags, verdicts and three proofs."""
    attempt = 62 * 192 + 2 * LOW + (768 if seeds else 2 * 1152) + 6 * EL
    batch = key * (2 * RESP + 6 * 256 * EL) + 6 * EL + 64 * T + (260 + 2 * 232) * 32
    return (made * (attempt + batch / size) + nonces * (67 * 160 + 480 + 64)) / 3e3


def dealer3(made, nonces, seeds=True, size=32):
    """kB of the dealer alone: 32 of 62 and 35 of 67 bits, one correction, two of six tags, and its proof."""
    return (made * (32 * 192 + LOW + (0 if seeds else 1152) + 2 * EL + (RESP + 2 * 256 * EL + 2 * EL + 260 * 32) / size) + nonces * 35 * 160) / 1e3


NONE, WHOLE, ZW = ((), 0, 0, 1), ((23,), 0, 0, 6), ((23,), 0, 0, 5)
KS, K2 = (2.0, 2.5, 3.0), (0.0, 1.0, 2.0)
one = [((b,), 0, k2, 6) for b in range(9, 17) for k2 in (0.0, 1.0, 2.0, 3.0)]
two = [((a, b), k, k2, 6) for a in range(4, 9) for b in (14, 16, 18) for k in KS for k2 in K2]
three = lambda per: [((a, a + d, b), k, 0.0, per) for a in range(2, 7) for d in (2, 3, 4) for b in (16, 18) for k in KS]
five = [((a, a + 1, a + 3, a + 5, b), k, 0.0, 1) for a in range(1, 6) for b in (16, 18) for k in KS]
zone = [((b,), 0, k2, 5) for b in range(9, 15) for k2 in (0.0, 1.0, 2.0)]
ztwo = lambda per: [((a, b), k, 0.0, per) for a in range(4, 9) for b in (14, 16) for k in KS]
PLANS = [("low part whole", [WHOLE], [NONE]), ("one stage", one, [NONE]), ("two stages", two, [NONE]), ("three stages", three(6), [NONE]),
         ("three stages, two polynomials at a time", three(2), [NONE]), ("the same, and two stages on the response", three(2), ztwo(5)),
         ("five stages, one polynomial at a time", five, ztwo(1))]


def best(c, T, top, keys, last, ws, zs, weigh, value=True):
    """The plan with the least bytes of a signer plus 'weigh' times the attempts and responses that it spends."""
    _, w, z = min(((online(c, T, top, keys, last, w, z, value), w, z) for w in ws for z in zs), key=lambda r: r[0][0] + weigh[0] * r[0][2] + weigh[1] * r[0][3])
    return large(online, c, T, top, keys, last, w, z, value), w, z


def large(f, *args):
    SIZE[0] = LARGE
    out = f(*args)
    SIZE[0] = SMALL
    return out


print("\n1. Controls")
x = online(NUN, 17, 1152, 0, 6 * EL, WHOLE, NONE, False)
check(f"three helpers as printed (42 kB, 15.5 rounds, 61 kB): {x[0] / 1e3:.1f}, {x[1]:.1f}, {helper3(17, x[2], x[3], False):.1f}",
      abs(x[0] / 42e3 - 1) < 0.02 and abs(x[1] - 15.5) < 0.2 and abs(helper3(17, x[2], x[3], False) / 61 - 1) < 0.03)
print(f"     the same with the key at the signers: {x[0] / 1e3:.1f} from a signer, {helper3(17, x[2], x[3], False, False):.1f} from a helper")
x = online(NUN, 17, 3 * EL, 0, 6 * EL, WHOLE, NONE, False)
check(f"with seeds for the high bits (35, 58; signers keep the key: 54): {x[0] / 1e3:.1f}, {helper3(17, x[2], x[3]):.1f}, {helper3(17, x[2], x[3], key=False):.1f}",
      abs(x[0] / 35e3 - 1) < 0.02 and abs(helper3(17, x[2], x[3]) / 58 - 1) < 0.03 and abs(helper3(17, x[2], x[3], key=False) / 54 - 1) < 0.03)
check(f"control: with no reuse of nonces the helper's figure must differ: {helper3(17, x[2], x[2]):.1f}", helper3(17, x[2], x[2]) > 70)
n = 1 / GYR.p
g = n * (TOP + LOW + RESP) + 1840 + 17 * EL
check(f"packed helpers as printed (p = 0.181, 52 kB, 12.1 rounds): {GYR.p:.3f}, {g / 1e3:.1f}, {2 * n + 1:.1f}", abs(GYR.p - 0.181) < 0.002 and abs(g / 52e3 - 1) < 0.02)

down3 = lambda x: (x[2] * (65 + 40 + 3 * EL + 768 + 2) + x[4] + LOW + RESP) / 1e3      # message, name, seeds, omega, verdicts; requests for bits; both vectors once
x = online(NUN, 17, 1152, 0, 6 * EL, WHOLE, NONE, False)
check(f"bytes received as printed (42, and 41 with seeds): {(x[2] * (1152 + LOW) + x[3] * RESP) / 1e3:.1f}, {(x[2] * (3 * EL + 768 + LOW) + x[3] * RESP) / 1e3:.1f}",
      abs((x[2] * (1152 + LOW) + x[3] * RESP) / 42e3 - 1) < 0.02 and abs((x[2] * (3 * EL + 768 + LOW) + x[3] * RESP) / 41e3 - 1) < 0.03)
check(f"fixed roles as printed (91 and 47 kB): {dealer3(x[2], x[3], False):.0f}, {(3 * helper3(17, x[2], x[3], False) - dealer3(x[2], x[3], False)) / 2:.0f}",
      abs(dealer3(x[2], x[3], False) / 91 - 1) < 0.03)
at_once = lambda m, top: (lambda made: ((made * (top + LOW + NUN.pw * NUN.ph * RESP) + 6 * EL) / 1e3, helper3(17, made, made * NUN.pw * NUN.ph, top < 1000)))(m / (1 - (1 - NUN.p) ** m))
check("4, 8 and 16 at once as printed (53, 71, 112; 78, 103, 164): " + ", ".join("%.0f; %.0f" % at_once(m, 1152) for m in (4, 8, 16)),
      all(abs(at_once(m, 1152)[0] / a - 1) < 0.02 and abs(at_once(m, 1152)[1] / b - 1) < 0.03 for m, a, b in ((4, 53, 78), (8, 71, 103), (16, 112, 164))))
print("   the same with seeds for the high bits: " + ", ".join("%.0f; %.0f" % at_once(m, 3 * EL) for m in (4, 8, 16)))
print("\n2. Three helpers, V late, nonces reused: sent, rounds, received, attempts, nonces, helper (key at the helpers; at the signers); plan; the same rounds plan with no V")
for T in (3, 17, 67):
    print(f" T = {T}")
    for name, ws, zs in PLANS:
        (x, w, z), (y, _, _) = best(NUN, T, 3 * EL, 96, 6 * EL, ws, zs, (400, 200)), best(NUN, T, 3 * EL, 0, 6 * EL, ws, zs, (400, 200), False)
        print(f"   {name}: {x[0] / 1e3:.1f} kB, {x[1]:.1f} rounds, {down3(x):.0f} kB, {x[2]:.2f}, {x[3]:.2f}, {helper3(T, x[2], x[3]):.0f}; {helper3(T, x[2], x[3], key=False):.0f}; {w[:3]} {z[:3]}; no V {y[0] / 1e3:.1f} kB, {y[1]:.1f}")
    y = best(NUN, T, 3 * EL, 0, 6 * EL, two, [ZW], (400, 200), False)[0]
    print(f"   no V, two stages, and the rest of the low part after the test of the response: {y[0] / 1e3:.1f} kB, {y[1]:.1f} rounds")
    for name, ws in (("two", two), ("three", three(6))):
        y = best(NUN, T, 3 * EL, 0, 6 * EL, ws, zone + ztwo(5), (400, 200), False)[0]
        print(f"   no V, {name} stages on the low part and stages on the response: {y[0] / 1e3:.1f} kB, {y[1]:.1f} rounds")
print("\n3. Three helpers, V early, one attempt a nonce")
for T in (3, 17):
    for name, ws, zs in [("response whole", [NONE], [((23,), 0, 0, 5)]), ("response in two stages, then the rest", [NONE], ztwo(5))] + PLANS[2:4]:
        x, w, z = best(NUN, T, 3 * EL, 0, 6 * EL, ws, zs, (600, 0))
        print(f"   T = {T}, {name}: {x[0] / 1e3:.1f} kB, {x[1]:.1f} rounds, {down3(x):.0f} kB, {x[2]:.2f} attempts, helper {helper3(T, x[2], x[2]):.0f}; {helper3(T, x[2], x[2], key=False):.0f}")


def waves(c, T, m, top, keys, last, w, ride):
    """m attempts on m nonces share their rounds on the low part; those that go on finish one at a time, or all at once at 'ride' = 2.
    With ride >= 1 the high bits of the next m attempts travel with the first stage."""
    bw, rw, qw, gw, kw, tw = opening(T, 6, c.aw, *w)
    s, rest = c.p * kw, keys + 160 * (23 - tw)
    wv = 1 / (1 - (1 - s) ** m)
    goes = wv * m * gw if ride == 2 else gw / s
    made = m * (wv + (1 if ride else 0))
    rounds = (1 if ride else wv) + wv * len(w[0]) + (wv * (1 - (1 - gw) ** m) if ride == 2 else goes) + 1
    return made * top + wv * m * bw + goes * rest + last, rounds, made, goes, wv * m * qw


print("\n4. Three helpers, V late: fewer rounds (sent at T = 3 and 17; then at 17 rounds, received, attempts made, nonces, helper)")
for m, ride in ((1, 1), (2, 1), (4, 0), (8, 0), (16, 0), (8, 2)):
    for name, ws in (("one stage", one), ("two stages", two)):
        cost = lambda T, w: (lambda r: r[0] + 400 * r[2] + 200 * r[3])(waves(NUN, T, m, 3 * EL, 96, 6 * EL, w, ride))
        y, x = (large(waves, NUN, T, m, 3 * EL, 96, 6 * EL, min(ws, key=lambda w: cost(T, w)), ride) for T in (3, 17))
        print(f"   {m} at once, {('no ride', 'next high bits ride along', 'all that go on finish at once, and ride')[ride]}, {name}: {y[0] / 1e3:.1f}, {x[0] / 1e3:.1f} kB, {x[1]:.1f} rounds, {down3(x):.0f} kB, {x[2]:.1f}, {x[3]:.1f}, helper {helper3(17, x[2], x[3]):.0f}")
print("   V early, responses whole, next high bits ride along:", end=" ")
for m in (1, 2, 4):
    wv = 1 / (1 - (1 - NUN.p) ** m)
    print(f"{m} at once {(m * (wv + 1) * 3 * EL + m * wv * RESP + 6 * EL) / 1e3:.1f} kB, {wv + 2:.1f} rounds, helper {helper3(17, m * (wv + 1), m * (wv + 1)):.0f};", end=" ")

print("\n   V early, responses whole, no ride:", end=" ")
for m in (4, 8, 16):
    wv = 1 / (1 - (1 - NUN.p) ** m)
    print(f"{m} at once {(m * wv * (3 * EL + RESP) + 6 * EL) / 1e3:.1f} kB, {2 * wv + 1:.1f} rounds, helper {helper3(17, m * wv, m * wv):.0f};", end=" ")
print("\n\n5. Packed helpers, V ahead by bare points: sent, rounds, received, attempts; then with E and m under h + 1 subkeys, at h = 4 and 8")
for T in (3, 9, 17, 67):
    for name, ws, zs in [("response whole", [NONE], [((23,), 0, 0, 5)])] + PLANS[1:5] + PLANS[6:]:
        x, w, z = best(GYR, T, TOP, 0, 1840 + T * EL, ws, zs, (5000, 0))
        seeded = [(x[0] - x[2] * (TOP - 32 * (h + 1)) - (1840 - 32 * (h + 1))) / 1e3 for h in (4, 8)]
        print(f"   T = {T}, {name}: {x[0] / 1e3:.1f} kB, {x[1]:.1f} rounds, {(x[2] * (65 + 40 + TOP + 1920 + 2) + x[4] + LOW + RESP) / 1e3:.0f} kB, {x[2]:.2f}; seeded {seeded[0]:.1f}, {seeded[1]:.1f}")
for T in (3, 17):
    for name, ws, zs in (("low part whole and first", [WHOLE], [NONE]), ("two stages", two, [NONE]), ("two stages, the rest of the low part after the test of the response", two, [ZW])):
        x = best(GYR, T, TOP, 0, 1840 + T * EL, ws, zs, (5000, 0), False)[0]
        print(f"   no V, T = {T}, {name}: {x[0] / 1e3:.1f} kB, {x[1]:.1f} rounds")
print("\n6. Values at degree h for each slot (estimate): elements from a helper for each value: a dealing, its packed twin, a kept show with its cover, and the hand-off in turn")
REUSED = (HG.REUSE - HG.REUSE_SIGNER) / (HG.SHORT - HG.SHORT_SIGNER)
for M, h, k, printed in ((13, 4, 3, HG.HELPER13), (25, 8, 5, HG.HELPER25)):
    each = (M - h - 1) / (M - h) + 1 / k + (1 + (k - 1) / (M - h) * 1) / k + (h + 1) / M
    em, v = (308 + 640) * (each - 1 / k) * 23 / 8 / GYR.p / 1e3, 1536 * (each - 1 / k) * 23 / 8 / GYR.p / 1e3
    print(f"   {M} helpers, {h} corrupt: E and m add {em:.0f} kB to {printed} ({em / printed:.3f}); V adds {v:.0f} more; reuse of nonces takes off about a sixth: {printed * REUSED + em + v:.0f}")
print(f"\n7. Five fixed rows of a uniform matrix are singular at some slot with chance {256 / Q:.1e}; all choices fail with about {256 * 1 / Q**2 * 1:.1e}")
print(f"   the factor of Fit for given low digits: at most {(2**20 / ((Q - 1) // 8)) ** 1280:.4f}, against {(2**23 / Q) ** 1280:.4f}; 512 draws that pass the response's window: 2^{512 * np.log2(GYR.pz):.0f}")
sets = lambda n, k: log2(sum(comb(n, j) for j in range(k + 1)))
print(f"   guesses of a corrupt set: {sets(13, 4):.1f} bits at 4 of 13, {sets(25, 8):.1f} at 8 of 25, {sets(25, 16):.1f} at 16 of 25; four terms for three: {log2(4 / 3):.2f} bit")
x = best(GYR, 9, TOP, 0, 1840 + 9 * EL, two, [NONE], (5000, 0))[0]
old = (TOP + LOW + RESP) / GYR.p + 1840 + 9 * EL
print(f"8. Where the preparers sign. Helped Gyre at 9 of 25: {old / 1e3:.0f} kB after the message become {x[0] / 1e3:.0f}, and {HG.SHORT} falls by {(old - x[0]) / HG.SHORT / 1e3:.3f}, to {HG.SHORT - (old - x[0]) / 1e3:.0f}")
print(f"   majority Gyre: {LOW / 0.185 / 1e3:.0f} kB move ahead; Nunatak at 2 of 3: the dealer sends {2 * LOW / NUN.p / 1e3:.0f} kB more, the signers save {LOW / NUN.pz / NUN.ph / 1e3:.1f} and {RESP / 1e3:.1f}")
x = best(NUN, 17, 3 * EL, 96, 6 * EL, two, [NONE], (400, 200))[0]
print(f"   three helpers, two stages, T = 17: the coordinator takes in {17 * x[0] / 1e6:.2f} MB from signers, sends {17 * down3(x) / 1e3:.2f} MB and expands {3 * 17 * LOW * x[3] / 1e6:.2f} MB of pads; four helpers: mean {0.75 * helper3(17, x[2], x[3]):.0f} kB")
print(f"   fixed roles: the dealer {dealer3(x[2], x[3]):.0f} kB, an evaluator {(3 * helper3(17, x[2], x[3]) - dealer3(x[2], x[3])) / 2:.0f}; all three {3 * helper3(17, x[2], x[3]):.0f}; reuse on packed helpers: {HG.HELPER13 * REUSED:.0f} and {HG.HELPER25 * REUSED:.0f}")
sys.exit(1 if bad else 0)
