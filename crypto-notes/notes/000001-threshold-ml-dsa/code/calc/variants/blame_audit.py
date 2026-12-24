"""The nonce tests of proofs/pingo-robust.md: thresholds, the bound on misses, a search for strategies, and the trigger of a dispute.

Run: python3 blame_audit.py              (about ten minutes)
     python3 blame_audit.py --controls   widens honest nonces by a tenth; the six checks on rates in section 1 must then fail

No signature is made. A miss is a chance under normal honest noise, in the mean over turns and over steered offsets on random matrices.
Section 4 lets a cheater set e freely, and its flag on spikes drops (N3) and (N6) together. Section 5 plays (N3) and (N5) again with neither grant.
"""
from _audit import *
from _pingo import HINTS

WIDE, failed, rng = (1.1 if "--controls" in sys.argv else 1.0), [], np.random.default_rng(3)
LEVELS, KERNEL, BE = (12, 32, 40, 64, 100), 2 * EDGE, 400e3  # BE: an entry of e beyond it starts the dispute
ROOM = 64  # a unit for each cheater, the tail of a lattice, the offset of steering, and c times the fraction


def check(name, ok, *found):
    print("ok  " if ok else "FAIL", name, *found, flush=True)
    failed.extend([] if ok else [name])


def honest(t, n):
    one, two, noise = widths(t, n)
    y, r = rng.standard_normal((5, 256)) * WIDE, rng.random((6, 256)) * 2 * HALF
    return y, (np.floor((rng.standard_normal((6, 256)) * noise * WIDE + r) / (2 * HALF)) * 2 * HALF + HALF - r) / two


print("1. The model and the thresholds")
U = {}
for t, n in ROWS:
    second = ROWS[t, n][4]
    U[t] = steered(second, 96, t)
    rate = np.mean([hints_fail(a, 0, second * WIDE) for a in U[t]])
    check(f"{t} of {n}: hints fail within 0.012 of the base's curve", abs(rate - 1 + HINTS(second)) < 0.012, round(rate, 3), round(1 - HINTS(second), 3))
    h = thresholds(t, n, 6)
    rate = np.mean([not passes(*honest(t, n), h) for _ in range(3000)])
    check(f"{t} of {n}: honest nonces fail the tests of level 6 at most once in 64", rate <= 1 / 64, round(rate, 4))
if WIDE > 1:
    print(len(failed), "of 6 checks fail")
    sys.exit(len(failed) != 6)
for t, n in ROWS:  # a rounded normal value lies under the wider normal one in convex order, for each offset of the grid
    _, two, noise = widths(t, n)
    wide, worst, ts = sqrt(noise**2 + WIDER * HALF**2), -1, np.linspace(-6e4, 6e4, 481)
    for r in np.linspace(0, 2 * HALF, 64, endpoint=False):
        k = np.arange(-40, 40) * 2 * HALF - r
        m, e = ndtr((k + 2 * HALF) / noise) - ndtr(k / noise), k + HALF
        e = e - m @ e
        z = ts / wide
        worst = max(worst, (np.maximum(e[None] - ts[:, None], 0) @ m - wide * (np.exp(-z * z / 2) / sqrt(2 * pi) - z * ndtr(-z))).max())
    check(f"{t} of {n}: the cell error keeps convex order", worst < 1e-6)

print("\n2. Thresholds on y in deviations: level | cosh in a polynomial, in all | clipped excess | count | excess above the clip | largest value")
H = {}
for bits in LEVELS:
    h = H[17, bits] = thresholds(17, 25, bits)
    print(bits, "|", np.round(h["one"], 3), np.round(h["all"], 3), "|", np.round(h["loss"], 3), "|", h["count"], "|", np.round(h["excess"], 2),
          "|", round(CLIP + min(t + v for t, v in zip(OVER, h["excess"])), 2))
BY = {}
print("\n3. Misses: row, level | norm, spectrum, largest value of e | bound: bulk, tails, hints, far, sum | largest y and e")
for t, n in ROWS:
    f, (one, two, _), (key1, key2), (square, most) = (n - 1) // 3, widths(t, n), left(t, n), spread(t, n)
    BY[t] = square * (key1 / one)**2, most * key1 / one
    print(f"{t} of {n}: the key less the honest rests has the deviations {key1:.0f} and {key2:.0f}; c times it has a root mean square of at most"
          f" {sqrt(square) * key1:.0f} and a size of at most {most * key1:.0f} in the first part, and a size of at most {most * key2:.0f} in the second")
    through = lambda hs: beyond(hs, t - len(hs), (EDGE - ROOM) / one, BY[t])
    bound = lambda hs: (*through(hs), *hints_bound(U[t], hs, t - len(hs), two))
    for bits in LEVELS:
        h = H[t, bits] = thresholds(t, n, bits)
        b = bound([h] * f)
        print(f"{t} of {n}, {bits} | {h['norm']:.0f}, {h['spectrum']:.0f}, {h['most']:.2f} |", [round(float(v), 3) for v in b], f"{sum(b):.2f} |",
              f"{one * (CLIP + min(a + v for a, v in zip(OVER, h['excess']))):.0f}, {two * h['most']:.0f}", flush=True)
    base = sum(bound([H[t, 12]] * f))
    step = max((min(1, sum(bound([H[t, 40]] * j + [H[t, 12]] * (f - j)))) - base) / j for j in range(1, f + 1))
    fewer = [round(float(sum(bound([H[t, 32]] * j))), 2) for j in range(1, f + 1, max(1, f // 3))]
    print(f"   j cheaters at level 40 in place of 12 raise the bound, cut at 1, by at most j times {np.ceil(1000 * step) / 1000:.3f}, rounded up; level 32 with fewer cheaters: {fewer}")
    first, second = ROWS[t, n][3:]
    more = [sum(bound([H[t, 12]] * f)[:2]) + sum(hints_bound(steered(second, 96, s), [H[t, 12]] * f, t - f, two, s)) for s in range(100, 108)]
    long = [np.mean([sum(hints_bound(steered(second, 96, s, up), [H[t, 12]] * f, t - f, two, s)) for s in range(100, 104)]) for up in (0, 2.6, 5.2)]
    print(f"   keys whose t0 is 2.6 and 5.2 deviations longer raise the bound at level 12 by {long[1] - long[0]:.2f} and {long[2] - long[0]:.2f}")
    print(f"   level 12 on eight more samples of 96 steered attempts: mean {np.mean(more):.3f}, range {min(more):.2f} to {max(more):.2f},"
          f" mean plus two standard errors {np.mean(more) + 2 * np.std(more, ddof=1) / sqrt(8):.3f}")
    x = U[t] + np.random.default_rng(t).choice([-1.0, 1.0], U[t].shape) * (two * sqrt(f * H[t, 12]["norm"] / 1536) + SLACK2)
    print(f"   the mean number of hints beside errors of one size at level 12: {(ndtr((x - PS.gamma2) / (two * sqrt(t - f))) + ndtr((-PS.gamma2 - x) / (two * sqrt(t - f)))).sum(axis=1).mean():.0f}")
    far = lambda b: 3072 * float(second_sum(H[t, b], f)[1] @ convex(second_sum(H[t, b], f)[0], (BE - SLACK2) / two, sqrt(t - f)))
    print(f"   the trigger: calm {2560 * ndtr(-(EDGE - SLACK) / first):.4f}; beside f cheaters at levels 12, 32 and 40 at most",
          [round(float(sum(through([H[t, b]] * f))), 3) for b in (12, 32, 40)], "through z and", [float(f"{far(b):.1g}") for b in (12, 32, 40)], "through e")
    room = (KERNEL - BE - ROOM - most * key2 - f * (two * H[t, 40]["most"] + 1) - (t - f) * 4092) / sqrt((widths(t, n)[2]**2 + 256) * (t - f))
    check(f"{t} of {n}: an entry of the kernel vector in the second part cannot pass unseen; room in deviations of the honest noise", room > 17.2, round(room, 1))
    need = 4 * PS.gamma2 * (1 - 1 / sqrt(1 + (7 * key2 / two)**2 / (t - f)))  # a normal term of this deviation moves the tail by less than this shift
    check(f"{t} of {n}: the slack on e covers c times the key in the mean, at the deviation {7 * key2:.0f}", need < SLACK2 - 4 * t, round(need), SLACK2 - 4 * t)
    keys = np.random.default_rng(t).standard_normal((40, 256))
    balls = [np.where(np.isin(np.arange(256), np.argsort(-abs(v))[:49]), np.sign(v), 0) for v in keys]  # the challenge that makes one place largest
    check(f"{t} of {n}: on 40 keys the sum of the 49 largest sizes lies under the bound, and over a third of it", most / 3 < max((c * v).sum() for c, v in zip(balls, keys)) < most)
    ny, ne = one * sqrt(norm_point(170, 128)), widths(t, n)[2] * sqrt(norm_point(170)) + 4092 * sqrt(1536)
    print(f"   N_y = {ny:.0f}, N_e = {ne:.0f}")
    top = lambda bits: one * (CLIP + min(a + v for a, v in zip(OVER, H[t, bits]["excess"])))
    print(f"   N_y plus the largest y at levels 32 and 40: {ny + top(32):.0f}, {ny + top(40):.0f}; N_e plus the largest e at level 40: {ne + two * H[t, 40]['most']:.0f}; the bound is {KERNEL}")


def miss(t, n, ys, es, shift=True, runs=192, hints=True):
    """The mean chance of a miss over shifts, steered offsets and honest noise; with hints=False, of a miss through z alone."""
    f, (one, two, _), out = len(ys), widths(t, n), []
    for r in range(runs):
        a = rng.integers(0, 512, f) * shift
        u, e = sum(turn(v, x) for v, x in zip(ys, a)), sum(turn(v, x) for v, x in zip(es, a))
        s = sqrt(t - f)
        fits = np.prod(1 - ndtr((u - EDGE / one) / s) - ndtr((-u - EDGE / one) / s))
        out.append(1 - fits * (1 - hints * hints_fail(U[t][r % len(U[t])], two * e.ravel(), two * s)))
    return float(np.mean(out))


def largest(make, ok):
    lo, hi = 0.0, 40.0
    for _ in range(30):
        lo, hi = ((lo + hi) / 2, hi) if ok(make((lo + hi) / 2)) else (lo, (lo + hi) / 2)
    return make(lo)


print("\n4. Strategies that pass, chance of a miss: row, level | honest | searched y | flat e | both | both, all cheaters alike | searched y, through z alone")
print("   controls at level 32: no shift, one aligned place | no test on spikes | a tone, with and without the test on the spectrum")
for t, n in ROWS:
    f, (one, two, _), zero = (n - 1) // 3, widths(t, n), (np.zeros((5, 256)), np.zeros((6, 256)))
    plain = [honest(t, n) for _ in range(f)]
    for bits in (12, 32, 40, 64):
        h = H[t, bits]
        _, x, mu = best_lists(h, 5, f, t - f, EDGE / one, rounds=3)
        ys, es = [], []
        for m in mu:
            v = np.array([x[np.minimum(np.searchsorted(np.cumsum(p), (np.arange(256) + 0.55) / 256), len(x) - 1)] for p in m])
            v = rng.permuted(v, axis=1) * rng.choice([-1, 1], v.shape)
            ys.append(largest(lambda a: np.sign(v) * np.minimum(abs(v), CLIP) * min(a, 1) + np.sign(v) * np.maximum(abs(v) - CLIP, 0) * min(a, 1)**8, lambda y: passes(y, zero[1], h)))
            s = rng.choice([-1.0, 1.0], (6, 256))
            es.append(largest(lambda a: a * s, lambda e: passes(zero[0], e, h)))
        p0, p1 = [a for a, _ in plain], [b for _, b in plain]
        found = miss(t, n, p0, p1), miss(t, n, ys, p1), miss(t, n, p0, es), miss(t, n, ys, es), miss(t, n, ys[:1] * f, es[:1] * f)
        print(f"{t} of {n}, {bits} |", " | ".join(f"{v:.3f}" for v in found), f"| {max(miss(t, n, ys, p1, hints=False), miss(t, n, ys[:1] * f, p1, hints=False)):.3f}", flush=True)
        if bits <= 32:
            b = sum(beyond([h] * f, t - f, (EDGE - ROOM) / one, BY[t])) + sum(hints_bound(U[t], [h] * f, t - f, two))
            check(f"{t} of {n}, level {bits}: all lie under the bound", max(found) < b)
    h, ys = H[t, 32], [a.copy() for a in p0]
    for y in ys:
        y[0, 0] = EDGE / one / f + 2
    fixed = all(passes(y, e, h) for y, e in zip(ys, p1)), miss(t, n, ys, p1, False), miss(t, n, ys, p1)
    check(f"{t} of {n}: with no shift, passing nonces miss nearly always, and with shifts seldom", fixed[0] and fixed[1] > 0.9 and fixed[2] < 0.15, np.round(fixed[1:], 3))
    ys = [a.copy() for a in p0]
    for y in ys:
        y[0, 0] = EDGE / one + 6
    check(f"{t} of {n}: with no test on spikes one long value passes and misses", all(passes(y, e, h, ("spikes",)) and not passes(y, e, h) for y, e in zip(ys, p1)) and miss(t, n, ys, p1) > 0.95)
    tone = np.tile(np.cos(np.pi * 37 * np.arange(256) / 256), (6, 1))
    mix = lambda without: [largest(lambda a: a * tone + sqrt(max(h["norm"] * 0.995 - a * a * 768, 0) / 1536) * s, lambda e: passes(zero[0], e, h, without)) for s in rng.choice([-1.0, 1.0], (f, 6, 256))]
    pure = [tone * sqrt(h["norm"] * 0.999 / (tone**2).sum())] * f
    print(f"   a tone: {miss(t, n, p0, mix(())):.3f} under all tests, {miss(t, n, p0, pure):.3f} with no test on the spectrum")
    check(f"{t} of {n}: a pure tone passes only with no test on the spectrum", passes(zero[0], pure[0], h, ("spectrum",)) and not passes(zero[0], pure[0], h))

print("\n5. Two dropped rules at level 32, on vectors that a signer can send: e lies on the grid that A y leaves it, and y keeps the bound N_y of a dispute")
for t, n in ROWS:
    f, (one, two, _), h, none = (n - 1) // 3, widths(t, n), H[t, 32], np.zeros((5, 256))
    p0, p1 = map(list, zip(*[honest(t, n) for _ in range(f)]))
    ys = [a.copy() for a in p0]
    for y in ys:
        y[0] = 0
        y[0, 0] = EDGE / one + 4
    kept = all(passes(y, e, h, ("spikes",)) and abs(e).max() <= h["most"] and y[0, 0]**2 < norm_point(170, 128) and not passes(y, e, h) for y, e in zip(ys, p1))
    found = miss(t, n, ys[:1] + p0[1:], p1), miss(t, n, ys, p1)
    check(f"{t} of {n}: with (N3) alone left out one long value passes; misses beside one such cheater, and beside f", kept and found[0] > 0.8 and found[1] > 0.95, np.round(found, 3))
    cell = lambda v, r: (np.floor((v * two + r) / (2 * HALF)) * 2 * HALF + HALF - r) / two  # the point of the grid with offset r that is next to v
    long = lambda v, r: largest(lambda a: cell(a * v, r), lambda e: passes(none, e, h, ("spectrum",)))
    draws = [(rng.choice([-1.0, 1.0], (6, 256)), rng.random((6, 256)) * 2 * HALF) for _ in range(f)]
    flat, pure = [long(s, r) for s, r in draws], [long(tone, r) for _, r in draws]
    most = [largest(lambda a: long(sqrt(a / 20) * tone + sqrt(1 - a / 40) * s, r), lambda e: passes(none, e, h)) for s, r in draws]
    kept = all(passes(none, e, h) for e in flat + most) and all(passes(none, e, h, ("spectrum",)) and not passes(none, e, h) for e in pure)
    found = [miss(t, n, p0, es, runs=1920) for es in (p1, flat, most, pure, [tone * sqrt(h["norm"] * 0.999 / (tone**2).sum())] * f)]
    check(f"{t} of {n}: the points next to a pure tone pass only with (N5) left out; misses over 1,920 draws: honest e, points next to errors of one size, to the most tone that passes, to a pure tone; the tone of section 4, off the grid",
          kept and found[3] > found[2], np.round(found, 3))
sys.exit(bool(failed))
