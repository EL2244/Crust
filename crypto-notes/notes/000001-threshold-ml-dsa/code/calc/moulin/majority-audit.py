"""The audit of the rounding in majority Moulin: its bound, what it catches and what passes it.

Run, from code/calc/moulin: python3 majority-audit.py   (under two minutes; needs numpy)

Part 1 gives the bound B_a of the specification. Part 2 computes the cheaters' best choice of how many
candidates to spoil. Part 3 simulates the pick of the offset and the count of hints on ideal nonces, for the
chance that an attempt signs, and for what it loses by an error of norm 8 B_a, the largest that the claim on the
audit leaves out (proofs/moulin-majority-sketches.md, "The audit"). Part 4 prices two ways to do without an audit,
on a count of opened values that it takes as given. Part 5 rounds masks and runs the audit of Algorithm 5
(specs/moulin-majority.md) in exact integers at full size, on errors that the cheaters fix before the audit is drawn.
There shares, pads, Fit and the hashes of seeds are ideal, and dithers are rounded normal draws of the nominal width.
Part 6 opens a rounding that serves an attempt and solves for s1. It runs no rejection test and takes no offset.
"""
import math
from fractions import Fraction

import numpy as np

import _majority_model as model

q = 8380417
P = 240 * q * 2**13 + 1
VAR, G2, ZB, ROWS = 472433829120, (q - 1) // 32, 2**19 - 196, 40
SCALES, DITHER, TEST = (5, 20), (11432.1, 1810.0), 0.590862  # parameter set small of the signing layer
SIZES = ((3, 5), (17, 25), (86, 128))
failed = []


def want(name, good):
    print(f"  {'pass' if good else 'FAIL'}: {name}")
    if not good:
        failed.append(name)


def bound(audited, f):
    return math.ceil(math.sqrt(16.054 * 2816 * audited * (2 * f + 1)))


def row_passes(b, norm):
    """Bound on the chance that one row passes an error of this norm with no coefficient over 2b (Fejer's kernel)."""
    n, t = q // (4 * b), math.pi * b / q
    peak = (math.sin(n * t) / (n * math.sin(t))) ** 2
    return (1 + 2 * sum((1 - j / n) * math.exp(-((math.pi * j * norm / q) ** 2) / 2) for j in range(1, n))) / (n * peak)


print("1. The bound")
print(f"  ln(80 * 2^40) / 2 = {math.log(80 * 2.0**40) / 2:.3f}")
print(f"  an honest batch fails 40 rows with chance at most 2^{math.log2(ROWS * 2 * (80 * 2.0**40) ** -3):.1f}")
for t, n in SIZES:
    f = (t - 1) // 2
    print(f"  {t} of {n}: B_a = {bound(4, f)} for 4 audited candidates, {bound(8, f)} for 8, {bound(32, f)} for 32")
worst = max(row_passes(bound(k, f), 8 * bound(k, f)) for f in range(1, 64) for k in (4, 8, 16, 32))
want(f"a row passes an error of norm 8 B_a and no coefficient over 2 B_a with chance at most {worst:.3f}, under one half", worst < 0.5)
want("control: at norm 4 B_a the same bound is over one half", row_passes(bound(32, 8), 4 * bound(32, 8)) > 0.5)

print("2. Spoiled attempts for each catch")
for live, audited in ((4, 4), (32, 32), (16, 4), (32, 8)):
    escape = [Fraction(math.comb(live, j), math.comb(live + audited, j)) for j in range(live + 1)]
    mean = 0.0
    for _ in range(2000):
        mean = max(float(escape[j]) * (j + mean) for j in range(1, live + 1))
    print(f"  {live} attempts, {audited} audited: one spoiled candidate escapes with {float(escape[1]):.2f}, best mean {mean:.2f}")
    want("escape is at most (K / (K + K_a))^j", all(escape[j] <= Fraction(live, live + audited) ** j for j in range(live + 1)))
    if live == audited == 4:
        want("four spoiled candidates, one for each attempt, escape with 1/70, far above 2^-22.88", escape[4] == Fraction(1, 70) > 2**-22.88)

print("3. The chance to sign, and an attempt that carries an error of norm 8 B_a")
rng = np.random.default_rng(4)
GRID = np.linspace(-38, 38, 152001)
TABLE = np.array([0.5 * math.erfc(-x / math.sqrt(2)) for x in GRID])
normal = lambda x: np.interp(np.clip(x, -38, 38), GRID, TABLE)
rd = lambda x: (2**15 * x + q) // (2 * q) % 2**14


def turn(a, e):
    n = e % 256
    out = np.concatenate([-a[:, 256 - n :], a[:, : 256 - n]], axis=1) if n else a.copy()
    return (out if e < 256 else -out).reshape(-1) % q


def times(c, a):
    full = np.convolve(c, a)
    out = full[:256].copy()
    out[:255] -= full[256:]
    return out


def ball():
    c = np.zeros(256, np.int64)
    c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
    return c


def filtered(c):
    return int((times(c, np.concatenate([c[:1], -c[:0:-1]]))[1:128] ** 2).sum()) <= 1250


gaps, plain = [], []
for n in range(300):
    if n % 50 == 0:
        a0, a1, t0 = rng.integers(0, q, (6, 256)), rng.integers(0, q, (6, 256)), rng.integers(-4095, 4097, (6, 256))
        r0, r1 = np.array([turn(a0, e) for e in range(512)]), np.array([turn(a1, e) for e in range(16)])
        f0, f1 = rd(r0).astype(np.int32), rd(r1).astype(np.int32)
    w = rng.integers(0, q, 1536)
    wr = rd(w).astype(np.int32)
    score = [(np.maximum(np.abs(((f0 + (wr + f1[e] + 512)) & 1023) - 512) - 390, 0) ** 2).sum(1) for e in range(16)]
    for k in np.argsort(np.concatenate(score), kind="stable")[:16]:
        c = ball()
        if filtered(c):
            break
    else:
        continue

    def gap(k):
        high = (wr + f0[k % 512] + f1[k // 512] + 512) % 2**14 // 1024
        d = (w + r0[k % 512] + r1[k // 512] - high.astype(np.int64) * 2 * G2) % q
        return np.where(d > q // 2, d - q, d) + np.concatenate([times(c, t) for t in t0])

    gaps.append(gap(k))
    plain.append(gap(rng.integers(2**13)))
gaps, plain = np.array(gaps, float), np.array(plain, float)


def hints_fit(d, sd):
    """Chance, for each draw, of at most 55 hints when normal noise of deviation sd is added."""
    out = 1 - normal((G2 - d) / sd) + normal((-G2 - d) / sd)
    count = np.zeros((d.shape[0], 56))
    count[:, 0] = 1
    for k in range(d.shape[1]):
        p = out[:, k : k + 1]
        nxt = count * (1 - p)
        nxt[:, 1:] += count[:, :-1] * p
        count = nxt
    return count.sum(1)


z_fits = lambda sd: (1 - math.erfc(ZB / sd / math.sqrt(2))) ** 1280
void = (1 - P / 2**44) ** 2
for t, n in SIZES:
    f = (t - 1) // 2
    each = [s / math.sqrt(f + 1) for s in DITHER]
    sd = [math.sqrt(VAR / (2 * g) ** 2 + (2 * f + 1) * e * e) for g, e in zip(SCALES, each)]
    base = hints_fit(gaps, sd[1])
    rate = TEST * base.mean() * z_fits(sd[0]) * (1 - void) * len(gaps) / 300
    print(f"  {t} of {n}: hints fit {base.mean():.3f}, an honest attempt signs with {rate:.4f} +- {rate * base.std() / base.mean() / len(base) ** 0.5:.4f}, on the same draws at each size")
    want("that is within 0.005 of the signing layer's 0.580", abs(rate - 0.580) < 0.005)
    want("control: with no pick of the offset the rate is far lower", hints_fit(plain, sd[1]).mean() < 0.7)
    whole = [math.sqrt(VAR / (2 * g) ** 2 + (2 * f + 1) * s * s) for g, s in zip(SCALES, DITHER)]
    wide = TEST * hints_fit(gaps, whole[1]).mean() * z_fits(whole[0]) * (1 - void) * len(gaps) / 300
    want(f"control: with a whole dither of this set from each of the 2f + 1 the rate is {wide:.3f}, {'inside' if f == 1 else 'outside'} that range", (abs(wide - 0.580) < 0.005) == (f == 1))
    for name, audited in (("plain batch of 32", 32), ("packed batch of 32", 8)):
        norm = 8 * bound(audited, f)
        blind = math.sqrt(sd[1] ** 2 + norm**2 / 1536)
        along = math.sqrt(sd[1] ** 2 - f * each[1] ** 2 + (math.sqrt(f) * each[1] + norm / math.sqrt(1536)) ** 2)
        loss = [1 - hints_fit(gaps, s) / base.mean() + (base / base.mean() - 1) for s in (blind, along)]
        a, b = (f"{100 * x.mean():.2f}% +- {100 * x.std() / len(x) ** 0.5:.2f}" for x in loss)
        print(f"    {name}, error of norm 8 B_a: blind {a}, along the cheaters' own dithers {b}")

print("4. Doing without the audit")
print("  Taken as given: 41 opened squares of 5.5 bytes for each of 2,816 coefficients. A mask modulo P on shared bits has 44, beside deals and products.")
extra = 41 * 2816 * 5.5
for t, n in SIZES:
    f = (t - 1) // 2
    batch = model.Run(t, n, f, t, 32, pack=False).sent[0]
    later = model.later(batch, model.six_rounds(f, t, 1), model.STANDARD)  # bytes of a later signature, standard key
    print(
        f"  {t} of {n}: rounding each attempt in the MPC adds {100 * extra / 0.580 / later:.0f}%,"
        f" a range test on the accepted attempt alone adds {100 * extra / later:.0f}%"
    )

print("5. The audit on rounded masks, 200 draws of the audit for each batch of 32")
draw = np.random.default_rng(5)
LIFT, TWICE, WIDTH = (np.repeat(x, (1280, 1536)) for x in ((196608, 49152), (10, 40), DITHER))


def lift(x, e):
    """Step 2 of Lift. Since 2 g q Lambda = P - 1, the value -q [Lambda x]_P is x / 2g modulo P."""
    residue = ((x + -x % TWICE * P) // TWICE - e) % P
    return (e + np.where(residue > P // 2, residue - P, residue)) % q


def rounding(f, pairs):
    """Round 3 with true messages. The first f of the 2f + 1 rounding parties are the cheaters."""
    mask_x, rounded, dithers, own = (np.zeros((pairs, 2816), np.int64) for _ in range(4))
    for i in range(2 * f + 1):
        share = draw.integers(0, P, (pairs, 2816))
        e = np.rint(draw.normal(0, 1, (pairs, 2816)) * (WIDTH * P / math.sqrt(f + 1))).astype(np.int64)
        mask_x, rounded, dithers, own = (mask_x + share) % P, (rounded + lift(share, e)) % q, dithers + e, own + e * (i < f)
    mask_y = draw.integers(0, q, (pairs, 2816))
    return dict(x=mask_x, y=mask_y, sent=(rounded - mask_y) % q, e=dithers, own=own, rounded=rounded, last=(share[0], e[0]))


def audit(run, f, audited, errors):
    """Steps 4 to 6. For each error: the audits that pass, and those among them that opened the first pair."""
    limbs = lambda a, n: [a >> 22 * i & 2**22 - 1 for i in range(n - 1)] + [a >> 22 * (n - 1)]
    columns = limbs(LIFT * run["x"] % P, 2) + [run["y"]] + limbs(run["e"], 3) + [(run["sent"] + err) % q for err in errors]
    table, out = np.stack(columns, -1)[: len(errors[0])].astype(float), np.zeros((len(errors), 2), int)
    for _ in range(200):
        opened = np.sort(draw.permutation(len(table))[:audited])
        rows = np.unpackbits(draw.integers(0, 256, (ROWS, 352 * audited), np.uint8), axis=1).astype(float)
        sums = [[int(v) for v in row] for row in rows @ table[opened].reshape(-1, len(columns))]  # exact: each sum is under 2^53
        for k in range(len(errors)):
            left = [(P * (s[6 + k] + s[2] % q) - q * ((s[0] + (s[1] << 22)) % P) - s[3] - (s[4] << 22) - (s[5] << 44)) % (P * q) for s in sums]
            if all(500 * min(v, P * q - v) ** 2 <= 8027 * 2816 * audited * (2 * f + 1) * P**2 for v in left):
                out[k] += 1, 0 in opened
    return out


def along(own, norm):
    """Errors of this norm on the second part of each pair, along the cheaters' own dithers, with sum near 0."""
    v = own[:, 1280:] - own[:, 1280:].mean(1, keepdims=True)
    return np.pad(np.rint(norm * v / np.linalg.norm(v, axis=1, keepdims=True)).astype(np.int64), ((0, 0), (1280, 0)))


def verifies(d, noise):
    """The draws on which at most 55 hints bring the verifier's vector back to w1, by Decompose and UseHint of FIPS 204."""
    w1 = draw.integers(0, 16, d.shape)
    r = (2 * G2 * w1 + d.astype(np.int64) - noise) % q
    r0 = (r + G2 - 1) % (2 * G2) - G2 + 1
    last = r - r0 == q - 1
    r1, r0 = np.where(last, 0, (r - r0) // (2 * G2)), r0 - last
    used = np.where(r1 != w1, (r1 + np.where(r0 > 0, 1, -1)) % 16, r1)
    return int(((used == w1).all(1) & ((r1 != w1).sum(1) <= 55)).sum())


def lost(own, err, rest):
    """What an attempt loses of its chance in percent, for each draw, if it carries these errors beside these dithers of the cheaters. rest is the width of all other noise."""
    turn = np.arange(len(gaps)) % len(own)
    clean = hints_fit(gaps - own[turn, 1280:] / P, rest)
    return 100 * (clean - hints_fit(gaps - own[turn, 1280:] / P - err[turn, 1280:], rest)) / clean.mean()


for t, n in SIZES[1:]:
    f = (t - 1) // 2
    run, each = rounding(f, 64), DITHER[1] / math.sqrt(f + 1)
    sd, rest = (math.sqrt(VAR / (2 * SCALES[1]) ** 2 + m * each**2) for m in (2 * f + 1, f + 1))
    share, e = run["last"]
    quotient = [(2 * (q * (int(a) * int(x) % P) + int(d)) + P) // (2 * P) % q for a, x, d in zip(LIFT, share, e)]
    want(f"{t} of {n}: on 2,816 values the rounding is the rounded quotient of Lift", quotient == lift(share, e).tolist())
    for name, audited, few in (("plain", 32, 1), ("packed", 8, 3)):
        pairs, b = 32 + audited, bound(audited, f)
        run = {k: v[:pairs] for k, v in run.items()}
        own, place = run["own"], np.arange(pairs)[:, None]
        one = lambda k, size: (place == 0) * (np.arange(2816) == k) * size
        spread = {c: along(own, c * b / math.sqrt(audited)) for c in (0.5, 0.75, 1)}
        errors = [0 * own, one(100, 2 * b + 1), one(2000, q // 2), (place == 0) * along(own, 8 * b), along(own, 8 * b)]
        got = audit(run, f, audited, errors + [np.where(place < few, along(own, 7.9 * b), spread[0.5]), *spread.values()])
        print(f"  {t} of {n}, {name}: {audited} of {pairs} pairs are audited, B_a = {b}")
        want(f"control: with no error {got[0, 0]} audits pass", got[0, 0] == 200)
        for k, what in ((1, "2 B_a + 1 on one coefficient"), (2, "(q - 1) / 2 on one coefficient"), (3, "norm 8 B_a, along the cheaters' dithers")):
            want(f"an error on one pair, {what}: {got[k, 0]} pass, {got[k, 1]} of them with this pair opened",
                 got[k, 1] == 0 and abs(got[k, 0] / 200 - 32 / pairs) < 0.1)
        edge = lost(own, errors[4], rest)
        want(f"the error of norm 8 B_a on all pairs: {got[4, 0]} pass; an attempt that carries it loses {edge.mean():.2f}% +- {edge.std() / len(edge) ** 0.5:.2f} of its chance", got[4, 0] == 0)
        loss = {c: lost(own, err, rest).mean() for c, err in spread.items()}
        for c, (passed, _) in zip(spread, got[6:]):
            print(f"    errors on all pairs, of norm {c:.2f} B_a over the audited ones: {passed} pass, and the attempts lose {loss[c]:.3f}% of their chance")
        want("the least of these passes 19 audits of 20 or more, and the largest under one in four", got[6, 0] >= 190 and got[8, 0] < 50 and max(loss.values()) < 0.01)
        mixed = (few * lost(own, along(own, 7.9 * b), rest).mean() + (32 - few) * loss[0.5]) / 32
        want(f"norm 7.9 B_a on {few} of the pairs and the least of these on the rest: {got[5, 0]} pass, {got[5, 1]} with the first pair opened,"
             f" and then the attempts lose {mixed:.3f}%", got[5, 1] == 0 and 80 <= got[5, 0] <= 120 and mixed < 0.03)
    noise = np.rint(draw.normal(0, sd, gaps.shape)).astype(np.int64)
    stand = [verifies(gaps, noise + (np.arange(1536) == 720) * size) for size in (0, 2 * bound(32, f) + 1, G2, 2 * G2, 3 * G2, q // 2)]
    want(f"of {len(gaps)} responses the hints mend {', '.join(map(str, stand))} at an error on one coefficient of the second part of"
         " 0, 2 B_a + 1 (plain), gamma_2, 2 gamma_2, 3 gamma_2 and (q - 1) / 2", stand[0] > 280 and stand[1] > 280 and stand[5] == 0)

print("6. Opening a rounding that serves an attempt, at 86 of 128")
powers = np.array([pow(1753, k, q) for k in range(512)])
points = np.outer(2 * np.arange(256) + 1, np.arange(256))
there, back = powers[points % 512], powers[-points.T % 512] * pow(256, -1, q) % q
s1, c = draw.integers(-4, 5, (5, 256)), np.zeros(256, np.int64)
c[draw.choice(256, 49, replace=False)] = draw.choice([-1, 1], 49)
x = np.rint(draw.normal(0, math.sqrt(VAR), 2816)).astype(np.int64)
public = lift((x - run["x"][0]) % P, 0)  # step 7 of Algorithm 5, for an attempt on the first pair
y = (run["y"][0] + run["sent"][0] + public) % q
off = (y - np.rint(x / TWICE + run["e"][0] / P).astype(np.int64) + q // 2) % q - q // 2
want(f"the nonce modulo q is x / 2g plus the dithers, up to {np.abs(off).max()}", np.abs(off).max() <= f + 2)
z = (y[:1280].reshape(5, 256) + np.array([times(c, s) for s in s1])) % q
inverse = np.array([pow(int(v), -1, q) for v in there @ (c % q) % q])


def solved(opened):
    """The coefficients of s1 that come out right from z, c, the public rounding and the sum of the opened roundings of one pair."""
    rest = (z - (opened + public)[:1280].reshape(5, 256)) % q
    guess = (back @ (there @ rest.T % q * inverse[:, None] % q) % q).T
    return int((guess == s1 % q).sum())


want(f"its rounding and the released z give {solved(run['rounded'][0])} of the 1,280 coefficients of s1", solved(run["rounded"][0]) == 1280)
want(f"control: the rounding of another pair gives {solved(run['rounded'][1])}", solved(run["rounded"][1]) < 5)
if failed:
    raise SystemExit("a check failed")
