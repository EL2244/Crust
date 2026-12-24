"""Frazil if cheaters could name the known pieces of scaled values (proofs/frazil.md, sections 4 and 5).

Run:  python3 attacks-frazil-named-pieces.py   (about five minutes on four cores)

Left out: known pieces are values of F under the name of the batch. The f cheaters then name all pieces but one of the mask of a kit, with the coins of their roundings, and in two rounds also of the first value of gamma.
The piece 1 with the largest coin errs by one step up, the largest piece with the coin 0 by one step down, and the piece 0 with the coin 0 by none. So the cheaters move the test round its circle, as far as the number of pieces allows. They put the upper end of the test,
where it wraps to the far end, at the middle of the log-ratios. Released responses then lean along the shift, and the coordinator averages the second part w - (Az - ct) against the challenges.
Values at full size, by _frazil_values.py. Batches, messages and hashes are ideal. The control draws all pieces from F.
"""
from math import comb

from _frazil_values import *

bad, KEY = [], Key(np.random.default_rng(81))
ROWS = {"17 of 25 beside 8, two rounds": (25, 8, Consts(2, 8, 12, 17, 1081575)), "25 of 25 beside 12, three rounds": (25, 12, Consts(3, 12, 18, 25, 5200300, 13)),
        "17 of 25 beside 8, three rounds": (25, 8, Consts(3, 8, 12, 17, 1081575))}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


@njit
def releases(s, count, key, tab, coin, test, sizes, errors, dev):
    """Runs attempts up to this many releases. Gives the attempts, the sums of z2 c* and of cc*, and the sum of <z2, c s2> / |c s2|^2, which only the report reads."""
    level, G, primes, inv, last, low, k0 = test
    x, nu, at, sign, auto = np.zeros(2816, np.int16), np.zeros(2816, np.int16), np.zeros(49, np.int64), np.zeros(49, np.int32), np.zeros(128, np.int64)
    e, z, wide, back = np.zeros(1536), np.zeros(1536, np.int32), np.zeros((6, 768), np.int32), np.zeros(1536, np.int32)
    sums, autos, tried, done, lean = np.zeros(1536), np.zeros(128), 0, 0, 0.0
    while done < count:
        tried += 1
        nonce(s, tab[0], tab[1], x)
        admitted(s, at, sign, auto)
        turn(at, sign, key, nu, False)
        o, lo, hi = kit(s, coin[0], coin[1], coin[2], coin[3], G)
        share = number(x, nu) / sizes[0] + weight(nu) / sizes[1] + (o - lo) / 2.0 ** 22 - errors[tried % len(errors)]
        if bit(o, hi, index(share, level, G, primes, inv, last), low, G, k0):
            normals(s, e)
            along = size = 0.0
            for i in range(1536):
                z[i] = np.int32(np.rint(sizes[2] * x[1280 + i] + dev[tried % len(dev), 1280 + i] * e[i])) + nu[1280 + i]
                along += float(z[i]) * nu[1280 + i]
                size += float(nu[1280 + i]) ** 2
            unroll(z, wide)
            turn(at, sign, wide, back, True)
            sums += back
            autos += auto
            lean += along / size
            done += 1
    return tried, sums, autos, lean


def aim(C):
    """The numbers of pieces that err by one step, for the mask and for gamma, and the share of the circle by which they move the test."""
    want = C.up / 2 ** 40 + (C.k0 + 1) / C.G + (2.5 / C.last if C.form == 2 else 0)
    mask = min(C.pieces - 1, round(want * 2 ** RING))
    one = lambda m, to: 1 - to / m      # the size of both errors
    more = min(C.pieces - 1, round((want - mask * one(C.m0, 2 ** RING) / 2 ** RING) * C.m0 / (49 * one(C.P, C.m0)))) if C.form == 2 else 0
    return mask, more, mask * one(C.m0, 2 ** RING) / 2 ** RING + (49 * more * one(C.P, C.m0) / C.m0 if more else 0), want


def drawn(C, seed):
    """Known errors of 16 kits whose pieces come from F, as shares of the circle."""
    rng, out = np.random.default_rng(seed), []
    error = lambda m, to: (lambda x: float((scaled(x, m, to, rng.integers(0, m, len(x))) - x * (to / m)).sum()))(rng.integers(0, m, C.pieces - 1))
    for _ in range(16):
        out.append(error(C.m0, 2 ** RING) / 2 ** RING - (7450 ** .5 * error(C.P, C.m0) / C.m0 if C.form == 2 else 0))      # all weights of T on one value of gamma
    return np.array(out)


def job(a):
    row, named, i, count = a
    N, f, C = ROWS[row]
    errors = np.array([aim(C)[2]]) if named else ERRORS[row]
    return releases(state(row, named, i), count, unrolled(KEY.s, np.int16), tables(C), coins(C), test(C), np.array([2.0 ** C.n, 2.0 * C.k1 * Q, C.d2]), errors, deviations(C, N, f))


def estimate(sums, autos):
    """s2 up to a factor by least squares, and the factor from the known spread of its coefficients."""
    whole = np.concatenate([autos, [0], -autos[:0:-1]])
    got = (np.fft.ifft(np.fft.fft(sums.reshape(6, 256) * TW) / np.fft.fft(whole * TW)) * TW.conj()).real.ravel()
    g = sqrt((got ** 2).mean() / (20 / 3))
    for _ in range(8):
        r = np.clip(np.rint(got / g), -4, 4)
        g = got @ r / (r @ r)
    return got / g


def play(row, named, top):
    """Gives for each power of two of releases up to the top the wrong ones among the best 1,280 coefficients of s2, then the pass rate, the lean, and whether the key signs."""
    parts = spread(job, [(row, named, i, 2 ** (top - 6)) for i in range(64)])
    wrong = []
    for k in (8, 16, 32, 64):
        got = estimate(sum(p[1] for p in parts[:k]), sum(p[2] for p in parts[:k]))
        best = np.argsort(abs(np.clip(got, -4, 4) - np.rint(np.clip(got, -4, 4))), kind="stable")[:1280]
        wrong.append(int((np.rint(np.clip(got, -4, 4)) != KEY.s[1280:])[best].sum()))
    return wrong, 2 ** top / sum(p[0] for p in parts), sum(p[3] for p in parts) / 2 ** top, signs(KEY, from_s2(KEY, got)[0])


def agree(row):
    """The largest gap, in nats, between the number in floats and on integers, in 300 attempts with the named pieces."""
    C, rng, s, gap = ROWS[row][2], np.random.default_rng(3), state("agree", row), 0
    mask, more, moved, _ = aim(C)
    named = [(mask, 1, C.m0 - 1)], [(more, C.P - 1, 0)]
    at, sign, auto = np.zeros(49, np.int64), np.zeros(49, np.int32), np.zeros(128, np.int64)
    for _ in range(300):
        x, c = C.nonce(rng), np.zeros(256, np.int64)
        admitted(s, at, sign, auto)
        c[at] = sign
        nu, (o, lo, _) = times(c, KEY.s), kit(s, *coins(C), C.G)
        share = number(x, nu) / 2.0 ** C.n + weight(nu) / (2.0 * C.k1 * Q) + (o - lo) / 2.0 ** 22 - moved
        gap = max(gap, abs((share - exact(C, KEY, x, c, auto, o, lo, named, rng) + .5) % 1 - .5) * C.L)
    return gap


def summed(C):
    """Three rounds: the lean under named pieces, by a sum over normal log-ratios, gaps to the next cell and low coins, with the wrap of the verdict bit."""
    dev, cell, part = sqrt(49 * KEY.gam[0] / C.var) / C.d1, C.L / C.G, (np.arange(48) + .5) / 48
    theta, low = np.linspace(-12 * dev, 12 * dev, 12001), np.exp(-part * cell) / np.exp(-part * cell).sum()
    mass = 0
    for gap in part:
        k = np.floor(part[:, None] - gap - (C.lam - theta - aim(C)[2] * C.L) / cell).astype(int)
        mass = mass + low @ np.exp(cell * np.minimum((k - C.k0 - 1) % C.G + C.k0 + 1 - C.G, 0))
    mass = mass * np.exp(-(theta + dev ** 2 / 2) ** 2 / (2 * dev ** 2))
    return 1 - ((theta * mass).sum() / mass.sum() + dev ** 2 / 2) / dev ** 2


ERRORS = {row: drawn(x[2], 7) for row, x in ROWS.items()}
job((next(iter(ROWS)), True, 0, 1))
print("How far known pieces move the test, in nats: named; the move that puts the wrap at the middle of the log-ratios | pieces from F in 16 kits, in two rounds at the largest weights; the margin")
for row, (N, f, C) in ROWS.items():
    mask, more, moved, want = aim(C)
    check(f"{row}: {moved * C.L:.2f}; {want * C.L:.2f} | at most {abs(ERRORS[row]).max() * C.L:.4f}; {C.margin:.4f}", moved * C.L > 20 * C.margin > 20 * abs(ERRORS[row]).max() * C.L)
small = {(N, f): Consts(3, f, f + 1, 2 * f + 1, comb(N, f)) for N, f in ((4, 1), (7, 2), (10, 3), (9, 4), (13, 4), (13, 6), (17, 8), (19, 6))}
check("three rounds, the largest named move over the margin: " + ", ".join(f"{aim(C)[2] * C.L / C.margin:.3f} among {N} beside {f}" for (N, f), C in small.items()) + "; the summed lean below stays under 2^-19 in these",
      all(abs(summed(C)) < 2 ** -19 for C in small.values()))
print("Wrong ones among the best 1,280 coefficients of s2, as the releases double three times. The lean is the mean of z2 along c s2, in multiples of c s2")
for row, top in zip(ROWS, (22, 21)):
    check(f"{row}: the number in floats lies within 2^-15 nat of the number on integers in 300 attempts", agree(row) < 2 ** -15)
    wrong, rate, lean, forged = play(row, True, top)
    check(f"   named pieces, 2^{top - 3} to 2^{top} releases: {wrong}; pass rate {rate:.2f}, lean {lean:.0f}, the key signs: {forged}", forged and wrong[0] > 50)
    wrong, rate, none, forged = play(row, False, top)
    check(f"   control, pieces from F: over 1,000 each time: {min(wrong) > 1000}; pass rate {rate:.2f}, lean under 0.1: {abs(none) < .1}, the key signs: {forged}", min(wrong) > 1000 and abs(none) < .1 and not forged)
check(f"a sum over normal log-ratios gives the lean {summed(ROWS[row][2]):.1f} for the last row", abs(summed(ROWS[row][2]) / lean - 1) < .05)
N, f, C = ROWS["17 of 25 beside 8, three rounds"]
lean, noise = summed(C), C.vars[1] * C.d2 ** 2 + (deviations(C, N, f)[:, 1280:] ** 2).mean()
print(f"     and 2^{log2(lean):.0f} at 17 of 25 beside 8 in three rounds, so about 2^{log2(noise / (49 * (0.17 * lean) ** 2)):.0f} releases for a deviation of 0.17 in each estimate of s2 (computed)")
sys.exit(1 if bad else 0)
