#!/usr/bin/env python3
"""The base transfer with a tossed key (proofs/nunatak-ot.md, section 3; specs/nunatak-ot.md, section 4): the chance that a decryption fails, and the bytes of a run.

Run: python3 base_ot_terms.py   (numpy, under a minute)

With a key p = A's + e, coefficient j of Decompress(v) - s^T Decompress(u) is round(q/2) m_j plus the error e^T r + e2 + dv - s^T (e1 + du), where du and dv are
the errors of compression. Part 1 takes du and dv as the errors on uniform values, independent of all else. The error is then a sum of 2,818 independent terms, and its
tail is a convolution, computed in floating point under an exponential tilt. It then takes dv at its largest and prices the NTT slots at which r vanishes,
as the proof does. Part 2 sets the same convolution beside real encryptions, at bounds that a sample reaches.
"""
import math
import sys

import numpy as np

q, HALF, K, L, SIZE = 8380417, 4190209, 6, 5, 2**22
KEY, ENC = np.arange(-36, 36), np.arange(-22, 32)
compress = lambda x, d: (x * 2**(d + 1) + q) // (2 * q) % 2**d
decompress = lambda y, d: (q * y + 2**(d - 1)) >> d
centred = lambda x: (x + q // 2) % q - q // 2
reads_one = lambda w: (w >= q // 4 + 1) & (w <= 3 * q // 4)
bad = []


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text)
    bad.extend([] if holds else [text])


def law(values, weights=None):
    """The distinct values with their chances."""
    v, at = np.unique(values, return_inverse=True)
    p = np.bincount(at.ravel(), weights=None if weights is None else weights.ravel())
    return v, p / p.sum()


def rounding(d):
    x = np.arange(q, dtype=np.int64)
    return law(centred(decompress(compress(x, d), d) - x))


def terms(du, dv):
    """The laws of a product in e^T r, of a product in s^T (e1 + du), of e2 and of dv."""
    v, p = rounding(du)
    v, p = law(np.add.outer(v, ENC), np.repeat(p[:, None], len(ENC), 1))
    return law(np.outer(KEY, ENC)), law(np.outer(KEY, v), np.tile(p, (len(KEY), 1))), law(ENC), rounding(dv)


def counts(j):
    """How often each term enters coefficient j with each sign. Products that pass X^256 change their sign."""
    return {(0, 1): K * (j + 1), (0, -1): K * (255 - j), (1, -1): L * (j + 1), (1, 1): L * (255 - j), (2, 1): 1, (3, 1): 1}


def moments(laws, side, t):
    """The log of the mean of exp(t side x) for each signed term x."""
    return {(i, s): math.log(np.sum(laws[i][1] * np.exp(t * side * s * laws[i][0]))) for i, s in counts(0)}


def best_tilt(laws, side, bound, j):
    """The t that makes Chernoff's bound least, and the bound in bits."""
    f = lambda t: (lambda m: sum(n * m[k] for k, n in counts(j).items()) - t * bound)(moments(laws, side, t))
    lo, hi = 0.0, 4e-4
    for _ in range(40):
        a, b = lo + 0.382 * (hi - lo), lo + 0.618 * (hi - lo)
        lo, hi = (lo, b) if f(a) < f(b) else (a, hi)
    return lo, f(lo) / math.log(2)


def tails(laws, side, bound, t):
    """log2 of the chance that side times the error is at least bound, at each place. The tilted sum has its mass well inside one period of SIZE values, and
    mass from outside only adds to the result. Frequencies at which the products alone are under exp(-300) are left out."""
    m, logs = moments(laws, side, t), {}
    for i, s in m:
        v, p = laws[i]
        a = np.zeros(SIZE)
        np.add.at(a, side * s * v % SIZE, p * np.exp(t * side * s * v - m[i, s]))
        logs[i, s] = np.fft.rfft(a)
    size = lambda i: np.log(np.maximum(np.maximum(abs(logs[i, 1]), abs(logs[i, -1])), 1e-300))
    keep = np.flatnonzero(256 * K * size(0) + 256 * L * size(1) > -300)
    logs = {k: np.log(f[keep]) for k, f in logs.items()}
    w, x = np.zeros(SIZE), np.arange(SIZE // 2)
    w[(bound + x) % SIZE] = np.exp(-t * x)
    w = np.conj(np.fft.rfft(w)[keep]) * np.where(keep == 0, 1, 2) / SIZE
    out = []
    for j in range(256):
        n = counts(j)
        inside = np.sum(np.exp(sum(c * logs[k] for k, c in n.items())) * w).real
        out.append((sum(c * m[k] for k, c in n.items()) - t * bound + math.log(inside)) / math.log(2))
    return np.array(out)


def both(laws, up, down, scale=1.0):
    """The chance at each place that the error is at least up or at most -down."""
    return sum(2.0**tails(laws, side, b, scale * best_tilt(laws, side, b, 127)[0]) for side, b in ((1, up), (-1, down)))


print("1. A failure of decryption, on uniform errors of compression")
x = np.arange(q)
ends = []
for bit in (0, 1):
    wrong = centred(x[reads_one(x) != bool(bit)] - bit * HALF)
    ends.append((int(wrong[wrong > 0].min()), int(-wrong[wrong < 0].max())))
print("   a bit 0 fails from an error of %d up or of -%d down, and a bit 1 from %d or -%d" % (*ends[0], *ends[1]))
UP, DOWN = min(e[0] for e in ends), min(e[1] for e in ends)
LAWS = terms(14, 5)
p = both(LAWS, UP, DOWN)
print("   one coefficient: 2^%.2f, 2^%.2f and 2^%.2f at places 0, 127 and 255; all places from 2^%.2f to 2^%.2f" % (*np.log2(p[[0, 127, 255]]), np.log2(p.min()), np.log2(p.max())))
check("each place is under 2^-233.4, and so under 2^-228", p.max() < 2**-233.4)
check("one ciphertext fails with at most 2^%.1f, and one of the two of a transfer with at most 2^%.1f, under 2^-220" % (np.log2(p.sum()), np.log2(2 * p.sum())), 2 * p.sum() < 2**-220)
gap = max(np.abs(np.log2(both(LAWS, UP, DOWN, s) / p)).max() for s in (0.97, 1.03))
check("tilts that are 3% smaller or larger give the same figures within 0.001 bits", gap < 1e-3)
chernoff = math.log2(sum(2**best_tilt(LAWS, side, b, 127)[1] for side, b in ((1, UP), (-1, DOWN))))
check("Chernoff's bound, with no convolution, lies above at place 127: 2^%.2f" % chernoff, chernoff > np.log2(p[127]))
top = int(abs(LAWS[3][0]).max())
SURE = (*LAWS[:3], (np.array([0]), np.array([1.0])))
sure = both(SURE, UP - top, DOWN - top)
check("with dv at its largest, %d: a place fails with at most 2^%.2f and one ciphertext with 2^%.2f" % (top, np.log2(sure.max()), np.log2(sure.sum())), sure.sum() < 2**-220.1)
whole, step = 0.0, -math.inf
for side, b in ((1, UP - top), (-1, DOWN - top)):
    t = best_tilt(SURE, side, b, 127)[0]
    m = moments(SURE, side, t)
    whole += sum(math.exp(sum(n * m[k] for k, n in counts(j).items()) - t * b) for j in range(256))
    step = max(step, sum(n * (t * abs(SURE[i][0]).max() - min(m[i, 1], m[i, -1])) for i, n in ((0, K), (1, L))) / math.log(2))
slot = step + 8 - K * math.log2(len(ENC))
extra = whole * 2**slot / (1 - 2**slot)
check("slots where r vanishes: Chernoff 2^%.2f, up %.2f bits and down %.2f for each slot, 2^%.2f in all; the sum is under 2^-220" % (math.log2(whole), step, step - slot, math.log2(extra)), sure.sum() + extra < 2**-220)
worse = both(terms(13, 5), UP, DOWN)
check("control: with u at 13 bits a coefficient fails with 2^%.1f, and a transfer misses 2^-220" % np.log2(worse.max()), worse.min() > 2**-220)

print("2. Real encryptions, each under a key of its own")
TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
forward = lambda a: np.fft.fft(a * TWIST, axis=-1)
back = lambda f: np.rint((np.fft.ifft(f, axis=-1) / TWIST).real).astype(np.int64)


def times(big, small, how):
    """Sums of products modulo X^256 + 1 and q, of values below q and small values. The halves of 12 bits keep each sum exact."""
    s = forward(small)
    return (back(np.einsum(how, forward(big % 4096), s)) + 4096 * back(np.einsum(how, forward(big // 4096), s))) % q


def errors(rng, a, n, du, dv):
    draw = lambda v, *shape: rng.choice(v, size=(n, *shape, 256))
    s, e, r, e1, e2, m = draw(KEY, L), draw(KEY, K), draw(ENC, K), draw(ENC, L), draw(ENC), draw(np.arange(2))
    key = (times(a, s, "klx,nlx->nkx") + e) % q
    u = compress((times(a, r, "klx,nkx->nlx") + e1) % q, du)
    v = compress((times(key, r, "nkx,nkx->nx") + e2 + HALF * m) % q, dv)
    w = (decompress(v, dv) - times(decompress(u, du), s, "nlx,nlx->nx")) % q
    return centred(w - HALF * m), reads_one(w) != m


rng, RUNS = np.random.default_rng(1), 16000
a = rng.integers(0, q, size=(K, L, 256))
one, two = rng.integers(0, q, size=256), rng.choice(KEY, size=256)
plain = [sum((1 if i <= j else -1) * int(one[i]) * int(two[(j - i) % 256]) for i in range(256)) % q for j in range(256)]
check("the product by transforms equals the product term by term", plain == list(times(one[None], two[None], "nx,nx->nx")[0]))
for du, laws, label in ((14, LAWS, ""), (13, LAWS, "control: u at 13 bits against the figures for 14: ")):
    runs = [errors(rng, a, 1000, du, 5) for _ in range(RUNS // 1000 if du == 14 else 1)]
    err, failed = np.concatenate([r[0] for r in runs]), sum(int(r[1].sum()) for r in runs)
    rows = []
    for bound in (300000, 400000, 500000):
        per = (abs(err) >= bound).sum(axis=1)
        seen, sd, due = per.mean() / 256, per.std() / 256 / math.sqrt(len(per)), both(laws, bound, bound).mean()
        rows.append((bound, int(per.sum()), seen, sd, due))
    near = all(abs(seen - due) < 4 * sd for _, _, seen, sd, due in rows)
    text = "; ".join("%d: %d, a share %.3g +- %.1g against %.3g" % r for r in rows)
    check("%s%d ciphertexts, %d bits wrong; errors of at least %s" % (label, len(err), failed, text), near == (du == 14) and (failed == 0 or du != 14))

print("3. Bytes of a run of 256 transfers, by the steps of the specification")
up = lambda bits: -(-bits // 8)
hit = lambda c: 1 - math.comb(8192 - c, 200) / math.comb(8192, 200)
known = [8192 // 2**level * hit(2**level) for level in range(14)]
nodes = sum(2 * above - below for below, above in zip(known, known[1:]))
keys, answers = 256 * 2 * up(23 * 256 * K), 256 * 2 * (up(14 * 256 * L) + up(5 * 256))
proof = 32 + 48 + up(23 * 7 * (1024 + 2047 + 2047)) + 200 * (up(23 * 534) + 48) + 2 + 48 * nodes
print("   keys %d, ciphertexts %d, three seeds 96; commitment, tests and columns %.0f, with %.0f nodes in the mean" % (keys, answers, proof, nodes))
print("   the pair sends %.2f MB, of which the proof takes %.2f" % ((keys + answers + 96 + proof) / 1e6, proof / 1e6))
fixed = round(keys + proof - 48 * nodes)
check("the receiver's bytes beside the nodes and the sender's are the totals of section 4 of the specification: %d and %d" % (fixed, answers + 96), (fixed, answers + 96) == (2680874, 1228896))
check("control: with salts of 32 bytes in place of 48 the first is not", fixed - 200 * 16 != 2680874)
sys.exit(1 if bad else 0)
