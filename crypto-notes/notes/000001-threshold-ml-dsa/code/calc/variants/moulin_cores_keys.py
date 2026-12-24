"""Key generation, samplers and the joined bound of Serac (proofs/serac-keys.md).

Run:  python3 moulin_cores_keys.py              (under a minute)
      python3 moulin_cores_keys.py --controls   takes pieces of 27 bits, a mask on 48 bits and three places for a coefficient;
                                                the five marked checks must then fail

Part 2 runs the conversion on real points for five holders, in two prime fields and a Galois ring, and the key test on values.
"""
import contextlib
import io
import random
import sys
from itertools import combinations
from math import ceil, comb, exp, log, log2, pi, sqrt
from pathlib import Path

import numpy as np

HERE, WRONG, bad = Path(__file__).resolve().parent, "--controls" in sys.argv, []
q = 8380417
P, BITS, TOP, CAP0, CAP1 = 330 * 2 ** 17 * q + 1, 27 if WRONG else 26, 256 if WRONG else 329, 9125, 10212485
space = {"__file__": str(HERE / "seed_engine_costs.py"), "__name__": "x"}
args, sys.argv = sys.argv, sys.argv[:1]
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_engine_costs.py").read_text().split("class Cores")[0], space)
batch, blocks, values = space["batch"], space["blocks"], space["values"]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


print("1. Constants")
third, n0 = (P - 1) // 3, comb(25, 12)
d = pow(3, -1, third)
w = next(x for x in (pow(g, third, P) for g in range(2, 99)) if x != 1)
root = min((w - w * w) % P, (w * w - w) % P)
check(f"3 divides P - 1 once; the exponent of the cube root is {d:,}, and {root:,} squares to -3", third % 3 and (root * root + 3) % P == 0)
check(f"marked: {n0:,} pieces of {BITS} bits and a coefficient span less than P (room for {(P - 9) // 2 ** BITS:,})", n0 * (2 ** BITS - 1) + 8 < P)
kappa = 1280 * log(1 + 8 / 2 ** 26) + 2 * log(P / (TOP * 2 ** 40))
check(f"marked: the factor of a key generation is {exp(kappa):.4f}, or {kappa / log(2):.4f} bit", TOP * 2 ** 40 <= P and exp(kappa) < 1.0044)
p = 329 / 512
print(f"   fewer than two of twelve candidates pass: {(1 - p) ** 12 + 12 * p * (1 - p) ** 11:.1e}; the largest sum of squares is 2^{log2(127 * 20480 ** 2):.1f}")

print("2. A run on points, five holders with two corrupt, and the key test on values")
rng, N, f, M17 = random.Random(1), 5, 2, 2 ** 17


def mul(a, b):      # GR(2^17, 3) on x^3 = x + 1 read modulo 2 (x^3 + x + 1)
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] += a[i] * b[j]
    for i in (4, 3):
        c[i - 2], c[i - 3] = c[i - 2] - c[i], c[i - 3] - c[i]
    return tuple(x % M17 for x in c[:3])


def inv(a):      # the unit group has order 7 * 8^16
    r, e = (1, 0, 0), 7 * 8 ** 16 - 1
    while e:
        r, a, e = mul(r, a) if e & 1 else r, mul(a, a), e >> 1
    return r


class Ring:
    def __init__(s, m):
        s.m, s.pt = m, [None] + ([(j & 1, j >> 1 & 1, j >> 2) for j in range(1, N + 1)] if m == M17 else list(range(1, N + 1)))
        s.mul, s.inv = (mul, inv) if m == M17 else (lambda a, b: a * b % m, lambda a: pow(a, -1, m))
        s.sub = (lambda a, b: tuple((x - y) % m for x, y in zip(a, b))) if m == M17 else (lambda a, b: (a - b) % m)
        s.lift = (lambda x: (x % m, 0, 0)) if m == M17 else (lambda x: x % m)

    def weight(s, zeros, one, at):      # the polynomial with these zeros and the value 1 at one, read at a point
        r = s.lift(1)
        for z in zeros:
            r = s.mul(r, s.mul(s.sub(at, z), s.inv(s.sub(one, z))))
        return r

    def share(s, pieces):
        out = {}
        for j in range(1, N + 1):
            x = s.lift(0)
            for U, v in pieces.items():
                x = s.sub(x, s.mul(s.lift(-v), s.weight([s.pt[l] for l in U], s.lift(0), s.pt[j])))
            out[j] = x
        return out

    def open(s, pts):
        x = s.lift(0)
        for j, v in pts.items():
            x = s.sub(x, s.mul(s.mul(s.lift(-1), v), s.weight([s.pt[l] for l in pts if l != j], s.pt[j], s.lift(0))))
        return x


FP, FQ, GR, sets = Ring(P), Ring(q), Ring(M17), list(combinations(range(1, N + 1), f))
lift = lambda e: e - P if e >= P - 4 else e
seen, good = [0] * 9, 0
for _ in range(300):
    trits = []
    for _ in range(2):
        a, m = (FP.share({U: rng.randrange(P) for U in sets}) for _ in range(2))
        e2 = FP.open({j: (a[j] * a[j] - m[j]) % P for j in a})
        a2 = {j: (m[j] + e2) % P for j in a}
        c = pow(FP.open({j: a[j] * a2[j] % P for j in a}), d, P)
        trits.append({j: (a[j] * pow(c, -1, P) - a2[j] * pow(c, -2, P)) * pow(root, -1, P) % P for j in a})
    s = {j: (3 * trits[0][j] + trits[1][j]) % P for j in a}
    r = {U: rng.randrange(2 ** BITS) for U in sets}
    rp = FP.share(r)
    e = lift(FP.open({j: (s[j] + rp[j]) % P for j in (1, 3, 4)}))
    v = lift((FP.open(s) + 4) % P) - 4
    sq, sr = ({j: R.sub(R.lift(e), x) for j, x in R.share(r).items()} for R in (FQ, GR))
    seen[v + 4] += 1
    good += FQ.open({j: sq[j] for j in (2, 4, 5)}) == v % q and GR.open({j: sr[j] for j in (1, 2, 5)}) == (v % M17, 0, 0)
check(f"{good} of 300 coefficients have one value in [-4, 4] modulo P, q and 2^17; counts {seen}", good == 300 and min(seen) > 15)
most = n0 * (2 ** BITS - 1)
check("marked: with all pieces at their largest among 25 holders the lift returns each coefficient", all(lift((v + most) % P) - most == v for v in range(-4, 5)))
test = lambda y, cap, r: (lambda D: (r <= D) - (r < (D - cap) % P) + (D < cap))((y + r) % P)
R = np.random.default_rng(2)
x, tw = R.integers(-4, 5, (3000, 5, 256)), np.exp(1j * np.pi * np.arange(256) / 256)
G = np.rint((np.fft.ifft((abs(np.fft.fft(x * tw)) ** 2).sum(1)) * tw.conj()).real).astype(np.int64)
Y = [(int(g[0]), int((g[1:128] ** 2).sum())) for g in G] + [(CAP0 + i, CAP1 + j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
masks = lambda: rng.choice([rng.randrange(TOP * 2 ** 40), rng.randrange(CAP1), TOP * 2 ** 40 - 1, 0])
same = sum(test(a, CAP0, masks()) * test(b, CAP1, masks()) == (a <= CAP0 and b <= CAP1) for a, b in Y)
edge = all(test(y, CAP1, r) == (y <= CAP1) for y in (0, CAP1, CAP1 + 1, 127 * 20480 ** 2) for r in (P - y - 1, P - y, P - y + CAP1 - 1, P - 1) if 0 <= r < P)
check(f"the masked test equals the key test on {same} of {len(Y)} keys and edges, also where the sum wraps; {sum(a <= CAP0 and b <= CAP1 for a, b in Y[:3000]) / 3000:.3f} pass", same == len(Y) and edge)

print("3. kB that a party sends in key generation, after the set-up of seeds: modulo P; modulo q; tags; check; all; rounds. Controls first (the streams have none)")
each = 3 if WRONG else 4                               # places for a coefficient: a kept square and an opened cube for each of two trits
tests, bare = 12 * (9 + 16 + 1) + 80 + 4 * 96 + 1 + 1, 13      # places of the key test, and those that draw neither a source nor a mask
word = 49 * 2 ** 49 / P                                # bits of stream for a value modulo P, with refused strings


def row(M, f, tags):
    """Bytes sent modulo P, modulo q, for tags and for the check; the check without its ring over P; rounds; bits of stream."""
    two, one, folds, keys = (2 * f + 1) / M, (f + 1) / M, M <= 3 * f, comb(M - 1, f)
    a = 49 / 8 * ((each * 1280 + 128 + tests) * two + (1280 + 2) * one)
    b = 23 / 8 * (each * 1536 * two + 1536 * one) + 32 * one
    c = tags * M * 256 * 11 * 23 / 8 * two
    levels = blocks(4 * 1280 + 128 * 1280 + 127 + tests)
    y = batch(M, f, 1, residues=4 * 1536 + 1536 * M * tags, flat=not folds)
    e = y["sent"] + 37 * ((values(levels) * two + one) * folds + M - 1)
    whole = (values(levels) + 1) * folds + M * (1 + folds)      # masks of the folds and blinds in the check ring over P, six values each
    drawn = word * (4 * 1280 + 128 + tests - bare + 6 * whole) + 26 * 1280 + 23 * 4 * 1536 + tags * M * 256 * 253
    known = ((M - 1) * comb(M - 2, f) + keys) * tags * (256 * 253 + 24 * 256)      # tag keys come from the sets without their owner
    return a, b, c, e, y["sent"], 2 + 16 + (len(levels) + 1) * folds + 1, keys * drawn + known + y["stream"]


window = [(x[1] + x[2] + x[4] + 1280 * 43 / 8) / 1e3 for x in (row(5, 2, 1), row(17, 8, 1), row(25, 12, 1))]      # the window enters s1 in 43 bits
check("marked: the parts modulo q, the tags and the batch give the window's printed 70, 170 and 230 kB: %.0f, %.0f, %.0f" % tuple(window), all(abs(x / y - 1) < 0.03 for x, y in zip(window, (70, 170, 230))))
built = [(row(*x), kb, rounds, slack) for x, kb, rounds, slack in (((5, 2, 1), 108, 25, 0.01), ((9, 4, 1), 141, 25, 0.01), ((10, 3, 0), 46, 19, 0.05), ((13, 4, 0), 46, 19, 0.05))]      # benchmarks/rows/serac.jsonl, bytes-key-batch and rounds-key-batch
check("marked: the totals meet the build's 108, 141, 46 and 46 kB, its set-up apart, within 1, 1, 5 and 5%, and its 25, 25, 19 and 19 rounds within one: " + ", ".join(f"{sum(x[:4]) / 1e3:.1f} in {x[5]}" for x, *_ in built),
      all(abs(sum(x[:4]) / 1e3 / kb - 1) < slack and abs(x[5] - rounds) <= 1 for x, kb, rounds, slack in built))
if WRONG:
    print(len(bad), "of 5 marked checks fail")
    sys.exit(len(bad) != 5)
for M, f, tags in ((5, 2, 1), (9, 4, 1), (17, 8, 1), (25, 12, 1), (5, 2, 0), (17, 8, 0), (25, 12, 0), (25, 8, 0), (25, 8, 1)):
    a, b, c, e, _, rounds, stream = row(M, f, tags)
    print(f"   {M}, {f}, {'tags' if tags else 'no tags'}: {a / 1e3:.1f}; {b / 1e3:.1f}; {c / 1e3:.0f}; {e / 1e3:.1f}; {(a + b + c + e) / 1e3:.0f}; {rounds}; streams {stream / 8e9:.3g} GB")

print("4. The noise: rows k, h0 | first part Chain(m; a), deviation, least | second part | draws of one signer. Then the factor over 2^67 attempts of 25 signers")
chain = [1, 6]
while len(chain) < 14:
    chain.append(7 * chain[-1] - chain[-2])


def fit(width):
    m = max(i for i in range(1, 14) if 13.2 * sqrt(sum(x * x for x in chain[:i])) < width)
    last = ceil(sqrt((width / 13.2) ** 2 - sum(x * x for x in chain[:m])))
    ws, tot, ln, low = chain[:m] + [last], 1, 0.0, 9.0
    for x in ws[1:]:
        tau = 13.2 / sqrt(1 + x * x / tot)
        ln, tot, low = ln + 2.0001 * exp(-2 * pi * pi * tau * tau), tot + x * x, min(low, tau)
    return m, last, 13.2 * sqrt(tot), ln + len(ws) * 2 ** -104.04, last <= chain[m] and low > 1.9258


worst, holds = 0, True
for k in (320, 384, 480):
    for h in range(1, 25):
        v1, v2 = (1.7 * (k * q / 2 ** 17) ** 2 + 32 * 1183 ** 2) / h, 1200 ** 2 / h
        a, b = fit(2 ** 17 * sqrt(v1)), fit(sqrt(v2))
        worst, holds = max(worst, 1280 * a[3] + 1536 * b[3]), holds and a[4] and b[4] and a[2] >= 2 ** 17 * sqrt(v1) and b[2] >= sqrt(v2)
        if (k, h) in ((320, 1), (384, 1), (480, 1), (480, 3), (480, 5), (480, 9), (480, 13)):
            print(f"   {k}, {h} | ({a[0]}; {a[1]:,}), {a[2] / 2 ** 17:.1f}, {sqrt(v1):.1f} | ({b[0]}; {b[1]}), {b[2]:.1f}, {sqrt(v2):.1f} | {1280 * (a[0] + 1) + 1536 * (b[0] + 1):,} draws")
check(f"all chains meet the conditions of the lemma; one signer's noise costs 2^{log2(worst):.1f}, and all of it 2^{log2(worst * 25) + 67:.1f} nat", holds and worst < 2 ** -89)
sig, m, cent = 40.0, 16, 5      # a small case: rounding an integer Gaussian on a finer grid is a mixture of discrete Gaussians
e = np.arange(-12000, 12001)
pe = np.exp(-e ** 2 / (2 * (m * sig) ** 2))
got = np.bincount((e + cent + 16000) // m, pe / pe.sum())
y = np.arange(len(got)) - 1000
mix = sum(np.exp(-(y - (cent - u) / m) ** 2 / (2 * sig ** 2)) for u in range(m)) / (m * sig * sqrt(2 * pi))
one = np.exp(-(y - (cent - 7.5) / m) ** 2 / (2 * sig ** 2)) / (sig * sqrt(2 * pi))
on = abs(y) < 300
check("the mixture meets the rounded draw within %.0e, and one discrete Gaussian misses it by %.0e" % (abs(got[on] / mix[on] - 1).max(), abs(got[on] / one[on] - 1).max()), abs(got[on] / mix[on] - 1).max() < 1e-9 < 1e-5 < abs(got[on] / one[on] - 1).max())

print("5. Terms of the joined bound, in bits and rounded up, at 2^67 attempts, as many kits, 2^62 batches and 2^128 calls among 25 holders")
call = 14 * (4 * 2.0 ** -256 + float(q) ** -11 + float(P) ** -6)
terms = {"calls of the engine's oracle": 128 + log2(call), "links": 62 - 190, "tests of Join and Verdict": 62 + log2(25 * 2 * (2.0 ** -256 + float(q) ** -11)), "weights of Release": 128 + log2(2.0 ** -256 + float(q) ** -11),
         "keys of wraps and locks": 128 - 250, "guesses of blinds": 68 - 250, "tags": 68 + log2(25 * (float(q) ** -11 + 2.0 ** -256)),
         "calls that guess a key of 32 bytes": 129 - 256, "private seeds": 128 + 68 + log2(25) - 384, "far end, for each key, before kappa and the factor of the noise": 68 - 167, "finite draws of the reduction": 67 + 12 - 401}
print("   " + "; ".join(f"{k} {ceil(v - 1e-9)}" for k, v in terms.items()))
sys.exit(1 if bad else 0)
