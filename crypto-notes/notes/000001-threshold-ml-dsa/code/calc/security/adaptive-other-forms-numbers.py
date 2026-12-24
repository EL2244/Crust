# Figures of proofs/adaptive-other-forms.md.
# Run: python3 adaptive-other-forms-numbers.py
import runpy
from math import ceil, comb, e, erfc, exp, lgamma, log, log2, sqrt
from pathlib import Path

model = runpy.run_path(str(Path(__file__).resolve().parent.parent / "moulin" / "three_rounds.py"))
SETS, VAR, chain = model["SETS"], model["VAR"], model["chain"]

r = lambda x: round(x, 1)
upto = lambda n, f: log2(sum(comb(n, j) for j in range(f + 1)))
lq = log2(8380417)
cells = [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]
print("control, the guesses of the tools (1.6 3.3 7.7 21.0 88.9):", [r(log2(comb(n, t - 1))) for t, n in cells],
      "; a wrong count, binom(N, T):", [r(log2(comb(n, t))) for t, n in cells])

print("three-round unaided Moulin: most bytes of the gate for one request at 3, 17, 67, 128 signers:", [32 * ceil((s - 1) / 2) for s in (3, 17, 67, 128)])
print("without the gate: T, N, set, dithers, rate of shown attempts (test, bound on z), log2 sets within 2^60 attempts, one a block of four, tail 2^-128")
for t, n, name, dither in [(17, 25, "small", "wide"), (67, 100, "large", "wide"), (67, 100, "small", "narrow"), (100, 128, "large", "wide"),
                           (128, 128, "large", "wide"), (128, 128, "large", "narrow")]:
    s1 = sqrt(VAR / (4 * SETS[name]["g"][0] ** 2) + t * chain(*SETS[name][dither][0])[0] ** 2)
    p = {"small": 0.5855, "large": 0.5293}[name] * (1 - erfc(524091.5 / s1 / sqrt(2))) ** 1280
    lam = 128 * log(2) / (2 * (p - 0.5) ** 2)
    print(" ", t, n, name, dither, round(p, 4), r(min(log2(comb(n, t - 1)), 58 - log2(lam * (n - t + 1)))) if p > 0.5 else "void")

print("Majority Moulin on lines: log2 of the cap on blocks, 52 - 2f, at f = 1, 3, 8, 26:", [52 - 2 * f for f in (1, 3, 8, 26)],
      "; real choices binom(2f, f+1) at f = 8, 33:", [r(log2(comb(2 * f, f + 1))) for f in (8, 33)])
print("Majority Moulin, all of the key at q: log2 of (f + 1) 2^-190 at f = 8, 33, 63:", [r(log2(f + 1) - 190) for f in (8, 33, 63)])
print("Helped Gyre: M, h, bits of the union, error a batch over q^8 and over q^16")
for m, h in [(25, 8), (25, 12), (100, 33), (128, 42), (127, 63)]:
    print(" ", m, h, r(upto(m, h)), r(upto(m, h) - 160), r(upto(m, h) - 160 - 8 * lq))

print("whole signer under FHE, zero-share mask: log2 e(Q + 1) at 2^20, 2^32, 2^64 messages:", [r(log2(e) + log2(2 ** k + 1)) for k in (20, 32, 64)])
print("Whiteout, binom(N, f) at f = T - 1 and f = (T - 1) // 2:", [(r(log2(comb(n, t - 1))), r(log2(comb(n, (t - 1) // 2)))) for t, n in cells])
print("small-group engine, sets of at most T - 1 among 2T - 1 at T = 2, 3:", [r(upto(2 * t - 1, t - 1)) for t in (2, 3)])
print("checked Graupel, log2 of T 2^-199.4 at T = 17, 67, 128:", [r(log2(t) - 199.4) for t in (17, 67, 128)])

print("own-key timelock, quantum, Q = depth = 2^64, each ML-KEM term at Q^2 2^-256: N, named set, adaptive, guess of the set")
root = lambda k, extra: log2(4) + 0.5 * log2((2 ** 64 + 1) * (k * 2.0 ** -128 + extra))
for n in (25, 37, 100):
    f = (n - 1) // 3
    named = root(f + 1, 4 * 2 ** 64 / 3329 ** 21)
    print(" ", n, r(named), r(root(n, 4 * 2 ** 64 * (3329.0 ** -21 + (n + 1) * 2.0 ** -256))), r(min(0, named + log2(comb(n, f + 1)))))

print("sampled lists: N, f, openings at 64 bits, bytes of an opening with one path and with two")
for n in (200, 300, 1000, 10000):
    f = (n - 1) // 3
    t = n - f
    j = next(j for j in range(1, f + 2) if comb(f, j) * 2 ** 64 <= comb(t, j))
    one = 3309 + 2000 + 48 * ceil(log2(n))
    print(" ", n, f, j, one, one + 48 * ceil(log2(t)), "a bitmap alone falls:", j <= f)


def tail(n, k, p, upper):
    terms = [lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1) + j * log(p) + (n - j) * log(1 - p)
             for j in (range(k + 1, n + 1) if upper else range(k + 1))]
    top = max(terms)
    return (top + log(sum(exp(t - top) for t in terms))) / log(2)


def repetitions(f, bits):
    p = 1 - (1 - 1 / (6.1 * (f + 1))) ** (f + 1)
    for n in range(600, 1400, 8):
        k = next(k for k in range(int(n * p), n) if tail(n, k, p, True) <= -34)
        if tail(n, k, 0.5, False) <= -bits:
            return n


print("Moulin in two rounds, control, the printed tail at 768 and 204 (2^-130):", r(tail(768, 204, 0.5, False)))
print("link: m, f, bits of the union, error a batch, more repetitions in percent")
for m, f in [(17, 8), (25, 8), (100, 33), (128, 42)]:
    print(" ", m, f, r(upto(m, f)), r(upto(m, f) - 130), round(100 * (repetitions(f, 130 + upto(m, f)) / repetitions(f, 130) - 1)))
