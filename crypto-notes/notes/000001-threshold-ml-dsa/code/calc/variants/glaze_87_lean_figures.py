"""The figures that the head of lean/Ml87/Glaze/Main.lean computes beside the claims. Some statement files under it print the same figures.

Run: python3 glaze_87_lean_figures.py   (from code/calc/variants; a few seconds)
Rows, deviations and constants are those of the statement files named at each part, in lean/Ml87/Glaze/Game/Statement unless a path is given.
Work is counted by reading the programs as they are written, at one addition for each coefficient of each piece or estimate that a sum reads.
"""
from fractions import Fraction
from math import comb, exp, log, log1p, log2, pi, sqrt

import mpmath as mp

print("1. The whole key (Row, Key): a sum of one piece for each set of T - 1 parties, less u0 on the recentred rows")
KEYS = [(17, 25, (1, 0.663), 13.63, 100), (13, 19, (1, 0.663), 10.17, 100), (17, 25, (1, 1), 13.63, 100), (13, 19, (1, 1), 10.17, 100),
        (5, 7, (1, 0.663), 3.703, None), (5, 5, (1, 0.663), 1, None), (8, 8, (1, 0.663), 1, None), (17, 17, (1, 0.663), 1, None)]
for T, N, width, piece, noise in KEYS:
    v = noise or comb(N, T - 1) * piece
    print(f"   {T} of {N}, widths {width[0]} and {width[1]}: deviations {sqrt(v) * width[0]:.2f} and {sqrt(v) * width[1]:.2f}")
print(f"   a coefficient of a key of ML-DSA-87, uniform from -2 to 2: {sqrt(2):.2f}")

print("2. Terms of the bounds (Whole, Engine, All, Closed, KeyGen, Generated, WiredClaims, WiredEngine; Moulin/Engine/Simulator and JointTest/Statement/Core in lean/Ml87/Glaze)")
call, first, rate = 191.8, 130.7, 75.77
print(f"   the argument at 2^23 calls: 2^{23 - call:.1f}; 2^64 runs of the engine: 2^{64 - first:.1f}; the term for first steps leads while Q <= 2^{call - first:.1f} Qr")
print(f"   the engine's factor: {exp(2 ** (64 - rate)):.4f} at 2^64 runs, 2^{2 ** (80 - rate) / log(2):.1f} at 2^80, 2^{2 ** (83 - rate) / log(2):.1f} at 2^83")
print(f"   its lattice advantages at 2^64 runs: 2^{log2(32 * 25 + 2 * 2**64 * (25 + 3)):.1f} with 25 honest parties, 2^{log2(8192 + 262 * 2**64):.1f} on real messages")
step, steps = log2(2**30 + 2**23) - call, (1 + 1 + 1 + 6) * (25 - 17 + 1)  # start, deal, seal and steps 3 to 8, for each of m honest parties
print(f"   a step under generated keys, at 2^30 + 2^23 calls for each of 1, 2 and 4 moves: R 2^{step:.2f}, R 2^{step + 1:.2f}, R 2^{step + 2:.2f};"
      f" {steps} steps at 17 of 25: R 2^{step + log2(steps):.2f}; at 2^180 calls the bound passes 1 from R = 2^{call - 180:.1f}")
print("   the cap on the pick loop over 2^72 attempts, in bits: " + ", ".join(f"{-2**72 * log1p(-exp(-L / 1025)) / log(2):.3g} at {L:,} rounds" for L in (57000, 51500, 2**15)))
print("   whole factors at R = 1.1 (Closed), at T = N and with 0.04 bit for the grid, rounded up: "
      + ", ".join(f"2^{-(-(b + g + log2(1.1)) * 100 // 1) / 100:.2f}" for g in (0, 0.04) for b in (0.41, 0.53)))

print("3. The published form of SelfTargetMSIS (lean/Ml87/Glaze/Common/Ladder/Statement/OneOracle), and SampleInBall on 256 bytes")
price = lambda n: log2(Fraction((n + 2) ** 2, 2**512) + Fraction(n + 3, 2**331))
print(f"   its price: 2^{price(2**128):.1f} at 2^128 calls, 2^{price(2**180):.1f} at 2^180")


def runs_out(tau, size=248):
    """The exact chance that the bytes after the eight for signs do not place all tau coefficients. Position i takes a byte of at most i."""
    left = [Fraction(1)] + [Fraction(0)] * tau
    for _ in range(size):
        left = [x * (Fraction(255 - i, 256) if j < tau else 1) + (left[j - 1] * Fraction(i, 256) if j else 0) for j, x in enumerate(left) for i in [256 - tau + j]]
    return log2(1 - left[tau])


print(f"   the bytes run out with chance 2^{runs_out(60):.1f} at weight 60 and 2^{runs_out(49):.1f} at 49; control, with one byte fewer at weight 60 it passes 2^-331: 2^{runs_out(60, 247):.1f}")
assert runs_out(60) < -331 < runs_out(60, 247) and runs_out(49) < -400

print("4. Real errors (Grid, Continuous, UniformReals)")
narrower = lambda s: sqrt(s * s - 2**-10)
ENDS = {"narrower key": (0.9995, 0.6622), "wider key": (0.9995, 0.9995)}
theta = lambda v: 2 * sum(exp(-2 * pi**2 * v * x * x) for x in range(1, 20))


def apart(s, n=(1792, 2048)):
    """The distance between the fractions of the errors and uniform ones, in first order: half the mean size of the sum of 2 e cos over all coefficients."""
    e = [2 * exp(-2 * pi**2 * x * x) for x in s]
    w = sqrt(sum(k * x * x / 2 for k, x in zip(n, e)))
    mean = 2 / mp.pi * mp.quad(lambda t: (1 - mp.fprod(mp.besselj(0, t * x / w) ** k for k, x in zip(n, e))) / t**2, [0, 1, 2, 4, 8, 16])
    return float(w * (mean + 2 / mp.pi / 16) / 2), w / 2


def factor(s):
    """The bits of the factor of Lemma E5 of proofs/rime-variants.md, at the best split of the variance."""
    return min(sum(n * log2((1 + t) / (1 - t)) for n, x in zip((1792, 2048), s) for t in [theta(x * x * u * (1 - u))]) for u in (k / 100 for k in range(30, 71)))


normal = lambda s: sqrt(sum(n * exp(-4 * pi**2 * x * x) for n, x in zip((1792, 2048), s)) / pi)  # the same distance if the sum is normal
for name, grid in ENDS.items():
    s = [narrower(x) for x in grid]
    gap, bound = apart(s)
    print(f"   {name}, deviations {s[0]:.3f} and {s[1]:.3f}: a test on fractions gains 2^{log2(gap):.2f} against uniform reals, 2^{log2(normal(s)):.2f} for a normal sum, and"
          f" at most 2^{log2(bound):.2f} by the second moment; the factor from integer errors is 2^{factor(s):.1f}, and 2^{factor(grid):.1f} straight to the grid")
    assert gap <= bound and abs(gap / normal(s) - 1) < 0.01
off = apart([0.999, 0.65])[0] / normal([0.999, 0.661])
one = lambda s: float(mp.quad(lambda y: abs(mp.nsum(lambda k: mp.npdf(y + k, 0, s), [-9, 9]) - 1), [0, 0.25, 0.75, 1]) / 2)
print(f"   one coefficient at 0.661: the integral of the true density over the first-order distance is {one(0.661) / (2 / pi * exp(-2 * pi**2 * 0.661**2)):.4f};"
      f" control, the gain at 0.650 over the normal form at 0.661: {off:.2f}; a factor at an uneven split, 0.3 to 0.7, over the best: 2^{sum(n * log2((1 + t) / (1 - t)) for n in (1792, 2048) for t in [theta(0.999**2 * 0.21)]) - factor([0.999] * 2):.0f}")
assert off > 1.1 and factor(ENDS["narrower key"]) > 1400 and factor(ENDS["wider key"]) > 160


def work(T, N, n=15 * 256, read=lambda g, a: True):
    """Vectors of a deal, their values, and additions for the estimates, one sum of pieces, one rest, one party's verdict and all rests of the sets of T.
    A rest reads the pieces of its party and the estimates of its groups, of g parties with a signers."""
    m = N - T + 1
    vectors = comb(N, T - 1) + sum(comb(N, g) for g in range(m))
    estimates = sum(comb(N, g) * comb(N - g, T - 1) for g in range(m))
    share = comb(N - 1, T - 1)
    rest = share + sum(comb(T - 1, a - 1) * comb(N - T, g - a) for g in range(1, m) for a in range(1, g + 1) if read(g, a))
    return vectors, vectors * n, estimates * n, share * n, rest * n, (share + 1) * rest * n, comb(N, T) * T * rest * n


def listed(T, N):
    """The same counts from explicit sets, at one value a vector."""
    sets = [frozenset(i for i in range(N) if x >> i & 1) for x in range(1 << N)]
    pieces, groups, signers = [U for U in sets if len(U) == T - 1], [G for G in sets if len(G) <= N - T], [S for S in sets if len(S) == T]
    share, held = sum(0 not in U for U in pieces), sum(0 in G for G in groups)
    return (len(pieces) + len(groups),) * 2 + (sum(not U & G for U in pieces for G in groups), share, share + held,
                                               (sum(0 in S for S in signers) + 1) * (share + held), sum(map(len, signers)) * (share + held))


print("5. Work at 17 of 25 on the recentred key, for sets of 17 and the set of 25 (Key, KeyWeights, KeyRate, Seeded, Parted, Generated, WiredClaims)")
w = work(17, 25)
z = work(17, 25, read=lambda g, a: (g, a) not in {(7, 5), (7, 6), (8, 5), (8, 6), (8, 7)})  # the weights of KeyWeights that are zero at 17 signers
print(f"   a deal: {w[0]:,} vectors, 2^{log2(w[1]):.1f} values, 2^{log2(w[2]):.1f} additions; with a deal for each call, 2^192 additions from 2^{192 - log2(w[2]):.1f} calls on")
print(f"   rests: {comb(25, 17) * 17 + 25:,} in all and {comb(24, 16) + 1:,} for a verdict; 2^{log2(w[3]):.1f} additions for a sum of pieces; at R = 2^50, 2^{50 + log2(w[2]):.1f} for deals")
for name, x in (("all groups of the party", w), ("groups whose weight is not zero", z)):
    print(f"   additions on {name}: 2^{log2(x[4]):.1f} for a rest, 2^{log2(x[5]):.1f} for a verdict, 2^{log2(x[6]):.1f} for all sets of 17,"
          f" 2^{40 + log2(x[6]):.1f} and 2^{50 + log2(x[6]):.1f} for the verdicts on 2^40 and 2^50 keys")
print(f"   the formulas meet a count on explicit sets at 6 of 10: {work(6, 10, 1) == listed(6, 10)}; control, against 7 of 10: {work(6, 10, 1) == listed(7, 10)}")
assert work(6, 10, 1) == listed(6, 10) != listed(7, 10)
columns = 176 + 4 + 2 * 128 * 6 + 32
print(f"   a whole toss of the engine (Coin1 and Coin2 in lean/Ml87/Glaze/Moulin/Engine/Party): 2^{log2(256 * columns * 16384 + 12 * 256 + 3 * (192 * 16384 + 2097152)):.1f} entries")
