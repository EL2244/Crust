"""The smaller constants of proofs/all-live.md.

Run: python3 constants.py

It prints the exact mean and variance of the filter's statistic over uniform challenges and the chance of a pick that
they prove, the cap on the simulator's loop, the largest mass of one challenge input, the distance of the pad from a
rounded normal variable, the sizes of the integers in the test, the cost of the samplers for each row, and the chances
that the capped loops of ExpandA, ExpandS and SampleInBall run out.
"""
from fractions import Fraction
from math import ceil, comb, exp, log2, pi

from _rows import rows

Q, TAU, FILTER = 8380417, 49, 1250


def present(m):
    """The chance that m given places all carry a term of the challenge."""
    out = Fraction(1)
    for i in range(m):
        out *= Fraction(TAU - i, 256 - i)
    return out


def edge(a, b):
    """The lag from 1 to 128 of two places, and the sign of their product in that coefficient of c conj(c)."""
    d = abs(a - b)
    return (d, 1) if d <= 128 else (256 - d, -1)


# S is the sum of g_d^2 over d = 1..127, and g_d sums signed products over the 256 pairs of lag d. A term of E S^2 is
# four pairs, two of lag d and two of lag d', in which each place occurs an even number of times. A turn by X keeps S,
# so the first pair is {0, d}, counted 256 times.
mean = 127 * 256 * present(2)
count = {2: 0, 3: 0, 4: 0}
for d in range(1, 128):
    count[2] += 1                                   # both of the first two pairs equal, and so both of the others
    count[3] += 2 * (2 * 127 - 1)
    count[4] += 127 * 256 - 1 - 2 * (2 * 127 - 1)
    for j in range(1, 256):
        a, b = j, (j + d) % 256
        sign = edge(a, b)[1]
        if a != d and b != 0:
            for (u, v), (w, x) in (((0, d), (a, b)), ((0, a), (d, b)), ((0, b), (d, a))):
                (l1, s1), (l2, s2) = edge(u, v), edge(w, x)
                if l1 == l2 < 128:
                    count[4] += 2 * sign * s1 * s2
        else:
            ends, middle = ((0, b), d) if a == d else ((d, a), 0)
            for m in range(256):
                if m not in ends:
                    (l1, s1), (l2, s2) = edge(ends[0], m), edge(m, ends[1])
                    if l1 == l2 < 128:
                        count[3 if m == middle else 4] += 2 * sign * s1 * s2
variance = 256 * sum(count[m] * present(m) for m in count) - mean * mean
gap = FILTER + 1 - mean
one = gap * gap / (variance + gap * gap)
p0 = 1 - float(1 - one)**8
print("filter: mean %.2f, deviation %.2f; one challenge passes with chance at least %.6f, one of eight %.4f" % (mean, float(variance)**.5, one, p0))
cap = 2700
print("loop: %d failures in a row have chance 2^%.1f" % (cap, cap * log2(1 - (p0 - 2.0**-70) / 8 * (1 - 2.0**-100))))

for bits in (10, 11):
    size = [0] * 2**bits
    for top in range(0, Q, 1024):                    # w >> 10 is constant on these runs
        lo, hi = top + (top >> 10), min(top + 1023, Q - 1) + (top >> 10)
        for cell in range(lo >> (23 - bits), (hi >> (23 - bits)) + 1):
            size[cell] += min(hi, ((cell + 1) << (23 - bits)) - 1) - max(lo, cell << (23 - bits)) + 1
    assert sum(size) == Q
    print("%d bits: cells hold %d to %d values; a challenge input has mass at most 2^%.0f"
          % (bits, min(size), max(size), ceil(48 + 1536 * log2(2**(bits - 4) * max(size) / Q))))

s2 = 2**31 + 2**59 + 2**87
smooth = 2 * 2 * exp(-2 * pi * pi * 2**31 / (1 + 2**28)) * 1.01
print("pad: deviation 2^%.2f, so the score moves by at most 2^%.2f; ratio to the discrete Gaussian within 1 + 2^%.0f; "
      "discrete over rounded at most 1 + 2^%.1f" % (log2(s2) / 2, -1 - log2(s2) / 2, log2(4 * smooth), -log2(24 * s2) + 1e-3))

for r in rows():
    z, one = 32 * r["V"], (sum(r["weights"]) // 2, 1) if r["kind"] == "narrow" else (4, 4)
    reach = lambda v: 13 * v**.5
    p = 1280 * reach(z) * TAU * one[0] + 32 * 1536 * reach(r["V"]) * TAU * one[1]
    gap = 10 * r["cells"] * r["b"] * z + r["cells"] * 10000 * p
    left = (13 * 2**15.5 * (1 + 2**14 + 2**28))**2 * r["b"]**2 * z * z * r["cells"]**2
    qa, h = 2.0**64 * r["K"], r["n"]      # up to N parties are honest
    samplers = qa * h * (2819 * 2.0**-92.43 + 2 * 2.0**-118.1 + 2.0**-91) + 2.0**65 * h * h * 1280 * 2.0**-105.1
    print("%s %d of %d: |p| < 2^%.1f, |gap| < 2^%.1f, sides < 2^%.0f; Lambda_s %.3f; smoothing factor 1 + 2^%.0f"
          % (r["kind"], r["t"], r["n"], log2(p), log2(gap), max(log2(left), log2(s2 * gap * gap)) + .5, samplers,
             log2(qa * (h + 2)) - 109 + .5))


def short(n, p):
    """The chance of fewer than 256 accepted values among n candidates."""
    return sum(comb(n, i) * p**i * (1 - p)**(n - i) for i in range(256))


placed = [Fraction(1)] + [Fraction(0)] * TAU
for _ in range(248):      # a byte places term k + 1 with chance (208 + k) / 256
    moved = [v * Fraction(208 + k, 256) for k, v in enumerate(placed[:TAU])]
    placed = [v - (moved[k] if k < TAU else 0) + (moved[k - 1] if k else 0) for k, v in enumerate(placed)]
bits = lambda x: log2(x.numerator) - log2(x.denominator)
print("caps run out: ExpandA 2^%.1f a matrix, ExpandS 2^%.1f a key, SampleInBall 2^%.1f a challenge"
      % (bits(30 * short(336, Fraction(Q, 2**23))), bits(11 * short(962, Fraction(9, 16))), bits(1 - placed[TAU])))
