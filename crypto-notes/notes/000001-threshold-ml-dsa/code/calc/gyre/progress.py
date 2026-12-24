"""Constants of proofs/gyre-progress.md: the rate at which a uniform view passes, void attempts and sought failures.

Run: python3 progress.py
Chances are exact integers or fractions, and printed figures are rounded to the safe side.
"""
from fractions import Fraction as F
from math import ceil, comb, floor, log2

Q, BETA, GAMMA2, V0 = 8380417, 196, 261888, 261880
W, NV, MOST = 523383, 523366, 200508  # the stock window, the window on v, the most values that set a hint
CHI = F(322, 1000)  # Lemma 12 of proofs/low-bits.md


def down(x, d):
    return f"{floor(x * 10 ** d) / 10 ** d:.{d}f}"


def up(x, d):
    return f"{ceil(x * 10 ** d) / 10 ** d:.{d}f}"


def bits(x):
    return ceil(log2(x.numerator) - log2(x.denominator))


def masses(n, a, d, top):
    """The chances of 0 to top successes in n trials of chance a/d, times d^n."""
    return [comb(n, k) * a ** k * (d - a) ** (n - k) for k in range(top + 1)]


def cut(num, den):
    """num/den, rounded up to a multiple of 2^-200."""
    return F(-((-num << 200) // den), 1 << 200)


# Short masks: for each w1 the values psi' that give a v in the window, and the values of v that count as a possible hint.
assert all(0 <= 16 * (V0 - 261683) - w and 16 * (V0 + 261683) - w <= Q for w in range(16)) and 261683 + 261682 + 1 == NV
for e in (0, 196, 197, 198, 5000, 200704):
    for s in (e, -e):
        n = max(0, 261682 - (GAMMA2 - 9 - s)) + max(0, (8 - GAMMA2 - s) + 261683 + 1)
        assert n <= max(abs(s) - 196, 0)
a0 = F((((Q - 16 * BETA) ** 1280 * (16 * NV) ** 1536) << 200) // Q ** 2816, 1 << 200)  # rounded down
print("both windows pass with chance at least", down(a0, 5))

# Band opening: the interval of passing values is at least as long, and a hint takes at most 16 (|e| - 196) of them.
B, least = GAMMA2 - BETA - 1, Q
for o in range(-255, 1):
    for w in range(16):
        lo, hi = max(o + 16 * BETA, 16 * (V0 - B) - w), min(o + Q - 16 * BETA, 16 * (V0 + B + 1) - w)
        least = min(least, hi - lo)
        for e in (1, 196, 197, 198, 5000, 200704):
            assert hi - (16 * (GAMMA2 - e + 1 + V0) - w) <= 16 * max(e - 196, 0)
            assert (16 * (-GAMMA2 + e - (w == 0) + 1 + V0) - w) - lo <= 16 * max(e - 196, 0)
assert least >= 16 * NV
print("band opening: least interval", least, "against", 16 * NV)

extra = 1536 * MOST * (F(1, NV) - F(1, W)) / (1 - F(MOST, W))
two = extra ** 2 / 2
print("extra bits: mean at most", up(extra, 4), "and two of them with chance at most", up(two, 5))

x, y = masses(1280, 8 * (2 ** 15 - 1) + 16 * BETA, Q, 120), masses(1536, 32 * (2 ** 13 - 1) + 6416, Q, 120)
stop = cut(Q ** 2816 - sum(x[i] * sum(y[:121 - i]) for i in range(121)), Q ** 2816)
print("band above its cap with chance at most", up(stop, 5))

slack = F(1, 2 ** 98)
short, wide = a0 * (CHI * (1 - two) - slack), a0 * (CHI * (1 - two) - slack) - stop
print("rate on a good key: short masks", down(short, 4), "band opening", down(wide, 4))
assert min(short, wide) > F(59, 1000)
for rate in (F(59, 1000), F(18, 100)):
    per = -log2(1 - rate)
    print(f"rate {float(rate)}: attempts for 2^-40, 2^-64, 2^-128:", *(ceil(b / per) for b in (40, 64, 128)))

# A slot is dropped if its number is q or more or its scale is zero, and 14 slots are spare.
slots = cut(2 ** (23 * 2830) - sum(masses(2830, 2 ** 23 - Q + 1, 2 ** 23, 14)), 2 ** (23 * 2830))
for name, nbits, trits in (("short masks", 80453, 5635), ("band opening", 110405, 0)):
    void = slots + F(comb(nbits, 4), Q ** 4) + F(comb(trits, 4), Q ** 4)
    print(f"void attempt, {name}: 2^{bits(void)}")
print(f"void key generation: 2^{bits(F(comb(264, 9) + comb(5640, 9), Q ** 9))}")

print("claims of a batch of 64 attempts:", 64 * (137077 + 1536), "and", 64 * (155759 + 1536), "against", 16 ** 6)
for m in (4, 25, 100, 128):
    print(f"sought failure, one batch of {m} members, 2^64 calls in its wait: 2^{ceil(log2(m) + 64 - 174.8)}")
