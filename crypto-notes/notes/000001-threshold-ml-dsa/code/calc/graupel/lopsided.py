"""The numbers that proofs/graupel-lopsided.md prints, with controls that must fail.

Run: python3 lopsided.py (needs mpmath)
"""
from fractions import Fraction
from itertools import product

from mpmath import mp, mpf, log, exp, sqrt, erfc

mp.prec = 400
two = mpf(2)
lg = lambda x: log(x, 2)
q, P, QS = 8380417, 769, two**60
P4 = P**4
L = mpf(93954437972059348050) / 1488938569
sigma_x = mpf(q) * 197256 / P4 * sqrt(mpf(12531020) / 769 * 20480)
KEY, E0, WINDOW = 4042, 2844651925, (4, 26)
NU, TOP, RATE, PLUS = mpf("0.04681"), mpf("0.4283125"), mpf("0.625138"), mpf("0.6252")


def below(name, value, bound):
    print(f"{name}: {float(value):.6g} < {float(bound):.6g}")
    assert value < bound, name


def coefficient(weights):
    """The distribution of half a signed sum of the weights."""
    out = {}
    for signs in product((-1, 1), repeat=len(weights)):
        total = sum(s * w for s, w in zip(signs, weights))
        assert total % 2 == 0
        out[total // 2] = out.get(total // 2, 0) + Fraction(1, 2**len(weights))
    return out


for name, weights, size, variance in (("s1", (1, 2, 4, 8, 15), 15, Fraction(155, 2)), ("s2", (1, 1, 2, 2), 3, Fraction(5, 2))):
    law = coefficient(weights)
    assert sorted(law) == list(range(-size, size + 1)) and sum(p * x * x for x, p in law.items()) == variance
    print(name, "takes", -size, "to", size, "with variance", float(variance), "and mass", law[0], "at 0")


def intervals(window):
    """The least and the largest value of v - r that the window accepts, over all values v and masks r."""
    mask = lambda bits: sum((bits >> (11 - i) & 1) * ((P4 + 2**i) >> (i + 1)) for i in range(12))
    edge = lambda g: (g * P + 31) // 32 * P**3
    ends = []
    for cell in range(32):
        for j in range(window[0], window[1] + 1):
            g = (cell + j) % 32
            low = (edge(g) - mask(128 * cell + 127)) % P4
            ends += [low, low + edge(g + 1) - 1 - edge(g) + mask(127)]
    return min(ends), max(ends)


low, high = intervals(WINDOW)
print(f"accepted values of v - r: {float(low / L):.4f} L to {float(high / L):.4f} L, in a period of {float(P4 / L):.4f} L")
assert mpf("0.52") * L < low and high < mpf("4.69") * L and high < P4
assert E0 / L + TOP < mpf("0.474") and E0 / L - mpf("16.8") * NU > mpf("-0.742") and (high - P4) / L < mpf("-0.858")
assert round(float(E0 / L), 3) == 0.045 and E0 + 7618311056 - 7661000000 == 2801962981
below("start of the shifted noise at the end of the window, over L", E0 / L + TOP, low / L)
below("end of the window one period lower, over L", (high - P4) / L, E0 / L - mpf("16.8") * NU)

below("shift over the deviation of the nonce", KEY / sigma_x, NU)
assert mpf("9.15") * NU <= TOP
fB, fU = 1 + 30291 * two**-72, 1 + 10117 * two**-74
below("log2 F3", lg(fB * fU) * QS / 450, mpf("0.026"))
below("log2 of the added term", lg(78925 * two**-213 * QS), mpf("-136.7"))
below("log2 F5", lg((1 + two**-178)**2 / (1 - PLUS)), mpf("1.42"))
below("chance of a rejection, against the chance of a pick", 1 - PLUS, mpf("0.479"))

# The chance to accept stays under 0.6252 while theta_Gamma lies in the range of the fit.
RANGE = mpf("6.117467e-5")
below("rate at the end of the range of theta_Gamma", RATE * exp(RANGE), PLUS)
below("theta_Gamma after a drift of 11,900 and noise of norm 1,000", sqrt(1251) * (11900 + 1000) / L, RANGE)
below("log2 of the chance that the noise on Gamma has norm above 1,000", lg(128 * erfc(1000 / sqrt(128) / mpf("2.00172") / sqrt(2))), mpf(-1000))

# The key test passes often enough for the small terms of the last game.
mean = 49 * 256 * (5 * mpf("77.5") + 216 * mpf("2.5")) + 2 * sqrt(1250 * 127 * 256 * (5 * mpf("77.5")**2 + 6 * 36**2 * mpf("2.5")**2))
below("mean of the left side of the key test, over its bound", mean / KEY**2, mpf("0.931"))
below("log2 of the small terms of the last game", lg(two**mpf("0.0001") * two**-299 / mpf("0.069")), mpf(-295))

# The sizes that the evaluation reads.
gamma0 = mpf(17365 * 223 * 31483 * 123) * P4**2 / (20480 * (17365 * 223 + 31483 * 123) * (197256 * q)**2)
below("log2 of the inner product with Gamma", lg(gamma0 * KEY**2 + L * RANGE), mpf("26.13"))
refused = lambda window: set(range(32)) - set(range(window[0], window[1] + 1))
assert refused(WINDOW) < refused((5, 25))
print("cells that the window refuses:", len(refused(WINDOW)), "of", len(refused((5, 25))))


def loss(bits, factor):
    """Bits lost on one advantage of the core."""
    y = two**mpf("0.0001") * factor * two**-bits / mpf("0.9976")
    z = (1 + two**-178) * two**mpf("0.026") * y**(mpf(449) / 450)
    return float(lg((exp(two**mpf("-5.42")) * z)**(1 - mpf(1) / 4096)) + bits)


for bits in (128, 192):
    print(f"loss at 2^-{bits}: MLWE {loss(bits, 1):.2f}, SelfTargetMSIS {loss(bits, two**mpf('1.42')):.2f}")

# Controls: each planted change must fail.
for name, value, cap in (("key test 4,043", 4043 / sigma_x, NU),
                         ("window from cell 3", E0 / L + TOP, intervals((3, 26))[0] / L),
                         ("window to cell 27", (intervals((4, 27))[1] - P4) / L, E0 / L - mpf("16.8") * NU),
                         ("the stock key's constant E0", 7661000000 / L + TOP, low / L)):
    assert not value < cap, name
    print("control fails as it must:", name)
