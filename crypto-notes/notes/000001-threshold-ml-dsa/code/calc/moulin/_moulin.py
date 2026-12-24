"""Constants of specs/moulin-signing.md that the scripts of this folder share."""
from fractions import Fraction
from math import comb, erfc, exp, expm1, sqrt

Q = 8380417
GAMMA1, GAMMA2, BETA, OMEGA_HINTS, TAU = 2**19, (Q - 1) // 32, 196, 55, 49
P = 240 * Q * 2**13 + 1
VAR = 472433829120                 # variance of a nonce coordinate
UNIT = 6 * VAR                     # the scale of theta, E and r
STEP, TOP, CELL = 2**31, 3 * 2**42, 2**37
FILTER, NEAR = 1250, 390
WT = (3619, -315, 3996, -16632, 12137, -2316, -488, 2319, -309, 406, -1354, -8323, -446, -3430)
WT2 = (102, 745, 99, 3126, -2489, 877, 569, 242, 746, 718, 851, 1997, 727, 1440)
THRESHOLDS = (35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929,
              34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152,
              22182373592940, 14379542418763, 2514429550063)
CHAIN = [1, 6]
while len(CHAIN) < 40:
    CHAIN.append(7 * CHAIN[-1] - CHAIN[-2])


def parameter_set(key, g, caps, bound, window, dither):
    return dict(key=key, g=g, lift=tuple((P - 1) // (2 * x * Q) for x in g), caps=caps,
                bound=Fraction(bound, 10**8), window=window, dither=dither)


CAPS = (181888, 3184000000)
SMALL, LARGE = (1341888974713, 10705314658420), (1608560234020, 10207528307714)
SETS = {
    "small": parameter_set("standard", (5, 20), CAPS, 5226282, SMALL, ((20, 715 << 44), (19, 925 << 41))),
    "large": parameter_set("standard", (6, 24), CAPS, 6271583, LARGE, ((20, 658 << 44), (19, 754 << 41))),
    "wide 32": parameter_set("wide", (4, 20), (205062, 2441406250), 4283114,
                             (1101273326709, 11154463868027), ((20, 715 << 44), (19, 925 << 41))),
    "wide 128": parameter_set("wide", (5, 30), (250040, 3600000000), 5908816,
                              (1516013002906, 10380283139127), ((20, 508 << 44), (19, 830 << 41))),
    "narrow small": parameter_set("standard", (5, 20), CAPS, 5226282, SMALL, ((20, 661 << 43), (19, 651 << 41))),
    "narrow large": parameter_set("standard", (6, 24), CAPS, 6271583, LARGE, ((20, 527 << 44), (19, 509 << 41))),
}
# Attempts for one signature, void attempts counted. rates.py checks each entry by simulation.
ATTEMPTS = {("small", 2): 1.724, ("small", 3): 1.726, ("small", 7): 1.734, ("small", 17): 1.763,
            ("small", 32): 1.838, ("small", 40): 1.900, ("large", 41): 1.919, ("large", 67): 1.985,
            ("large", 100): 2.221, ("large", 128): 2.826, ("wide 32", 3): 1.572, ("wide 32", 17): 1.605,
            ("wide 128", 67): 1.858, ("wide 128", 128): 2.323, ("narrow small", 17): 1.742,
            ("narrow small", 67): 1.901, ("narrow large", 100): 1.960, ("narrow large", 128): 2.048}
# Chances that a key passes the key test and the range test. keys.py checks them by sampling.
KEY_PASS = {"standard": (0.9908, 0.9693), "wide 32": (0.9906, 0.8992), "wide 128": (0.9912, 0.8992)}
VOID = (1 - P / 2**44) ** 2        # both candidates for the mask lie above P


def chain_variance(draws, last=0):
    """The nominal variance of Chain(draws; last), exactly."""
    return Fraction(66, 5) ** 2 * (sum(a * a for a in CHAIN[:draws]) + last * last)


def dither_width(name):
    return tuple(sqrt(chain_variance(*d)) / P for d in SETS[name]["dither"])


def widths(name, signers):
    """Deviations of y and of y' with all dithers and roundings."""
    return tuple(sqrt(VAR / (4 * g * g) + signers * e * e + (signers + 1) / 12)
                 for g, e in zip(SETS[name]["g"], dither_width(name)))


def density_constant():
    """6 sigma_x^2 c_E: the density of E inside its range is this constant times exp(-x), x in units."""
    x = exp(-STEP / UNIT)
    return (1 - x) / (1 - x**6144) * (expm1(STEP / UNIT) / (STEP * expm1(1 / UNIT))) ** 4 / STEP * UNIT


def test_rate(name):
    """The mean of p_0(v) over a uniform v, in closed form."""
    lo, hi = SETS[name]["window"]
    total = 0.0
    for width, count in ((CELL, 119), (P - 119 * CELL, 1)):
        spread = UNIT / width * expm1(width / UNIT)
        total += count * width / P * spread * (exp(-(lo + width) / UNIT) - exp(-hi / UNIT))
    return density_constant() * total


def response_fits(deviation):
    """The chance that 1,280 normal coefficients lie under gamma1 - beta."""
    return (1 - erfc((GAMMA1 - BETA - 0.5) / deviation / sqrt(2))) ** 1280


def clean_sets(t, n, f):
    return comb(n, t) / comb(n - f, t)
