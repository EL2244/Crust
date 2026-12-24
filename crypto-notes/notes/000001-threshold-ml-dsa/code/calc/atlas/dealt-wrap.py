"""Numbers for proofs/atlas-estimates.md: the wrapped response on nonces that one dealer draws whole.

Run:  python3 dealt-wrap.py              prints the counts and checks each printed figure
      python3 dealt-wrap.py --controls   takes values of half the length, a pass rate of one half, 36 signs in a challenge and five
                                         shares in the run; each check must then fail

Model. A dealer draws the wide nonce, the masks and the rounding of ideas/test-opened/wrapped-response.md in the clear and hands out shares.
Each signer sends a share of every opened value: the high bits of w (or a share of a 32-byte key for them), the low part (six
polynomials) and the response (five). An attempt passes with chance 0.185, and the response passes its window with chance 0.62
(ideas/test-opened/wrapped-response.md). An opening may stop at the first polynomial that fails. Values have 23 bits modulo q, or 19 and 20
bits modulo 2 gamma2 and 2 gamma1. With top bits first, each of T signers sends the top b bits of its share, which place the sum
within T / 2^b of the ring, and only coefficients that near the refused arc open the rest. An attempt whose top bits pass both
tests opens the response in full, since the check of its tags reads exact values. The rest of the low part does not travel. Once
the response is checked and passes, the low part is 16 (A z - c t) plus the value 16 (m' - A m) + u, which the dealer stores
under a 32-byte key. Bit by bit, a coefficient opens one more bit for as long as an end of the arc lies in its range. Under a
cap both margins are 165, at which a false lift on either block has chance under 2^-89 in an attempt. Tags and the seed of the
mask are left out.
"""
import random
import sys
from fractions import Fraction
from math import log2

CONTROLS = "--controls" in sys.argv
FIRST, SECOND = 1280, 1536
SCALE, RATE = (0.5, 0.5) if CONTROLS else (1.0, 0.185)
WINDOW = 0.62
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def kilobytes(values, bits):
    return SCALE * values * bits / 8e3


def opened(passes, polynomials):
    """The mean share of the polynomials that opens, if each fails alone and the opening stops at the first failure."""
    return (1 - passes) / (1 - passes ** (1 / polynomials)) / polynomials


def two_stages(signers, bits, arc):
    """The fewest mean bits for a coefficient: b top bits, and the rest where the sum may lie in an arc of this share of the ring."""
    return min(top + min(1, signers / 2 ** top + arc) * (bits - top) for top in range(2, bits))


def bit_by_bit(signers, bits, arc):
    """The mean bits for a coefficient, if each further bit opens only while an end of the arc lies in the range of the sum."""
    return sum(min(1, signers / 2 ** top + min(arc, signers / 2 ** top)) for top in range(bits))


def coarse_first(rule, signers, low_bits, response_bits, rate, window, margin):
    """kB for a signature: coarse openings by the given rule, then the rest of the response and the key of the stored value."""
    low = rule(signers, low_bits, 2 * (margin + 9) / 523776)
    response = rule(signers, response_bits, 2 * margin / 2 ** 20)
    tests = (0.032 + opened(rate / window, 6) * kilobytes(SECOND, low)) / rate + opened(window, 5) * kilobytes(FIRST, response) / window
    return tests + kilobytes(FIRST, response_bits - response) + 0.032


attempts, responses = 1 / RATE, 1 / WINDOW
low_share, response_share = opened(RATE / WINDOW, 6), opened(WINDOW, 5)
print(f"   {attempts:.2f} attempts, {responses:.2f} openings of the response; stopping early opens {low_share:.2f} and {response_share:.2f} of the two parts")
check("stopping early opens 64% of the low part and 83% of the response", (round(low_share, 2), round(response_share, 2)) == (0.64, 0.83))

high = kilobytes(SECOND, 4)
stopping = lambda low_bits, response_bits: attempts * (0.032 + low_share * kilobytes(SECOND, low_bits)) + responses * response_share * kilobytes(FIRST, response_bits)
rows = {
    "both openings in each attempt": attempts * (high + kilobytes(SECOND, 23) + kilobytes(FIRST, 23)),
    "the low part first": attempts * (high + kilobytes(SECOND, 23)) + responses * kilobytes(FIRST, 23),
    "high bits under a key, and a stop at the first polynomial that fails": stopping(23, 23),
    "the same modulo 2 gamma2 and 2 gamma1": stopping(19, 20),
}
for name, value in rows.items():
    print(f"   {name}: {value:.1f} kB")
check("a signer sends 48, 34, 20 or 17 kB", [round(value) for value in rows.values()] == [48, 34, 20, 17])

least = {}
for name, rule in (("top bits first", two_stages), ("bit by bit", bit_by_bit)):
    for ring, low_bits, response_bits in (("q", 23, 23), ("the two widths", 19, 20)):
        least[name, ring] = [coarse_first(rule, signers, low_bits, response_bits, RATE, WINDOW, 196) for signers in (3, 17)]
        print(f"   {name}, modulo {ring}: " + " and ".join(f"{value:.1f}" for value in least[name, ring]) + " kB at T = 3 and 17")
rounded = lambda values: [round(value, 1) for value in values]
check("top bits first give 8.7 and 10.4 kB modulo q, and 8.0 and 9.6 modulo the two widths",
      rounded(least["top bits first", "q"]) == [8.7, 10.4] and rounded(least["top bits first", "the two widths"]) == [8.0, 9.6])
check("bit by bit gives 6.4 and 8.3 kB modulo q, and 5.9 and 7.8 modulo the two widths",
      rounded(least["bit by bit", "q"]) == [6.4, 8.3] and rounded(least["bit by bit", "the two widths"]) == [5.9, 7.8])
rng, ring, arc, runs, bits_sent = random.Random(1), 2 ** 19, 410, 20000, 0
for _ in range(runs):                                        # three shares on a ring of 2^19 values, whose arc is [0, 410)
    shares = [rng.randrange(ring) for _ in range(5 if CONTROLS else 3)]
    for top in range(19):
        cell = ring >> top
        start, width = sum(share // cell * cell for share in shares) % ring, len(shares) * cell
        if width < ring and (-start) % ring >= width and (arc - start) % ring >= width:
            break
        bits_sent += 1
print(f"   a run of {runs} coefficients at T = 3 opens {bits_sent / runs:.2f} bits each, where the formula gives {bit_by_bit(3, 19, arc / ring):.2f}")
check("the run returns the formula within 2%", abs(bits_sent / runs / bit_by_bit(3, 19, arc / ring) - 1) < 0.02)
ratios = {name: [3.6 / value for ring in ("q", "the two widths") for value in least[name, ring]] for name in ("top bits first", "bit by bit")}
print("   sealed attempts, at 3.6 kB, over these: " + "; ".join(f"{name} {min(row):.2f} to {max(row):.2f}" for name, row in ratios.items()))
check("sealed attempts send under half of the forms with top bits first, and under two thirds of those that go bit by bit",
      1 / 3 < min(ratios["top bits first"]) and max(ratios["top bits first"]) < 1 / 2 and 1 / 2 < max(ratios["bit by bit"]) < 2 / 3)
written = [attempts * (high + stored * kilobytes(SECOND, 23)) for stored in (1, 2)]
print(f"   the dealer writes {written[0]:.1f} kB (low part and high bits), or {written[1]:.1f} with the stored value")
check("the dealer writes 28 kB, or 52 with the stored value", [round(value) for value in written] == [28, 52])

print("   under a cap:")
shifts = {0: 1}
for _ in range(36 if CONTROLS else 49):
    shifts = {x: sum(shifts.get(x - v, 0) for v in range(-4, 5)) for x in range(min(shifts) - 4, max(shifts) + 5)}
beyond = lambda m: Fraction(sum(n * (abs(x) - m) for x, n in shifts.items() if abs(x) > m), sum(shifts.values()))
false_lift = lambda m: float(beyond(m) * (Fraction(FIRST, 2 ** 20 - 2 * m) + Fraction(SECOND, 523776 - 2 * m)))
margin = next(m for m in range(1, 197) if false_lift(m) <= 2.0 ** -89)
window, low = (1 - 2 * margin / 2 ** 20) ** FIRST, (1 - 2 * (margin + 9) / 523776) ** SECOND
hints = RATE / ((1 - 2 * 196 / 2 ** 20) ** FIRST * (1 - 2 * 205 / 523776) ** SECOND)   # the share that the limit on hints keeps
rate = window * low * hints
print(f"   margin {margin}, false lift 2^{log2(false_lift(margin)):.1f}, {1 / rate:.2f} attempts")
check("a margin of 165, and 4.2 attempts", margin == 165 and round(1 / rate, 1) == 4.2)
capped = {name: [coarse_first(rule, signers, 19, 20, rate, window, margin) for signers in (3, 17)]
          for name, rule in (("top bits first", two_stages), ("bit by bit", bit_by_bit))}
saving = [1 - new / old for name in capped for new, old in zip(capped[name], least[name, "the two widths"])]
print("   modulo the two widths: " + "; ".join(f"{name} " + " and ".join(f"{x:.1f}" for x in row) for name, row in capped.items())
      + f" kB, {min(saving):.2f} to {max(saving):.2f} less")
check("the cap saves about a tenth, and the least form keeps 5.4 kB", 0.08 < min(saving) and max(saving) < 0.13 and round(capped["bit by bit"][0], 1) == 5.4)
full, tests = window / rate, [kilobytes(SECOND, bit_by_bit(signers, 19, 2 * (margin + 9) / 523776)) for signers in (3, 17)]
print(f"   response first: {full:.2f} full openings of {kilobytes(FIRST, 20):.1f} kB; low part first: {tests[0]:.2f} and {tests[1]:.2f} kB "
      f"in the passing attempt alone, where sealed attempts spend {3.6 - kilobytes(FIRST, 20):.1f} kB on all tests")
check("the response opens in full 2.8 times if it goes first", round(full, 1) == 2.8)
check("the low part of the passing attempt alone takes 0.7 and 1.2 kB, over the 0.4 kB of all tests of sealed attempts",
      rounded(tests) == [0.7, 1.2] and min(tests) > 3.6 - kilobytes(FIRST, 20))

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
