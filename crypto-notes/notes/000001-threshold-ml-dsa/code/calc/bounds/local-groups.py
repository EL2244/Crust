"""Numbers for the row "Local nonces on groups spread the score" of proofs/lower-bounds/README.md.

Run:  python3 local-groups.py

A part of the nonce has a set of knowers, a share rho of the variance and a shift of length e. It is hidden from the sets of f parties that miss its knowers.
The spread is the root of the sum of e^2 / rho. The bound asks that the hidden shifts of each set of f sum to a mean square of 1 or more. Its proof relaxes this to
hidden lengths that add up to 1 or more, and counts: the spread is at least the ratio C(N, f) / C(2f, f). Part 1 tests this count on drawn families. Lengths add only
for parallel shifts, so a family that meets the count does not show that a signer attains the ratio. For independent parts squares add, and the spread is larger.
Part 2 reads spreads in attempts by the formula and the constants of the bound on checked inputs (reject-checked.py), at the best order and cut, with the spread
in the place of the number of parties. With one hard piece for each group and equal shares the spread is the number of groups, which is the size of a covering of
the sets of f by blocks of 2f. The best known sizes, and from 16 parties on the lower bounds, are those of the La Jolla Covering Repository.
Rough: that bound is proved for parties with parts of their own, so part 2 is a reading and no theorem.
"""
import random
import re
import sys
from itertools import combinations
from math import comb, exp, sqrt
from pathlib import Path

HERE, DRAWS, bad = Path(__file__).resolve().parent, 2000, []
KNOWN, LEAST = {2: 5, 3: 10, 4: 18, 5: 34, 6: 72, 7: 129, 8: 283}, {5: 31, 6: 51, 7: 82, 8: 141}      # C(3f + 1, 2f, f) in the La Jolla tables


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def ratio(f):
    return comb(3 * f + 1, f) / comb(2 * f, f)


def spread(f, parts, power=1):
    """parts: (knowers, e, rho). The spread once the least hidden sum (of lengths, or of squares) is scaled to 1, or None if some set of f has no hidden part."""
    least = min(sum(e**power for knowers, e, _ in parts if not knowers & set(u)) for u in combinations(range(3 * f + 1), f)) ** (1 / power)
    return sqrt(sum(e * e / rho for _, e, rho in parts) * sum(rho for _, _, rho in parts)) / least if least else None


def even(f, knowers):
    return [(set(k), 1, 1) for k in combinations(range(3 * f + 1), knowers)]


def drawn(f, fewest, rng):
    """A family around the even one on the fewest knowers: some parts are left out, some get a further knower, and lengths and shares vary."""
    keep, more, vary = rng.uniform(0.5, 1), rng.uniform(0, 0.3), rng.uniform(0, 0.5)
    parts = []
    for k, _, _ in even(f, fewest):
        if rng.random() < keep:
            e = rng.uniform(1 - vary, 1 + vary)
            parts.append((k | ({rng.randrange(3 * f + 1)} if rng.random() < more else set()), e, e * rng.uniform(1 - vary, 1 + vary)))
    return parts


print("1. The count on families of parts, with lengths that add. Draws that leave a set of f with no hidden part do not count")
for f in (1, 2, 3):
    spreads = lambda fewest, rng: [x for x in (spread(f, drawn(f, fewest, rng)) for _ in range(DRAWS // f**2)) if x]
    sound, short = spreads(f + 1, random.Random(f)), spreads(f, random.Random(f))
    check(f"N = {3 * f + 1}: the least spread of {len(sound)} families on f + 1 knowers or more is {min(sound):.2f}, not under the ratio {ratio(f):.2f};"
          f" control: of {len(short)} on f knowers or more it is {min(short):.2f}", min(sound) >= ratio(f) - 1e-9 > min(short))
    check(f"  equal parts on all sets of f + 1 knowers meet the count, with parallel shifts, and give {spread(f, even(f, f + 1), 2):.2f} if they are independent;"
          f" control: on f + 2 knowers the count is {spread(f, even(f, f + 2)):.2f}", abs(spread(f, even(f, f + 1)) - ratio(f)) < 1e-9 < spread(f, even(f, f + 2)) - ratio(f))

checked = {"__name__": "reject_checked"}
exec((HERE / "reject-checked.py").read_text().split('print(f"b0')[0], checked)
attempts = lambda t: exp(max(checked["log_lower"](t, m, k / 100) for m in range(2, 30) for k in range(700, 870)))
stored = {int(t): float(x) for t, x in re.findall(r"^ *(\d+) +\d+ \| +\S+ +(\S+) +\S+ \|", (HERE / "reject-checked.out").read_text(), re.M)}
print(f"2. The reading in attempts, at b0 = {checked['B0']:.5f}")
check("the formula gives the stored rows at 17, 25 and 67 parties within 1%; control: one party more",
      all(abs(attempts(t) / stored[t] - 1) < 0.01 < abs(attempts(t + 1) / stored[t] - 1) for t in (17, 25, 67)))
print("N | any family: ratio, attempts | a hard piece for each group: lower bound on the groups, attempts | best known covering, attempts")
for f, known in KNOWN.items():
    print(f"{3 * f + 1} | " + " | ".join(f"{t:.3g}, {attempts(t):.2g}" if t else "-" for t in (ratio(f), LEAST.get(f), known)))
sys.exit(bool(bad))
