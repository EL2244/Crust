"""Sets and bytes that the test signatures of specs/gyre-helped.md, section 12, need at least.

Run: python3 helped_tests.py
A base of T - 1 holders serves its own members and gives N - T + 1 sets. Two bases share a set only if they share T - 2 holders,
which can happen once. Each set is new, so its bytes are those that helped.out gives for a new set with each signature.
"""
import os
import re
from math import ceil

text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "helped.out")).read()


def row(pattern):
    return [int(x.replace(",", "")) for x in re.search(pattern + r" ([\d,; ]+)", text).group(1).split(";")][-3:]


both, signer = row("last three cells:"), row(r"short masks: [^|]*\| from the signer:")
for (t, n), kb, own in zip(((9, 25), (34, 100), (43, 128)), both, signer):
    bases = ceil(n / (t - 1))
    shared = 1 if (bases - 1) * (t - 1) + 1 >= n else 0
    sets = bases * (n - t + 1) - shared
    # A party signs in all sets of its own bases, one or two, and in one set of each other base.
    one, two = n - t + bases, 2 * (n - t + 1) - shared + bases - 2
    mb = [f"{(sets * (kb - own) + signs * own) / 1000:.0f}" for signs in (one, two)]
    print(f"{t} of {n}: {bases} bases, {sets} sets; a party in one base signs in {one} and sends {mb[0]} MB, in two bases {two} and {mb[1]} MB")
