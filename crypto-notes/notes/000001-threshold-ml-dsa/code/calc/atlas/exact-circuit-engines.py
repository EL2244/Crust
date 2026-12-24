"""Estimates for the map: the small circuit with secret tests where helpers prepare, in forms that are not written out.

Run:  python3 exact-circuit-engines.py              prints the figures and checks each printed one
      python3 exact-circuit-engines.py --controls   changes the sizes, counts and rates of the model; each check must then fail

The counts of values are those of gyre/exact_small_counts.out, in the form with no product after the message. A
batch among parties with an honest majority follows gyre/exact.py, whose 3.33 MB the first check repeats. Once the signers
are alone and all but one may be corrupt, we give a value a MAC of its own if it enters a later opening with a weight that
depends on the message. We count three such groups and leave out the pools of the circuit. MACs are made as in helped
Moulin's deposit (specs/moulin-helped.md, section 3: eight residues for each value, sent once). Packed batches are scaled
from ideas/test-opened/gyre-helped.md, Tables 1 and 2, by bytes and by values.
"""
import re
import sys
from math import ceil
from pathlib import Path

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def near(x, printed, digits):
    """x, rounded to the given number of significant digits, is the printed figure."""
    return float(f"{x:.{digits - 1}e}") == float(f"{printed:.{digits - 1}e}")


RESIDUE = (30 if CONTROLS else 23) / 8  # bytes
ATTEMPTS = 1 / (0.25 if CONTROLS else 0.1946)
COUNTS = (Path(__file__).resolve().parent.parent / "gyre" / "exact_small_counts.out").read_text()
VALUES, DEALT = map(int, re.search(r"shared pools: (\d+) values, (\d+) fresh", COUNTS).groups())  # with inner products as one value; fresh values dealt
OPENED, ROUNDS, LAST = int(re.search(r"a rejected attempt opens (\d+)", COUNTS)[1]), 6, 1280  # a rejected attempt; the response
DEGREE, KEM, SIGNATURE, TAG, BATCH = 16, 1568, 4627, 32, 16


def ahead(members, corrupt, more=0):
    """Bytes that one member sends before the message, for one signature, with more fresh values in each attempt."""
    levels, claims = 0, BATCH * (VALUES + 1536)  # the rounding opens 1,536 plain values
    while claims > 1:
        claims, levels = ceil(claims / 16), levels + 1
    rows = ceil((BATCH * (DEALT + more) + 2944) / (members - corrupt)) + DEGREE
    sent = 64 + KEM + 2 * SIGNATURE + (members - 1) * (KEM + 160 + 2 * TAG) + (members - corrupt - 2) * rows * RESIDUE + (corrupt + 4) * DEGREE * RESIDUE
    sent += (BATCH * (VALUES + 1536) + DEGREE * (30 * levels + 2)) * RESIDUE * (2 * corrupt + 1) / members
    return sent / BATCH * ATTEMPTS


print("1. The model of a batch, against the printed price on Gyre's engine")
openings = (ATTEMPTS * OPENED + LAST) * RESIDUE
tags = (1 + (ATTEMPTS - 1) / BATCH + ATTEMPTS * ROUNDS) * 24 * TAG
print(f"   25 parties, 8 corrupt: {ahead(25, 8) / 1e6:.2f} MB ahead, {openings / 1e3:.0f} kB of openings and {tags / 1e3:.0f} kB of tags")
check("3.33 MB in all, 127 kB after the message", near(ahead(25, 8) + openings + tags, 3.33e6, 3) and near(openings + tags, 127e3, 3))

print("\n2. Values that need a MAC of their own, for each attempt")
groups = {"bits of the masks on the low part": (16 if CONTROLS else 14) * 1536, "one-hot vectors of the places": 41 * (32 + 40), "powers of the masks": 41 * (38 + 38)}
late = sum(groups.values())
print("   " + ", ".join(f"{name} {size:,}" for name, size in groups.items()) + f"; {late:,} in all")
check("27,572 values", late == 27572)

print("\n3. Helpers with an honest majority prepare, and T signers finish alone")


def checks(signers):
    """A check before each later opening: one masked element and one verdict for each signer, of eight residues each."""
    return (ATTEMPTS * (ROUNDS - 1) + 1) * (signers + 1) * 8 * RESIDUE


outside = ahead(25, 8) + late * 9 * RESIDUE * ATTEMPTS  # an outside helper hands over each value with its MAC
inside = ahead(25, 12) + late * 8 * RESIDUE * ATTEMPTS  # a holder deposits the MAC, and the signers hold the value
print(f"   outside, 17 signers, 25 helpers with 8 corrupt: signer {(openings + checks(17)) / 1e6:.2f} MB after the message, helper {outside / 1e6:.1f} MB")
print(f"   holders, 13 of 25 with 12 corrupt: signer {(ahead(25, 12) + openings + checks(13)) / 1e6:.1f} MB, helper {inside / 1e6:.1f} MB")
check("outside: a signer 0.11 MB, a helper 6.9 MB", near(openings + checks(17), 0.11e6, 2) and near(outside, 6.9e6, 2))
check("holders: a signer 3.9 MB, a helper 7.0 MB", near(ahead(25, 12) + openings + checks(13), 3.9e6, 2) and near(inside, 7.0e6, 2))
hand_off = late * 9 * RESIDUE * ATTEMPTS / 5  # five slots, one attempt in each, share a message
gyre_packed = 840e3 * 0.181  # helped Gyre, a helper's bytes for one attempt on five slots (gyre/helped.out)
gyre_plain = (3677e3 - 52e3) * 0.181  # the same on one slot at 13 of 25: helper and signer, less the signer's part after the message
by_bytes = gyre_packed * ahead(25, 12) / gyre_plain  # scaled by the unpacked price of the two circuits
by_values = gyre_packed * ATTEMPTS * DEALT / (98416 + 20532)  # scaled by unpacked tapes, with the masks of kept shows (gyre/helped.py)
print(f"   outside, packed: batch {by_bytes / 1e6:.2f} or {by_values / 1e6:.2f} MB, hand-off {hand_off / 1e6:.2f} MB")
check("packed: a batch of 0.87 or 0.91 MB, and a helper about 1.6 MB",
      near(by_bytes, 0.87e6, 2) and near(by_values, 0.91e6, 2) and near(by_bytes + hand_off, 1.6e6, 2) and near(by_values + hand_off, 1.6e6, 2))

# The 14 bits of a mask share two MACs over the field of q^8 elements. A coefficient that compares opens its bits less
# pooled masks that have MACs of their own: the mean under the worst key, and the cap of 274 once in a batch.
bits, rest = groups["bits of the masks on the low part"], late - groups["bits of the masks on the low part"]
compare = int(re.search(r"2\^14, worst key: \d+ comparisons on (\d+)", COUNTS)[1])
pool = ((BATCH - 1) * compare + 274) / BATCH * 14
pooled_inside = ahead(25, 12, pool) + (rest * 8 + 1536 * 16 + pool * 8) * RESIDUE * ATTEMPTS
pooled_outside = ahead(25, 8, pool) + (rest * 9 + bits + 1536 * 16 + pool * 9) * RESIDUE * ATTEMPTS
more = compare * 14 * RESIDUE * ATTEMPTS
print(f"   shared MACs and {pool:.0f} pooled masks: helper {pooled_outside / 1e6:.1f} MB outside, {pooled_inside / 1e6:.1f} MB among holders; signer {more / 1e3:.0f} kB more")
check("shared MACs: 4.9 and 5.1 MB, and 20 kB more for a signer", near(pooled_outside, 4.9e6, 2) and near(pooled_inside, 5.1e6, 2) and near(more, 20e3, 2))


def rounds(extra):
    """Rounds of an accepted attempt and of a signature, with extra rounds for each check."""
    accepted, rejected = ROUNDS + 1 + extra * ROUNDS, ROUNDS + extra * (ROUNDS - 1)
    return accepted, round((ATTEMPTS - 1) * rejected + accepted)


print(f"   rounds of an accepted attempt and of a signature: {rounds(2)} with two rounds for each check, {rounds(1)} with one")
check("19 and 85 rounds, or 13 and 59", (rounds(2), rounds(1)) == ((19, 85), (13, 59)))

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
