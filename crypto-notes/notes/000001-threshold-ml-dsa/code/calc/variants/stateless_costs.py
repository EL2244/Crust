#!/usr/bin/env python3
"""Products, bytes, rounds and stream values of the stateless signer on the Gyre circuit, for one party at N = 3f + 1
(proofs/stateless.md, sections 2 and 6). Run: python3 stateless_costs.py
The formulas are tested on the run of stateless_gyre_counts.py, whose stored output this script reads.
"""
import re
import sys
from math import ceil, comb, log2
from pathlib import Path

Q, BETA, L, K = 8380417, 196, 1280, 1536
SLOTS_Y, SLOTS_W = 1288, 1544  # the two pools of slots
ROUNDS = 18  # of one attempt; the last runs once a signature
LAST = 640  # values in the last round: m, two coefficients to a value


def circuit(n, seeded=True):
    """The products of one attempt (a sum of products that is sent as one value counts once), the terms of its three checks,
    and the inputs and masks of products that the hidden streams feed."""
    m_short, m2_short = seeded and 4 * comb(n, (n - 1) // 3) <= 511, seeded and n == 4  # masks as sums of short parts
    slots = SLOTS_Y + SLOTS_W
    bits = 23 * slots + 4 * SLOTS_W + 3 + (0 if m2_short else K) + (0 if m_short else 6 * L)
    trits = (0 if m2_short else 2 * K) + (0 if m_short else 2 * L)
    trits += 3 if trits else 0
    first = bits + trits + 2 * slots + 10 * SLOTS_W  # rounds 1 and 2, with ten products of neighbouring bits for the carry
    second = slots + trits + SLOTS_W  # round 5, with the first sign
    third = (1 + 5 + 2 + 2 + 1) * K + 308  # rounds 8 to 12, and the digits in round 13, five to a value
    products = first + second + third
    inputs = bits + trits + slots + (L if m_short else 0) + (K if m2_short else 0)
    # Round 12 sums two products, and round 13 ten.
    return dict(products=products, carry=11 * SLOTS_W + third, terms=[first, second, third + K + 9 * 308],
                draws=inputs + products - (bits + slots + trits))


def chance(n):
    """The two windows alone."""
    window = 2 * 261675 + 1 if n == 4 else 261683 + 261682 + 1
    return (1 - 16 * BETA / Q) ** L * (16 * window / Q) ** K


def streams(n, draws, products):
    """A draw reads each seed of the party once, and the zero of a product f times."""
    f = (n - 1) // 3
    return comb(n - 1, f) * (draws + f * products)


def levels(terms, share):
    """The halving rounds of one party's sumcheck."""
    return ceil(log2(terms * share))


def check_streams(n, degree=16, last=4):
    """Stream values for the three checks in calm. A proof has two masks for each halving round and four for its last round, which
    each party draws for each prover. Its three vanishing masks for another prover read only the seeds that this prover lacks."""
    f = (n - 1) // 3
    masks = sum(2 * levels(terms, (2 * f + 1) / n) + last for terms in circuit(n)["terms"])
    return degree * (comb(n - 1, f) * n * masks + comb(n - 2, f - 1) * (n - 1) * 3 * 3)


def attempt(n, live, value=23 / 8, tag=32, degree=16, seeded=True, provers=None):
    """Bytes sent and received in one attempt up to the public test, in calm (live = n) or beside f silent parties (live = 2f + 1). Only
    live parties lie in a window and prove. Out of calm each of them sends all its points, those of the plain opening too (Table C).
    The checks run in a field of the given degree. The cookie and the tag on each answer to the coordinator are left out."""
    f, c = (n - 1) // 3, circuit(n, seeded)
    share, tags, provers = (2 * f + 1) / live, (n - 1) * tag, provers or live
    plain = K * (f + 1) / n if live == n else K
    up, down = (c["products"] * share + plain) * value, (c["products"] + K) * value
    for terms in c["terms"]:  # a check: sum, proof, ends and tags
        proof = (2 * levels(terms, share) + 3 + 3 * provers) * degree * value
        up, down = up + proof + 2 * tags, down + live * proof + 2 * tags
    up += (308 + 2816) * value + 2 * tags  # the openings of w1, and of psi and psi'
    down += f * (308 + 2816) * value + 2 * tags
    return up, down


def signature(n, live, w):
    """Bytes sent for one signature with w attempts at a time. The points of m open once, for the first attempt that passes."""
    return w / (1 - (1 - chance(n)) ** w) * attempt(n, live)[0] + LAST * 23 / 8


def check(name, holds, control):
    print("pass" if holds else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    if control or not holds:
        sys.exit(1)


# With Gyre's carry (24 products a coefficient) and its 2,830 slots, the count at N = 13 is that of ../gyre/circuit.py.
as_gyre = lambda c: c["products"] - c["carry"] + 24 * K - 26 * (SLOTS_Y + SLOTS_W - 2830) - 4 * (SLOTS_W - K)
check("137,077 products with Gyre's carry and slots", as_gyre(circuit(13)) == 137077, as_gyre(circuit(10)) == 137077)
run = (Path(__file__).parent / "stateless_gyre_counts.out").read_text()
sent = {(int(n), int(n) - int(f)): (float(mean), int(drawn)) for n, f, mean, drawn in re.findall(r"N = (\d+), (\d+) silent: .* mean ([\d.]+); each party draws (\d+)$", run, re.M)}
for n in (4, 7):
    count = lambda seeded: attempt(n, n, value=1, tag=0, seeded=seeded)[0]
    check(f"{count(True):,.0f} values at N = {n}, as a party of the run sent in the mean", abs(count(True) - sent[n, n][0]) < .1,
          abs(count(False) - sent[n, n][0]) < .1)
hints = {int(n): float(x) for n, x in re.findall(r"N = (\d+): ([\d.]+) \+- [\d.]+ of the attempts inside", run)}
for n, rate, error in re.findall(r"N = (\d+): ([\d.]+) \+- ([\d.]+) pass", run):
    n, near = int(n), lambda n: abs(chance(n) * hints[n] - float(rate)) < 3 * float(error)
    check(f"the chance at N = {n}, {chance(n):.4f} for the windows and {chance(n) * hints[n]:.4f} with hints, lies within three errors of the "
          f"run's {rate}", near(n), near(11 - n))
check("336 and 2,475 stream values for a masked product at N = 10 and 13", (streams(10, 1, 1), streams(13, 1, 1)) == (336, 2475),
      (streams(10, 1, 0), streams(13, 1, 0)) == (336, 2475))
for n, live in ((4, 3), (7, 5)):
    count = lambda provers: attempt(n, live, value=1, tag=0, provers=provers)[0]
    check(f"{count(live):,.0f} values beside f silent at N = {n}, as in the run", abs(count(live) - sent[n, live][0]) < .1,
          abs(count(n) - sent[n, live][0]) < .1)
for n in (4, 7):
    count = lambda last: streams(n, circuit(n)["draws"], circuit(n)["products"]) + check_streams(n, last=last)
    check(f"{count(4):,} stream values at N = {n}, as in the run", count(4) == sent[n, n][1], count(2) == sent[n, n][1])
# The mean over the batch in which an attempt first passes, where m opens once. The control opens it for each attempt that passes.
p, up = chance(7), attempt(7, 7)[0]
fail = (1 - p) ** 8
mean = lambda opened: sum(fail ** k * (1 - fail) * ((k + 1) * 8 * up + opened * LAST * 23 / 8) for k in range(400))
check("the bytes of a signature at N = 7, eight at a time, as a sum over batches", abs(mean(1) - signature(7, 7, 8)) < 1,
      abs(mean(8 * p / (1 - fail)) - signature(7, 7, 8)) < 1)
print(f"the carry sends {circuit(4)['carry']:,} values, against {24 * K:,} in Gyre")
print(f"a cookie and a tag of 32 bytes on each answer to the coordinator add at most {max(100 * 64 * ROUNDS / attempt(n, n)[0] for n in (4, 7, 10, 13)):.2f}% to the bytes sent")
for n in (4, 7, 10, 13):
    c, p, quorum = circuit(n), chance(n), 2 * ((n - 1) // 3) + 1
    calm, alone, down = signature(n, n, 1), signature(n, quorum, 1), attempt(n, n)[1] / p
    print(f"N = {n}: {c['products']:,} products, chance {p:.3f}, "
          f"{(streams(n, c['draws'], c['products']) + check_streams(n)) / 1e6:.1f} million stream values, "
          f"received over sent {down / calm:.2f}, sent beside f silent over sent in calm {alone / calm:.2f}")
    for w in (1, 4, 8):
        done = 1 - (1 - p) ** w
        print(f"  {w} at a time: {signature(n, n, w) / 1e6:.2f} MB sent ({signature(n, quorum, w) / 1e6:.2f} beside f silent), "
              f"{(ROUNDS - 1) / done + 1:.1f} rounds")
