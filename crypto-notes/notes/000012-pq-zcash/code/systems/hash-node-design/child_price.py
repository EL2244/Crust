#!/usr/bin/env python3
# The prices in Section E.2 of notes/systems/hash-node-design.md, in hash calls.
# Sizes of proofs and verifiers are read from the outputs in shapes/.
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
search = (HERE / 'shapes/search.out').read_text()
DAY = 86400
EPOCH = 4096 * 75 / DAY                 # days
YEAR = 365.25 / EPOCH                   # epochs
INPUTS, SIGNATURE = 3, 330              # inputs of a cell; calls of a signature check (Section A.6)
rounds = (HERE / 'shapes/rounds.out').read_text()
RELEASE = tuple(int(x) for x in re.search(r'C_S +\d+ +\d+ +(\d+) +\d+ +(\d+)', rounds).groups())   # bytes, calls
HIDING_STEP = 132                       # calls that a hiding step adds to its child's verifier


def read(depth):
    "A nullifier (2 calls, and 1.5 for its mask), the gap leaf, the path and the link of the epoch chain."
    return 2 + 1.5 + 1 + depth + 1


bare = tuple(map(int, re.search(r'no child.*\n.*proof (\d+), calls (\d+)', search).groups()))
child = (min(map(int, re.findall(r'costs its parent (\d+)', search))), RELEASE[1] + HIDING_STEP)
print('child, calls: cheapest %d, default %d' % child)
for name, depth in (('small', 28), ('large', 36)):
    r = read(depth)
    reads = [c / INPUTS / r for c in child]
    print('%s set: a read %.1f calls; the child is worth %.1f to %.1f reads for each input' % (name, r, *reads))
    print('  cheaper at one read per epoch beyond %.0f to %.0f days' % tuple(x * EPOCH for x in reads))
    print('  against the lower bound with healing in two epochs, beyond %.0f to %.0f days'
          % tuple(2 * (x + 1) * EPOCH for x in reads))
    print('  30 years at the price of the child: healing after %.1f to %.1f years'
          % tuple(30 / (x + 1) for x in reversed(reads)))
    year = INPUTS * YEAR * r
    print('  reads by the aggregator: %.0f calls per payment and year; a verifier of %d calls after %.0f days'
          % (year, RELEASE[1], RELEASE[1] / year * 365.25))
print('no child: %.1f kB, verifier %d calls; with a child: %.1f kB, %d calls'
      % (bare[0] / 1000, bare[1], RELEASE[0] / 1000, RELEASE[1]))
print('checkpoint beside the proof: %.0f kB, %d calls, %.1f times the release'
      % ((bare[0] + RELEASE[0]) / 1000, bare[1] + RELEASE[1], (bare[1] + RELEASE[1]) / RELEASE[1]))
print('the child in signature checks: %.1f to %.1f' % tuple(c / SIGNATURE for c in child))
