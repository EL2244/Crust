#!/usr/bin/env python3
# The queue of unmined payments under the cap of rule K0 (Appendix D of notes/systems/hash-node-design.md).
# Reference payments arrive at a steady rate and are mined first in, first out. Blocks arrive as a Poisson
# process, with no difficulty adjustment. A version takes the default expiry of Section A.9.3 and is not renewed.
# A block found within "delay" seconds of the one before carries no version.
import random
from math import exp
from collections import deque

E, G, SPACING = 4096, 128, 75
VALUES = 4              # values that a reference payment records
OBJECT = 71155          # bytes of a version's proof
KEPT = 18               # blocks for which a relay keeps an object after it leaves the pool (Section A.10)
BLOCKS = 2000000


def cap(depth, tier):
    "Rule K0: the values that one block may add to one epoch."
    return min(2 ** tier, (2 ** depth - 2 ** 16 - 1) // (E + 191))


def expiry(tip):
    h = 8 * ((tip - 10) // 8)
    return (h + G + 1) // 64 * 64 - 1


def run(room, rate, delay, seed=1):
    "Mean and greatest number of waiting versions when a block is found, and the share that expires."
    rng = random.Random(seed)
    queue, waiting, total, peak, arrived, expired = deque(), 0.0, 0.0, 0.0, 0.0, 0.0
    for tip in range(1000, 1000 + BLOCKS):
        gap = rng.expovariate(1 / SPACING)
        queue.append([expiry(tip), rate * gap])
        arrived += rate * gap
        waiting += rate * gap
        while queue[0][0] <= tip:           # expiries never fall along the queue
            expired += queue[0][1]
            waiting -= queue.popleft()[1]
        total += waiting
        peak = max(peak, waiting)
        left = room if gap >= delay else 0
        while queue and left > 0:
            taken = min(left, queue[0][1])
            left -= taken
            waiting -= taken
            queue[0][1] -= taken
            if left > 0:
                queue.popleft()
    return total / BLOCKS, peak, expired / arrived


print('depth | load per second | delay, s | empty blocks | backlog in blocks of load | '
      'GB of proofs: backlog, all kept, peak | expired')
for depth, tier, rates in ((27, 15, (90, 100)), (28, 16, (100, 180, 200))):
    room = cap(depth, tier) / VALUES
    for rate in rates:
        for delay in (0, 2, 5):
            mean, peak, lost = run(room, rate, delay)
            mined = KEPT * rate * SPACING
            print('%d | %d | %d | %.1f%% | %.1f | %.1f, %.1f, %.0f | %.3f%%' % (
                depth, rate, delay, 100 * (1 - exp(-delay / SPACING)), mean / (rate * SPACING),
                mean * OBJECT / 1e9, (mean + mined) * OBJECT / 1e9, (peak + mined) * OBJECT / 1e9, 100 * lost))

print()
print('Spam by transactions of 60 cells, which record 240 values and pay 240 fee units')
for depth, tier in ((27, 15), (28, 16)):
    c = cap(depth, tier)
    spare = c - 100 * SPACING * VALUES
    print('depth %d: cap %d values, %.1f payments per second; spare room at 100 per second %d values, '
          '%.1f transactions; a whole block %.1f transactions, %d fee units'
          % (depth, c, c / VALUES / SPACING, spare, spare / 240, c / 240, c))
