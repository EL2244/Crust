"""The growth g that clause G1 of notes/systems/seal-ledger-rules.md needs under a short-window rule for targets.

The next target is the mean of the last WINDOW targets, scaled by the time they took over the time planned.
That time runs between medians of MEDIAN timestamps, and its correction is damped and clamped.
"""
import random
from collections import deque
from math import ceil, log2

SPACING, WINDOW, MEDIAN, DAMPING, CLAMP = 75, 17, 11, 4, (0.84, 1.32)
BLOCKS, DEPTH, SPAN, PERIOD = 600_000, 1152, 2 ** 16, 600
LOG_NF = log2(50 * 365.25 * 86400 / SPACING)


def run(q, seed):
    """A share q of the hash rate is idle for PERIOD blocks, then mines openly for PERIOD blocks, and so on."""
    random.seed(seed)
    times, targets = [i * SPACING for i in range(40)], [1 / (SPACING * (1 - q))] * 40
    median = lambda h: sorted(times[h - MEDIAN:h])[MEDIAN // 2]
    least, honest, g, works, span = deque(), 0, 1, [], WINDOW * SPACING
    for i in range(BLOCKS):
        h = len(times)
        damped = span + (median(h) - median(h - WINDOW) - span) / DAMPING
        target = sum(targets[-WINDOW:]) / WINDOW * min(max(damped / span, CLAMP[0]), CLAMP[1])
        work, active = 1 / target, q > 0 and i % (2 * PERIOD) >= PERIOD
        if i > 2000:
            g = max(g, work / least[0][1])
        times.append(times[-1] + random.expovariate((1 if active else 1 - q) / work))
        targets.append(target)
        works.append(work)
        if not (active and random.random() < q):      # an honest block: keep the least work of the last DEPTH
            honest += 1
            while least and least[-1][1] >= work:
                least.pop()
            least.append((honest, work))
            if least[0][0] <= honest - DEPTH:
                least.popleft()
    spans = [works[k:k + SPAN] for k in range(0, BLOCKS - SPAN, SPAN)]
    return g, [max(s) * SPAN / sum(s) for s in spans]


for seed in (1, 2, 3):
    g, peaks = run(0, seed)
    print(f"constant hash rate, seed {seed}: g = {g:.2f}; greatest over mean work in 2^16 blocks"
          f" {min(peaks):.2f} to {max(peaks):.2f}, ripe after {128 * min(peaks):.0f} to {128 * max(peaks):.0f} blocks")
for q in (1 / 3, 0.4):
    g, _ = run(q, 1)
    bound = 12 + LOG_NF + 1140 / g * log2(4 * q * (1 - q))
    print(f"q = {q:.3f} on and off: g = {g:.2f}; bound (a)", "vacuous" if bound >= 0 else f"2^{ceil(bound)}")
