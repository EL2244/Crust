"""Minutes that the channel wallet waits before it can forward a payment that it has received.

Blocks are a Poisson process, 75 s apart on average, with no forks. The receipt is mined in block h.
The user gives the order an exponential time later, ten minutes on average. The servers for private
reads run 8 to 32 blocks behind the chain.
"""

import random

RUNS = 40000
rng = random.Random(7)


def final(h):
    """Least chain length at which block h is 100 deep."""
    return h + 101


def below_anchor(h):
    """Least chain length whose anchor, a multiple of 8 at least 8 deep, lies above block h."""
    return 8 * (h // 8 + 1) + 8


RULES = {'final': final, 'below the anchor': below_anchor}
waits = {name: [] for name in RULES}
for _ in range(RUNS):
    h, lag, order = rng.randrange(8), rng.randint(8, 32), rng.expovariate(1 / 600)
    time = [0.0]  # time[i]: when block h + i is mined
    for _ in range(140):
        time.append(time[-1] + rng.expovariate(1 / 75))
    for name, rule in RULES.items():
        last_block = rule(h) + lag - 1  # the block that gives the chain this length
        waits[name].append(max(0.0, time[last_block - h] - order) / 60)

print(f'{RUNS} receipts; minutes from the order until the note can be spent')
for name, w in waits.items():
    w.sort()
    print(f'{name}: mean {sum(w) / RUNS:.1f}, 99th percentile {w[RUNS * 99 // 100]:.0f}, longest {w[-1]:.0f}')
