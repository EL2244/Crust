# reach.py: how far a wallet's random dials land from a miner. Each node dials eight listeners, in random order,
# and is granted a rate while the listener has grants left. Offers go from a chosen peer to those who chose it.
import collections, random


def run(nodes, listening, grants, dials, seed):
    rng = random.Random(seed)
    listeners = list(range(int(nodes * listening)))
    chosen, given, order = {}, collections.Counter(), list(range(nodes))
    rng.shuffle(order)
    for x in order:
        chosen[x] = []
        for y in rng.sample(listeners, 9):
            if y != x and len(chosen[x]) < 8 and given[y] < grants:
                given[y] += 1
                chosen[x].append(y)
    count = collections.Counter()
    for miner in rng.sample(listeners, 10):
        hops, front = {miner: 0}, [miner]
        while front:
            step = []
            for x in front:
                for y in chosen[x]:
                    if y not in hops:
                        hops[y] = hops[x] + 1
                        step.append(y)
            front = step
        for _ in range(300):
            k = min(hops.get(y, 99) for y in rng.sample(listeners, dials))
            count[min(k, 3) if k < 99 else 9] += 1
    return [(count[0] + count[1]) / 3000, count[2] / 3000, count[3] / 3000, count[9] / 3000,
            sum(not c for c in chosen.values()) / nodes]


for n, share, grants in (200, 1, 10), (1000, 1, 10), (1000, .5, 10), (1000, .2, 10), (1000, .2, 128):
    for dials in 1, 8:
        runs = [run(n, share, grants, dials, s) for s in range(10)]
        print('nodes', n, 'listen', share, 'grants', grants, 'wallet dials', dials, '<=1, 2, 3+, never; no grant:',
              [round(sum(x) / 10, 2) for x in zip(*runs)])
