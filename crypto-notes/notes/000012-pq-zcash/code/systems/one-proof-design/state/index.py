"""Hash calls and storage for the index of Appendix G, after ten years.

A stratum is a tree of nodes with eight slots. New entries go into its top node. A node that overflows lets the
entries of its fuller side sink by one level. An update proves one call for each old node that it opens, one for each
new node, and the calls of the trie that it reads. Strata are independent, so we simulate a sample."""
import random
from math import factorial, log2

TOP, SLOTS, GROUP, TEN_YEARS = 26, 8, 64 * 75, 10 * 365.25 * 86400


def add(nodes, key, entries, seen):
    """key is (depth, path); entries keep their 31 bits, and the bit at the node's depth names the child."""
    seen.setdefault(key, key in nodes)
    held, (d, path) = nodes.get(key, []) + entries, key
    while len(held) > SLOTS:
        sides = ([e for e in held if not e >> (30 - d) & 1], [e for e in held if e >> (30 - d) & 1])
        b = len(sides[1]) > len(sides[0])
        add(nodes, (d + 1, 2 * path + b), sides[b], seen)
        held = sides[1 - b]
    nodes[key] = held


def poisson(mean, rng):
    n, t = 0, rng.expovariate(1)
    while t < mean:
        n, t = n + 1, t + rng.expovariate(1)
    return n


def above(m):
    """Expected nodes above the strata that m uniform nullifiers touch."""
    return sum(2**d * (1 - (1 - 2.0**-d)**m) for d in range(TOP))


rng = random.Random(1)
for rate in (1, 100, 50_000):
    m = rate * 2 * GROUP                                   # nullifiers in one trie
    total, per = TEN_YEARS * rate * 2 / 2**TOP, m / 2**TOP
    sample, calls, steps, added = [], 0, 0, 0
    for _ in range(max(2, int(100_000 / total))):
        nodes, n, end = {}, 0, poisson(total, rng) if total < 50 else total
        while n < end:
            k, seen = max(1, poisson(per, rng)) if per < 1 else poisson(per, rng), {}
            add(nodes, (0, 0), [rng.getrandbits(31) for _ in range(k)], seen)
            n += k
            if n > 0.9 * end and k:
                calls, steps, added = calls + len(seen) + sum(seen.values()), steps + len(seen), added + k
        sample.append(nodes)
    depth = [next(d for d in range(32) if (d, e >> (31 - d)) not in s)
             for s in sample for e in (rng.getrandbits(31) for _ in range(4000 // len(sample) + 1))]
    entries, count = sum(len(h) for s in sample for h in s.values()), sum(map(len, sample))
    # A node's entries are a set, less the bits that its place implies, with four bits for their number.
    bits = sum(len(h) * (31 - d) - log2(factorial(len(h))) + 4 for s in sample for (d, _), h in s.items()) / entries
    mean, rest = sum(depth) / len(depth), 3 * above(m) / m + 1      # old and new nodes above, and the trie's nodes and chain
    print(f"{rate:,} per second: {total:,.0f} entries in a stratum, {entries / count:.1f} in a node")
    print(f"  exclusion path: {TOP + mean:.1f} calls, at most {TOP + max(depth)}; under fixed keys, two calls to a node, {TOP + 2 * mean:.1f}")
    print(f"  update, per nullifier: {calls / added + rest:.1f} calls; under fixed keys {2 * calls / added + rest:.1f}")
    print(f"  the same with three more calls for each new node, for its need, its give and the stack: "
          f"{(calls + 3 * steps) / added + rest + 3 * above(m) / m:.1f}; {(2 * calls + 3 * steps) / added + rest + 3 * above(m) / m:.1f}")
    print(f"  storage: {bits:.1f} bits an entry, {bits * total * 2**TOP / 8e9:,.1f} GB, with no digest kept")
