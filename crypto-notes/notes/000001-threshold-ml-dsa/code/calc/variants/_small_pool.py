"""Layouts of a pool on squares (proofs/glaze-small-pool.md): counts, the cheapest layout for a size, and the places of all values."""
from functools import cache
from itertools import product

SLOTS, CAPS = 16384, (176, 192, 24)
CROSS = {1: [], 2: [(0, 1)], 3: [(0, 1), (0, 2), (1, 2)], 4: [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]}
up = lambda a, b: -(-a // b)
high = lambda points: 4 if points == 128 else 3


tree_ands = lambda size: sum(i >> d & 1 for i in range(size) for d in range(size.bit_length()))


def counts(n, points, flags=(0, 0, 0), tree=False):
    """Per coin: sources, square masks, plain values, products of two sources. The flags cross the chain's pairs, the low bits and the high bits.
    With tree the prefixes of each half come from a prefix circuit, and the first flag is zero."""
    free = 2 * flags[0] + 3 * flags[1] + len(CROSS[high(points)]) * flags[2]
    chain = tree_ands(up(n, 2)) + tree_ands(n // 2) + 1 if tree else n - 1
    return n + 3 + high(points), chain + 4 + (11 if points == 128 else 4) + 7 - free, 1, free


rounds = lambda n, flags=(0, 0, 0), tree=False: max((up(n, 2) - 1).bit_length() + 1 if tree else up(n, 2) - flags[0], 2 if flags[1] and flags[2] else 3)


def units(coins, points, flags):
    """Units that need a group of four, of three and of two."""
    return coins * flags[2] * (points == 128), coins * (flags[1] + flags[2] * (points == 64)), 2 * coins * flags[0]


def fits(groups, need, slots=SLOTS):
    """Units of four take slots of groups of four. Units of three take groups of three and then of four. Units of two take groups of two,
    then of three, then of four, where a slot holds two."""
    (g4, g3, g2), (u4, u3, u2) = groups, need
    left4, left3 = g4 * slots - u4, g3 * slots - u3
    left4, left3 = left4 + min(left3, 0), max(left3, 0)
    return g4 * slots >= u4 and left4 >= 0 and g2 * slots + left3 + 2 * left4 >= u2


def shape(coins, n, points, flags, groups, slots=SLOTS, tree=False):
    """Ciphertexts, pairs, opened squares and openings."""
    s, m, p, _ = counts(n, points, flags, tree)
    c = max(up((s + m + p) * coins, slots), 4 * groups[0] + 3 * groups[1] + 2 * groups[2])
    return c, c + 5 * groups[0] + 3 * groups[1] + groups[2], s * coins, (m + p) * coins


@cache
def best(coins, n, points, weights, crossed=True, slots=SLOTS, tree=False):
    """The layout inside the caps with the least bytes sent, for the weights of a ciphertext, a pair and an opening."""
    found = []
    for flags in product((0,) if tree else (0, 1), (0, 1), (0, 1)) if crossed else [(0, 0, 0)]:
        need = units(coins, points, flags)
        for g4 in range(up(need[0], slots), up(need[0], slots) + 3):
            for g3 in range(up(need[1], slots) + 2):
                g2 = next(g for g in range(up(need[2], slots) + 1) if g == up(need[2], slots) or fits((g4, g3, g), need, slots))
                x = shape(coins, n, points, flags, (g4, g3, g2), slots, tree)
                if fits((g4, g3, g2), need, slots) and x[0] <= CAPS[0] and x[1] <= CAPS[1]:
                    found.append((weights[0] * x[0] + weights[1] * x[1] + weights[2] * x[3], flags, (g4, g3, g2), x))
    return min(found)[1:] if found else None


def places(coins, n, points, flags, groups, slots=SLOTS, tree=False):
    """The list of pairs, and for each coin the places (ciphertext, slot) of its sources by name, of its square masks and of its plain value."""
    c = shape(coins, n, points, flags, groups, slots, tree)[0]
    pairs, starts, at = [(j, j) for j in range(c)], {2: [], 3: [], 4: []}, 0
    for size, count in zip((4, 3, 2), groups):
        for _ in range(count):
            pairs += [(at + a, at + b) for a, b in CROSS[size]]
            starts[size].append(at)
            at += size
    lanes = {k: iter([(j, i) for j in starts[k] for i in range(slots)]) for k in starts}
    a, h, where, taken, half = up(n, 2), high(points), [dict() for _ in range(coins)], set(), []

    def unit(size):
        if size == 2:
            for k in (2, 3):
                x = next(lanes[k], None)
                if x:
                    return [(x[0], x[1]), (x[0] + 1, x[1])]
            if not half:
                j, i = next(lanes[4])
                half.extend([[(j + 1, i), (j + 3, i)], [(j, i), (j + 2, i)]])
            return half.pop()
        j, i = (size == 3 and next(lanes[3], None)) or next(lanes[4])
        return [(j + e, i) for e in range(size)]

    wants = [(h, ["h%d" % e for e in range(h)])] * flags[2] + [(3, ["l0", "l1", "l2"])] * flags[1] + [(2, ["c0", "c1"]), (2, ["c%d" % a, "c%d" % (a + 1)])] * flags[0]
    for size, names in sorted(wants, key=lambda x: -x[0]):
        for k in range(coins):
            for name, x in zip(names, unit(size)):
                where[k][name] = x
                taken.add(x)
    free = ((j, i) for j in range(c) for i in range(slots) if (j, i) not in taken)
    names = ["c%d" % e for e in range(n)] + ["l0", "l1", "l2"] + ["h%d" % e for e in range(h)] + ["r%d" % e for e in range(counts(n, points, flags, tree)[1])] + ["mu"]
    for k in range(coins):
        for name in names:
            if name not in where[k]:
                where[k][name] = next(free)
    return c, pairs, where


def row_sums(c, pairs):
    near = [dict() for _ in range(c)]
    for x, y in pairs:
        near[x][y] = near[y][x] = 2 if x == y else 1
    degree = [sum(r.values()) for r in near]
    return [sum(v * degree[y] for y, v in near[x].items()) for x in range(c)]
