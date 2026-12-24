# Covers of the tree ledger (Section 5): Lemma 5 on one pair of trees, and Proposition 1 on eras.
# A node is (lane, level, first place); places are counted from the start of the chain.
import random


def left_siblings(start, place):
    """Left siblings of a place, in the tree whose first place is start."""
    e = place - start
    return [(j, start + (e >> (j + 1) << (j + 1))) for j in range(e.bit_length()) if e >> j & 1]


def cover(y, eras, has_table, omit=''):
    """The cover of epoch y, its late leaves and its replaced nodes. eras lists (first place, height)."""
    nodes, late, replaced = [], [], []
    for z in (y, y - 1)[: 1 if omit == 'second lane' else 2]:
        if z < 0:
            continue
        lane, place = z % 2, z // 2
        i = max(a for a, (start, _) in enumerate(eras) if start <= place)
        earlier = eras[: max(i - 1, 0)] if omit == 'last root' else eras[:i]
        todo = left_siblings(eras[i][0], place) + [(height, start) for start, height in earlier]
        while todo:
            j, lo = todo.pop()
            if has_table(lane, j, lo, place):
                nodes.append((lane, j, lo))
            elif j == 0:
                late.append((lane, 0, lo))
            else:
                replaced.append((lane, j, lo))
                todo += [(j - 1, lo), (j - 1, lo + 2 ** (j - 1))]
    return nodes, late, replaced


def epochs(nodes):
    return sorted(2 * x + lane for lane, j, lo in nodes for x in range(lo, lo + 2**j))


def on_time(lane, j, lo, place):
    return True


def lagging(lane, j, lo, place):
    """A level-j table with last place x serves the places from x + 2^j on."""
    return place >= lo + 2**j - 1 + 2**j


def schedule(heights):
    eras, start = [], 0
    for h in heights:
        eras.append((start, h))
        start += 2**h
    return eras, 2 * start


def run(eras, horizon, has_table):
    """Check that every cover partitions [0, y-2]; return the largest counts."""
    most = most_late = most_replaced = 0
    for y in range(horizon):
        nodes, late, replaced = cover(y, eras, has_table)
        assert epochs(nodes + late) == list(range(max(y - 1, 0)))
        most = max(most, len(nodes) + len(late))
        most_late = max(most_late, len(late))
        most_replaced = max([most_replaced] + [sum(r[0] == lane for r in replaced) for lane in (0, 1)])
    return most, most_late, most_replaced


print('Lemma 5: largest cover, over all epochs of one pair of trees')
for J in range(1, 12):
    eras, horizon = schedule([J])
    a, b = run(eras, horizon, on_time), run(eras, horizon, lagging)
    print(
        f'  J {J}, {horizon} epochs: on time {a[0]} (bound {2 * J}); with lag {b[0]} (bound {4 * J - 2}),'
        f' late leaves {b[1]}, replaced in a lane {b[2]}'
    )

random.seed(1)
eras, horizon = schedule([6])
for trial in range(200):
    missing = {(lane, j, lo) for lane in (0, 1) for j in range(7) for lo in range(0, 64, 2**j) if random.random() < 0.4}
    run(eras, horizon, lambda lane, j, lo, place: (lane, j, lo) not in missing)
print('Covers partition [0, y-2] under 200 random sets of missing tables, J 6')

print('Proposition 1: largest cover with lag, over all epochs')
for name, heights in (
    ('one era of each height 1..7', range(1, 8)),
    ('one era of each height 1..10', range(1, 11)),
    ('4 eras of each height 1..8', [h for h in range(1, 9) for _ in range(4)]),
    ('2^i eras of each height i in 1..5', [h for h in range(1, 6) for _ in range(2**h)]),
):
    eras, horizon = schedule(heights)
    most, late, _ = run(eras, horizon, lagging)
    print(f'  {name}: {horizon} epochs, {len(eras)} eras, cover {most}, late leaves {late}')

eras, horizon = schedule(range(1, 8))
print(f'Pairs of epochs in which one note could be spent twice, over {horizon} epochs with eras of height 1..7')
for omit in ('', 'second lane', 'last root', 'window'):
    double = 0
    for y in range(horizon):
        nodes, late, _ = cover(y, eras, lagging, omit)
        seen = set(epochs(nodes + late)) | ({y} if omit == 'window' else {y, y - 1})
        double += sum(x not in seen for x in range(y + 1))
    print(f'  {"without the " + omit if omit else "all rules"}: {double}')
