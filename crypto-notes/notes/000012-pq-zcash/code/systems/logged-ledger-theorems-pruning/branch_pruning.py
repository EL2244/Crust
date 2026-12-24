# branch_pruning.py: rules B1-B6 of the list of assumptions, on all small schedules of one or two upgrades.
# For each schedule we list what the blocks may read, and when a pruning validator drops it. Each control weakens one
# clause.
import bisect, itertools

HEIGHT, FIRST = 36, 7  # blocks in a run; length of the first branch's epochs


def schedule(branches):
    """branches: (start, lag, life, depth, ends of epochs). Returns br, ep and the first block of each epoch as lists, or None if B2 fails."""
    far = range(HEIGHT + 12)
    br = [max(i for i, b in enumerate(branches) if b[0] <= h) for h in far]
    ep = [bisect.bisect_right(branches[br[h]][4], h) for h in far]
    first = [0] + [h for h in far if h and ep[h - 1] < ep[h]]
    if any(b < a + sum(branches[br[b]][1:3]) for a, b in zip(first, first[1:])):
        return None
    return br, ep, first


def faults(branches, br, ep, first, undo, weak):
    lag, life, depth = ([branches[i][k] for i in br] for k in (1, 2, 3))
    seams = [h for h in range(1, HEIGHT) if (lag[h], life[h], depth[h]) != (lag[h - 1], life[h - 1], depth[h - 1])]
    held = lambda L: [] if weak == 'no hold' else [s for s in seams if s <= L < s + undo]

    def dropped(due, kept):  # B6: the first length L at which V drops an item
        return next((L for L in range(HEIGHT + undo) if due(L) and not any(map(kept, held(L)))), HEIGHT + undo)

    root_gone = [dropped(lambda L: L >= l + life[L] + undo, lambda s: True) for l in range(HEIGHT)]
    set_gone = [
        dropped(lambda L: L + 1 >= c + lag[L] + life[L] + undo, lambda s: weak != 'one set' or f == ep[s - 1] - 1)
        for f, c in enumerate(first[1:])
    ] + [HEIGHT + undo] * 9
    # the calendar of block h's branch
    own = lambda h, u: bisect.bisect_right(branches[br[h]][4], u)
    # B5
    closes = lambda h: own(h, h) < own(h, h + 1) if weak == 'own close' else ep[h] < ep[h + 1]
    fixed = {}
    for h in range(HEIGHT):
        if closes(h):
            fixed.setdefault(ep[h], h)

    found = set()
    for h in range(HEIGHT):  # V may judge block h at any greatest length from h to h + undo
        if set_gone[ep[h]] <= h + undo:
            found.add('set')  # V3 inserts into this set, and closing the epoch reads it
        past = [s for s in seams if s <= h][-1 if weak == 'last seam' else 0 :]
        for l in range(max(h - life[h] + 1, 0), h + 1):  # B4(a)
            e = ep[max(l - lag[h], 0)]
            p = e < own(h, l + life[h] - 1)
            if not all(
                (e >= ep[s - 1] or weak == 'free index' and l >= s) and
                # B4(b)
                (l >= s or depth[s] == depth[s - 1] and s < l + life[s - 1])
                for s in past
            ):
                continue
            # the header read anchor l by the rules of block l
            if e != ep[max(l - lag[l], 0)]:
                found.add('header')
            if root_gone[l] <= h + undo:
                found.add('root')
            if set_gone[e] <= h + undo or p and set_gone[e + 1] <= h + undo:
                found.add('set')
            if depth[l] != depth[h]:
                found.add('depth')
            if not e <= ep[h] <= e + p:
                found.add('window')
            if any(fixed.get(f) != first[f + 1] - 1 or first[f + 1] > l for f in range(e)):
                found.add('tree')
    return found


def upgrades(old, starts, moves):
    """New branches after old: any lag and life, the same or a greater depth, and a calendar that keeps the past (B1, B3)."""
    for start, lag, life, grow, move in itertools.product(starts, (1, 4), (1, 5), (0, 1), moves):
        past = [c for c in old[4] if c < start]
        ends = old[4] if move is None else past + list(range(start + move[0], HEIGHT + 30, move[1]))
        yield start, lag, life, old[3] + grow, ends


# the next epoch begins this many blocks on; later ones have this length
MOVES = [None] + list(itertools.product((0, 1, 4), (6, 9)))
runs = {1: [], 2: []}
for lag, life in itertools.product((1, 4), (1, 5)):
    genesis = 0, lag, life, 0, list(range(FIRST, HEIGHT + 30, FIRST))
    for one in upgrades(genesis, range(2 * FIRST, 3 * FIRST + 1), MOVES):
        for rules in [(genesis, one)] + [
            (genesis, one, two) for two in upgrades(one, (one[0] + 1, one[0] + 3), MOVES[:3])
        ]:
            s = schedule(rules)
            if s:
                runs[len(rules) - 1].append((rules, *s))

for weak, name in (
    (None, 'B1-B6'),
    ('one set', 'one set held at a seam'),
    ('no hold', 'nothing held at a seam'),
    ('last seam', 'anchors tested against the last seam only'),
    ('free index', 'no test of the index from the seam on'),
    ('own close', "epochs closed by the accepted block's branch"),
):
    for n in (1, 2):
        for undo in (1, 9):
            seen = [faults(*r, undo, weak) for r in runs[n]]
            print(
                '%s | upgrades %d, undo depth %d, schedules %d |' % (name, n, undo, len(seen)),
                ', '.join('%s %d' % (k, sum(k in x for x in seen)) for k in ('root', 'set', 'tree', 'depth', 'window')),
                flush=True,
            )

# The further rule on anchors: schedules on which B4 admits an anchor under an index other than the one in its header
for n in (1, 2):
    seen = [(len({b[1] for b in r[0]}) > 1, 'header' in faults(*r, 1, None)) for r in runs[n]]
    print(
        'index differs from the header | upgrades %d |' % n,
        ', '.join(
            'lag %s %d of %d' % (name, seen.count((k, True)), sum(x[0] == k for x in seen))
            for k, name in ((True, 'moved'), (False, 'kept'))
        ),
    )
