# Ids of transparent coins, symbolic and exhaustive: anyone may spend any coin (no proofs or signatures), 3 heights, up
# to 6 transactions.
# A txid is its transparent part. Prints states and moves that make or take an id twice, under all tests and with one
# test deleted.
import itertools


def run(off):
    seen = set()
    bad = [0]
    n = [0]

    def go(y, U, blk, made, taken, k):
        s = (y, U, blk, made, taken, k)
        if s in seen:
            return
        seen.add(s)
        n[0] += 1
        if y < 3:
            go(y + 1, U, frozenset(), made, taken, k)
        if not k:
            return
        for ins in [()] + [(q,) for q in U] + list(itertools.combinations(sorted(U), 2)):
            for salt in (0, 1) if not ins else (0,):
                tx = repr((ins, salt))
                q = (tx, 0 if ins or 'date' in off else y)
                V = U - set(ins)
                if q in V and 'held' not in off or q in blk and 'blk' not in off:
                    continue
                if q in made or set(ins) & taken:
                    bad[0] += 1
                    continue
                go(y, V | {q}, blk | {q}, made | {q}, taken | set(ins), k - 1)

    go(1, frozenset(), frozenset(), frozenset(), frozenset(), 6)
    return n[0], bad[0]


for off in [(), ('date',), ('blk',), ('held',)]:
    print('deleted:', *(off or ('none',)), '| states %d, ids made or taken twice %d' % run(off))
