# The size rule on a toy. G is an injective tuple (no clash). Fan-in 2, types leaf L, node N, void V. All objects to
# height 2 and a sample at height 3 are shown under all cuts, and a dead slot may be rewritten with any type and size.
# Format 'full': q1 holds type, size, name of every slot. Control 'names': q1 holds names only.
import itertools

CAP = 8


def run(fmt):
    # shown record: type, height, size, name, (q1, slots)
    lv = [[('L', 0, 0, ('leaf', i), None) for i in range(2)] + [('V', 0, 0, 0, None)]]
    below = {}
    decl = {}
    kinds = {}
    pool = list(lv[0])
    for ht in (1, 2, 3):
        new = {}
        kids = [x for x in pool if x[1] < ht]
        if ht == 3:
            kids = [x for i, x in enumerate(kids) if x[1] == 2 or i < 3][:400]
        pairs = itertools.product(kids, kids) if ht < 3 else ((a, b) for a in kids for b in kids[:3])
        for pr in pairs:
            nm = [('e', ht, x[0], c, x[2], x[3]) for c, x in enumerate(pr)]
            opt = [
                [(x[0], x[2], x)]
                + ([('L', 0, None)] + [('N', s, None) for s in range(0, CAP, 2)] if x[0] != 'V' else [])
                for x in pr
            ]
            for sl in itertools.product(*opt):
                if not any(s[2] and s[0] != 'V' for s in sl):
                    continue
                sz = 2 + sum(s[1] for s in sl)
                if sz > CAP:
                    continue
                q = (ht, tuple((s[0], s[1], n) if fmt == 'full' else n for s, n in zip(sl, nm)))
                kinds.setdefault(q, set()).add(tuple(s[0] for s in sl))
                for c, s in enumerate(sl):
                    if s[2]:
                        decl[q, c] = s[1]
                        if s[0] == 'N':
                            below.setdefault((q, c), set()).add(s[2][4])
                new[('N', ht, sz, ('n', q), q)] = 1
        pool += list(new)
    bad = 0
    for (q, c), qs in below.items():
        # sizes that the child's slots have where they are live
        need = sum(1 + decl.get((x, d), 0) for x in qs for d in (0, 1))
        bad += need > decl[q, c]
    print(
        fmt,
        'items',
        len(decl),
        'size rule violated',
        bad,
        'first queries with two type lists',
        sum(len(v) > 1 for v in kinds.values()),
    )


run('full')
run('names')
