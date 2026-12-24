# digests of one class that a node of the history proof names, by counting over tags: one shape, and two shapes on one
# constant
import collections


def names(sh, l, b, a):
    t, d, nb = sh[l]
    h = d - 3 * (b // 2) - 3
    if h < -1 or h == -1 and b & 1 or a >> d >= t:
        return []
    H = 1 if h == -1 else h
    y = (a % 2**d) >> H
    e = (
        ('01' if y == 0 else '')
        if h == -1
        else ('015' if y == 0 else '') if b & 1 else {0: '012', 1: '456', 5: '37'}.get(y, '')
    )
    return [
        ((5, l, b - 1, a + (int(x) - y << H)) if b else (4, l, nb, a + (int(x) - y << H)), s) for s, x in enumerate(e)
    ]


SA = [(44, 15, 7), (32, 14, 4), (24, 13, 5)]
SB = [(56, 16, 7), (36, 16, 4), (25, 16, 5)]
SC = [(44, 17, 7), (32, 16, 4), (24, 15, 5)]
for n, S in (('shape a', [SA]), ('shape b', [SB]), ('shapes b, c', [SB, SC])):
    k = 0
    nm = collections.defaultdict(set)
    for l in range(3):
        for b in range(12):
            for a in range(1 << 18):
                c = collections.Counter(x for x, s in {y for sh in S for y in names(sh, l, b, a)})
                if c:
                    k = max(k, max(c.values()))
                    [nm[x].add((b, a)) for x in c]
    print(n, 'k', k, 'most naming classes of one class', max(map(len, nm.values())), 'classes named', len(nm))
