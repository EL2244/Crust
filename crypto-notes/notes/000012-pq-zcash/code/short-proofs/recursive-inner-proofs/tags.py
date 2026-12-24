# Parent tag, slot and rank of every tag in the first and last stratum of each level, every format (the total scales one
# stratum by t); leaves: offsets of roots in shared steps
FM = {
    'H': (0x333, ((56, 16, 8), (36, 16, 5), (25, 16, 6)), 844),
    'Sv': (0x332, ((45, 15, 8), (32, 14, 6), (24, 13, 6)), 634),
    'H cube root': (0x335, ((76, 16, 8), (55, 15, 5), (46, 13, 6)), 877),
    'Sv cube root': (0x334, ((61, 15, 8), (44, 14, 6), (34, 13, 6)), 664),
    'H unique': (0x337, ((132, 13, 8), (127, 10, 5), (121, 8, 3)), 1298),
    'Sv unique': (0x336, ((125, 12, 8), (137, 7, 6)), 1474),
}
for nm, (cn, LV, ns) in FM.items():
    tg = lambda k, l, b, a: a | k << 32 | l << 36 | b << 40 | cn << 48
    tot = ns
    bad = 0
    for l, (t, d, nc) in enumerate(LV):
        for j in (0, t - 1):
            par = {}
            kid = {}

            def link(c, p, s):
                global bad
                bad += par.setdefault(c, (p, s)) != (p, s) or kid.setdefault((p, s), c) != c or rank(c) >= rank(p)

            rank = lambda x: (x >> 32 & 15, x >> 40 & 255) if isinstance(x, int) else (9, 0)
            for p in range(1 << d):
                c = tg(4, l, 0, j << d | p)
                for b in range(1, nc):
                    x = tg(4, l, b, j << d | p)
                    link(c, x, 0)
                    c = x
                for k, h in enumerate(range(d - 3, -2, -3)):
                    e = p >> max(h, 0) & 7
                    for b, a, s in (
                        ((2 * k, p & 1, p >> 1 & 1),)
                        if h < 0
                        else (
                            (2 * k, p % (1 << h) | (5 if e % 4 == 3 else e // 4) << h, e // 4 if e % 4 == 3 else e % 4),
                            (2 * k + 1, p % (1 << h), 2 if e % 4 == 3 else e // 4),
                        )
                    ):
                        assert a < 1 << d
                        x = tg(5, l, b, j << d | a)
                        link(c, x, s)
                        c = x
                link(c, ('root', l), 2 * j + (p & 1) if d % 3 else j)
        tot += t * len(par)
        assert t << d < 1 << 23
    print(nm, 'tags', tot, 'violations', bad)
# leaves: byte offset of each root in the steps before the seeds
R = {
    n: {i: divmod(8 * (nq + ck) + 32 * i, 128) for i in range(2 * t)}
    for n, nq, ck, t in (('V', 8, 172, 26), ('S', 4, 160, 27))
}
print(
    'roots V',
    R['V'][0],
    R['V'][51],
    'S',
    R['S'][0],
    R['S'][53],
    'same root in the same step:',
    [i for i in R['V'] if R['V'][i][0] == R['S'][i][0]],
)
