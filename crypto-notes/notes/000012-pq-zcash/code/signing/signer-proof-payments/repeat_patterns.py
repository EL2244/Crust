# Host model on free terms: patterns of equal (fee, object, row) over 2 and 3 released forms, for each kind of account.
# The link cache is keyed by the statement for all kinds. Usage: repeat_patterns.py [MODE ...], MODE = rollback word +
# flags.
# Rollback: ram (cache lives or dies, never goes back), joint (file and cache go back together), free (each alone),
#   image (as ram, or both go back together), boot (cache dies at every boot).
# Flags: A the draw is saved with the last answer; S a drawn side is saved before the proof; U other signing code at a
# boot (and back);
#   P one cache slot, spent on use; Y the dummy always draws; W window between make and fire; X dead host coins for
#   rows;
#   O the last form may be forgotten.
# A line "only ..." names the kinds that show a pattern and one move list that reaches it.
# Kinds: dev one device, linked; wary one device, inlined; hot one key on the host; lTN threshold T over N keys, h marks
# a key on the host;
#   lhh 2 of 2, both keys on the host; avk one approval, early link, drawn row.
import sys, multiprocessing as mp

K = {
    'dev': (1, 1, (), 0),
    'wary': (1, 1, (), 1),
    'hot': (1, 1, (0,), 1),
    'l22': (2, 2, (), 1),
    'l23': (2, 3, (), 1),
    'l22h': (2, 2, (1,), 1),
    'lhh': (2, 2, (0, 1), 1),
    'avk': (1, 1, (), 2),
}


def cn(l):
    m = {}
    return ''.join(str(m.setdefault(x, len(m))) for x in l)


def run(a):
    k, md, NF = a
    t, n, hot, pay = K[k]
    e = ((), None, None)
    dw = pay == 2 or len(hot) >= t
    s0 = (e, (), ((e, ()),), frozenset(), (), 0, 0, 0, 0)
    seen = {s0}
    fr = [(s0, '')]
    P = {}
    while fr and len(seen) < 900000:
        nx = []
        for (f, ca, sn, rp, out, c, g, bo, bh), w in fr:
            sg, sd, la = f
            L = []
            C = dict(ca)

            def go(m, f=f, ca=ca, rp=rp, out=out, c=c, g=g, bo=bo, bh=bh):
                L.append((m, (f, ca, sn if (f, ca) in sn else sn + ((f, ca),), rp, out, c, g, bo, bh)))

            # A: the draw is saved WITH the last answer
            wa = lambda s: ('d', c) if 'A' in md and dw and len(s) + 1 >= t else sd
            if 'S' in md and dw and not sd and (pay == 2 or len(sg) >= t):
                go('S', f=(sg, ('d', c), la), c=c + 1)
            if len(sg) < t:
                for j in range(n):
                    if any(r[0] == j for r in sg):
                        continue
                    if j in hot:
                        go('H', f=(tuple(sorted(sg + ((j, -1),))), wa(sg), la), c=c + 1)
                    elif g < (NF - 1 + t) and (j < 1 or sg or j >= t):
                        go('P%d' % j, f=(tuple(sorted(sg + ((j, g),))), wa(sg), la), c=c + 1, rp=rp | {(j, g)}, g=g + 1)
                for x in rp:
                    if bo and not any(r[0] == x[0] for r in sg):
                        go('T', f=(tuple(sorted(sg + (x,))), wa(sg), la), c=c + 1)
                if pay != 1 and 0 not in C:
                    go('E', ca=((0, c),), c=c + 1)
            elif not ('S' in md and dw and not sd):
                o = tuple(r for r in sg if r[1] >= 0) * (pay < 2)
                row = sd or ('Y' not in md or not pay) and o and (o, bh * pay) or ('d', 0 if 'X' in md else c)
                for fe in (0, 1) if la and la[0] == 0 else (la[0] if la else 0,):
                    b = la[1] if la and la[0] == fe else C.get(fe, c)
                    y = (fe, b, row)
                    z = out + (y,)
                    if len(z) > 1:
                        P.setdefault(' '.join(cn(x) for x in zip(*z)), w + 'F%d' % fe)
                    # made, cached, nothing saved until fire
                    if 'W' in md and fe not in C and not (la and la[0] == fe):
                        go('M%d' % fe, ca=tuple(sorted({**C, fe: b}.items())), c=c + 1)
                    if len(z) < NF:
                        go(
                            'F%d' % fe,
                            f=(sg, row, y),
                            ca=() if 'P' in md else ca if la and la[0] == fe else tuple(sorted({**C, fe: b}.items())),
                            out=z,
                            c=c + 1,
                        )
                if la and 'O' in md:
                    go('O', f=(sg, sd, None if la[0] == 0 else la))
            if bo < len(out):
                for f2, c2 in sn:
                    for c3 in {
                        'r': (ca, ()),
                        'j': (c2,),
                        'f': (ca, (), *[x[1] for x in sn]),
                        'b': ((),),
                        'i': (ca, (), c2),
                    }[md[0]]:
                        go('R', f=f2, ca=c3, bo=len(out))
                        if 'U' in md:
                            go('U', f=f2, ca=c3, bo=len(out), bh=1 - bh)
            for m, s in L:
                if s not in seen:
                    seen.add(s)
                    nx.append((s, w + m))
        fr = nx
    return a, P, len(seen), bool(fr)


M = sys.argv[1:] or 'ramA ramAW ramPA ramAU imagePO imageAW jointW ramWX'.split()
R = mp.Pool().map(run, [(k, m, n) for n in (2, 3) for m in M for k in K], 1)
for n in (2, 3):
    for m in M:
        r = {a[0]: (p, c, x) for a, p, c, x in R if a[1:] == (m, n)}
        U = set().union(*[set(p) for p, _, _ in r.values()])
        print(
            m,
            n,
            'forms:',
            len(U),
            'patterns, states',
            sum(c for _, c, _ in r.values()),
            'cut',
            [k for k in r if r[k][2]],
        )
        for y in sorted(U):
            h = [k for k in r if y in r[k][0]]
            if len(h) < len(r):
                print('   ', y, 'only', *h, r[h[0]][0][y])
