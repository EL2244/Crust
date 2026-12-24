# Plays aimed at rules that the searches leave standing, with all rules on and then with the named ones off.
import search, hostile
from wallet import *


def longer(off):
    "the exhaustive search on one class, with a sixth block"
    search.LAST, one = 6, search.classes
    search.classes = lambda m: one(m)[:1]
    try:
        return next(filter(None, (search.search(off, m, 4)[1] for m in (0, 1))), None)
    finally:
        search.classes = one


def swapped(off):
    "a payment spends a refund as soon as it is usable; a fork above the final depth swaps the two tries"
    for m in (0, 1):
        R, A, B = Rules(off, E=4), Acct('A'), Acct('B')
        C = Chain(R, [(A, i._replace(pos=p), b) for p, (A, i, b) in enumerate(hostile.fund(A, 2, 20))])

        def send(ins, line):
            Y, lines = build(R, A, ins, [line], C.h, (C.h, *ins))
            device(R, A, Y, lines)
            C.sigs.add((A.avk, R.tx(Y)))
            return Y

        def mine(*Ys):
            C.mine([C.prove(Y, C.S) for Y in Ys])
            C.open = {C.S.leaves[t.pos][0]: (c, t.z, t.psi) for _, _, c, t in read(R, C, [A])[3]}
            return len(C.blocks[-1][1])

        tries = [send([g[1:]], req_line(B.request(1, 99, m, 1, 10, 'order'))) for g in C.genesis]
        mine(*tries)
        while not (x := [x for x in read(R, C, [A])[0] if x.i.kind == 'refund' and x.date < C.h - DEP]):
            mine()
        Y = send([(x[0].i, x[0].beta)], Line('plain', B.addr(Idx(0, 0, 0)), 4, '', 1))
        C.fork(FIN)
        mine(*tries[::-1])
        if not mine(Y):
            return 'payment voided by a fork'


def plain_line(off):
    "hostile plays whose only lie is a plain line to the request's address"
    hostile.LIES = ['bit']
    for seed in range(300):
        try:
            hostile.play(off, seed)
        except hostile.Alarm as a:
            return str(a)


for play, names in ((longer, ['B4 psi']), (swapped, ['H5 usable']), (plain_line, ['D2 bit+U2 plain'])):
    for name in names:
        spared = [()] + [(x,) for x in name.split('+') if '+' in name]
        alarm, controls = play(name.split('+')), [play(x) for x in spared]
        print(f'{name:16} {alarm} ({play.__name__})')
        print(f'{"":16} alarms with {spared} off: {controls}', flush=True)
        assert alarm and not any(controls)
