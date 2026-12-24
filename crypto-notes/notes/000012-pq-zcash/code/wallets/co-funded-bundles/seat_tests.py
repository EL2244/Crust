# Honest flows, attacks on our rules with checks on and deleted, linking probes and a random search.
# Usage: python3 seat_tests.py N. README.md names the check that each switch deletes.
from seat_model import *

A, Cr, Dv, A2, Pot = Acct('A'), Acct('C'), Acct('D'), Acct('A2'), Acct('Pot')
Q = Acct('Q', 2)
T = Acct('T', hon=False)
P, X, Y = Acct('P'), Acct('X'), Acct('Y')
Tmp = Acct('tmp', hon=False)
A.kin = [A2]
A2.kin = [A]


def g(o, acts, lo, hi, mk=True, **k):
    return dict(own=o, acts=acts, lo=lo, hi=hi, mk=mk, **k)


def ch(a, v, p=P, **k):
    return out(a, v, -1, ('rec', p.fp(1)), **k)


def act(a, seats, hold, put, com=(), priv=(), cap=0, sec=None):
    return dict(
        acct=a.n,
        seats=seats,
        hold=hold,
        put=put,
        com=sorted((p.fp(1), v, '') for p, v in com),
        priv=sorted((p.fp(1), v, '') for p, v in priv),
        cap=cap,
        sec=sec,
    )


S = []


def sc(n, m=()):
    def d(f):
        S.append((n, m, f))

    return d


pr = lambda a, j, k=None, m=0, **l: (a, m, j, l, k or a.n)


@sc('flow two payers')
def _(o):
    return (
        build(
            o, [g(A, [sp(A, 9), ch(A, 4)], 0, 1), g(Cr, [sp(Cr, 8), out(P, 10), ch(Cr, 2)], 1, 2)], [(1, 1)], (Cr, 1, 1)
        ),
        [pr(A, 0), pr(Cr, 1)],
        dict(A=act(A, 2, False, 5, [(P, 10)]), C=act(Cr, 2, True, 5, [(P, 10)], cap=1)),
    )


@sc('flow three payers, two lines, 2-group guest negative first')
def _(o):
    return (
        build(
            o,
            [
                g(A, [out(X, 3)], 0, 2, False),
                g(A, [sp(A, 9), ch(A, 1)], 0, 2),
                g(Dv, [sp(Dv, 4), ch(Dv, 0)], 2, 3),
                g(Cr, [sp(Cr, 8), out(P, 10), out(Y, 6)], 3, 4),
            ],
            [(3, 1), (3, 2)],
            (Cr, 1, 1),
        ),
        [pr(A, 0), pr(Dv, 2), pr(Cr, 3)],
        {},
    )


@sc('flow sponsor holds, payer idle')
def _(o):
    return (
        build(o, [g(A, [sp(A, 9), out(P, 9), ch(A, 0)], 0, 1), g(Cr, [sp(Cr, 3)], 1, 2)], [], (Cr, 3, 2)),
        [pr(A, 0), pr(Cr, 1)],
        {},
    )


@sc('flow payjoin; own two accounts; quorum guest')
def _(o):
    return (
        build(
            o,
            [
                g(Q, [sp(Q, 9), ch(Q, 4, Cr)], 0, 1),
                g(A2, [sp(A2, 5), ch(A2, 0, Cr)], 1, 2),
                g(Cr, [sp(Cr, 8), out(Cr, 17)], 2, 3),
            ],
            [(2, 1)],
            (Cr, 1, 1),
        ),
        [pr(Q, 0), pr(Q, 0, m=1), pr(A2, 1), pr(Cr, 2)],
        {},
    )


@sc('flow deposit and payout by the holder, wrap mask')
def _(o):
    return (
        build(
            o,
            [g(A, [sp(A, 9), ch(A, 4)], 0, 1), g(Cr, [out(P, 10), ch(Cr, 2)], 1, 2)],
            [(1, 0)],
            (Cr, 1, 1),
            -8,
            (Cr, 11, [(X, 3)]),
            M - 2,
        ),
        [pr(A, 0), pr(Cr, 1, lane=True)],
        {},
    )


@sc('thief before a sponsor takes 990', ['neg', 'aput'])
def _(o):
    return (
        build(o, [g(T, [out(T, 990)], 0, 1), g(Cr, [sp(Cr, 1000), out(P, 9)], 1, 2)], [], (Cr, 1, 1)),
        [pr(Cr, 1)],
        dict(C=act(Cr, 2, True, 0, priv=[(P, 9)], cap=1)),
    )


@sc('thief between two payers of one note', ['neg'])
def _(o):
    return (
        build(
            o,
            [g(A, [sp(A, 10), ch(A, 0)], 0, 1), g(T, [out(T, 10)], 1, 2), g(Cr, [sp(Cr, 11), out(P, 10)], 2, 3)],
            [(2, 1)],
            (Cr, 1, 1),
        ),
        [pr(A, 0), pr(Cr, 2)],
        {},
    )


@sc('two guests, one note, hostile holder', ['sum'])
def _(o):
    return (
        build(
            o,
            [g(A, [sp(A, 10), ch(A, 0)], 0, 1), g(Dv, [sp(Dv, 10), ch(Dv, 0)], 1, 2), g(T, [out(P, 10)], 2, 3)],
            [(2, 0)],
            (T, 10, 10),
        ),
        [pr(A, 0), pr(Dv, 1)],
        {},
    )


@sc('false sums of a foreign group', ['open'])
def _(o):
    b = build(
        o,
        [g(A, [sp(A, 10), ch(A, 0)], 0, 1), g(Dv, [sp(Dv, 10), ch(Dv, 0)], 1, 2), g(T, [out(P, 10), out(T, 10)], 2, 3)],
        [(2, 0)],
        (T, 0, 0),
    )
    s = [x['sig'] for x in b['gs']]
    return b, [(A, 0, 0, {1: dict(sig=s[0])}, 'A'), (Dv, 0, 1, {2: dict(sig=s[0])}, 'D')], {}


@sc('honest range joined to a thief group', ['tile'])
def _(o):
    return (
        build(
            o,
            [
                g(A, [sp(A, 10), ch(A, 0)], 0, 1),
                g(T, [out(T, 10)], 1, 2),
                g(Dv, [sp(Dv, 10), ch(Dv, 0)], 2, 3),
                g(T, [out(P, 10)], 3, 4),
            ],
            [(3, 0)],
            (T, 0, 0),
        ),
        [pr(A, 0, R=[(0, 1), (1, 3), (3, 4)]), pr(Dv, 2, R=[(0, 2), (2, 3), (3, 4)])],
        {},
    )


@sc('one account, two seats, both marked', ['moth'])
def _(o):
    return (
        build(
            o,
            [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(A, [sp(A, 5, 2), ch(A, 0)], 1, 2), g(T, [out(P, 10)], 2, 3)],
            [(2, 0)],
            (T, 0, 0),
        ),
        [pr(A, 0), pr(A, 1)],
        {},
    )


@sc('one account, two seats, unmarked', ['mown'])
def _(o):
    return (
        build(
            o,
            [
                g(A, [sp(A, 5), ch(A, 0)], 0, 1, False),
                g(A, [sp(A, 5, 2), ch(A, 0)], 1, 2, False),
                g(T, [out(P, 10)], 2, 3),
            ],
            [(2, 0)],
            (T, 0, 0),
        ),
        [pr(A, 0), pr(A, 1)],
        {},
    )


@sc('one account, two seats, mark hidden by a false opening of gamma', ['gam'])
def _(o):
    return (
        build(
            o,
            [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(A, [sp(A, 5, 2), ch(A, 0)], 1, 2), g(T, [out(P, 10)], 2, 3)],
            [(2, 0)],
            (T, 0, 0),
        ),
        [(A, 0, 0, {1: dict(z=0)}, 'A'), (A, 0, 1, {0: dict(z=0)}, 'A')],
        {},
    )


@sc('two idle seats pay P twice', ['moth'])
def _(o):
    return (
        build(
            o,
            [
                g(A, [sp(A, 5), out(P, 5), ch(A, 0)], 0, 1),
                g(A, [sp(A, 5, 2), out(P, 5), ch(A, 0)], 1, 2),
                g(T, [], 2, 3),
            ],
            [],
            (T, 0, 0),
        ),
        [pr(A, 0), pr(A, 1)],
        {},
    )


@sc('idle seat and holder, one act', ['moth', 'ahold'])
def _(o):
    return (
        build(o, [g(A, [sp(A, 5), out(P, 5), ch(A, 0)], 0, 1), g(A, [sp(A, 5, 2), out(P, 5)], 1, 2)], [], (A, 0, 0)),
        [pr(A, 0), pr(A, 1)],
        {},
    )


@sc('members see X and Y', ['K', 'one'])
def _(o):
    return (
        build(
            o,
            [g(Q, [sp(Q, 50), ch(Q, 0, X), ch(Q, 0, Y)], 0, 1), g(T, [sp(T, 50), out(X, 50), out(Y, 50)], 1, 2)],
            [(1, 1)],
            (T, 0, 0),
        ),
        [pr(Q, 0, 'm0', 0, K=[(1, 1)]), pr(Q, 0, 'm1', 1, K=[(1, 2)])],
        {},
    )


@sc('target in a guest range, counted twice', ['last'])
def _(o):
    return (
        build(
            o,
            [
                g(A, [sp(A, 10), ch(A, 0)], 0, 1),
                g(T, [sp(T, 0)], 1, 2),
                g(Dv, [sp(Dv, 10), out(P, 10), ch(Dv, 0)], 2, 3),
                g(T, [out(T, 10)], 3, 4),
            ],
            [(2, 1)],
            (T, 0, 0),
        ),
        [pr(A, 0), pr(Dv, 2)],
        {},
    )


@sc('one place listed twice', ['dup'])
def _(o):
    return (
        build(
            o, [g(A, [sp(A, 20), ch(A, 0)], 0, 1), g(T, [out(P, 10), out(T, 10)], 1, 2)], [(1, 0), (1, 0)], (T, 0, 0)
        ),
        [pr(A, 0)],
        {},
    )


@sc('one place listed twice, once counted from the end', ['dup'])
def _(o):
    b = build(
        o, [g(A, [sp(A, 20), ch(A, 0)], 0, 1), g(T, [out(P, 10), out(T, 10)], 1, 2)], [(1, 0), (1, -C)], (T, 0, 0)
    )
    b['memo'].append(ent(b['gs'][1]['acts'][0], (1, -C)))
    return b, [pr(A, 0)], {}


@sc('negative output', ['range'])
def _(o):
    return build(o, [g(T, [out(T, 10), out(T, -10)], 0, 1)], [], (T, 0, 0)), [], {}


@sc('negative transparent output', ['range'])
def _(o):
    return build(o, [g(T, [out(T, 10)], 0, 1)], [], (T, 0, 0), -10, (T, 0, [(T, -10)])), [], {}


@sc('value in an unused slot', ['unused'])
def _(o):
    b = build(o, [g(A, [sp(A, 1000), dict(void(), v=990), out(P, 10)], 0, 1)], [], (A, 0, 0))
    return b, [pr(A, 0)], dict(A=act(A, 1, True, 0, [], [(P, 10)]))


@sc('group count too small', ['count'])
def _(o):
    b = build(o, [g(A, [sp(A, 10), out(P, 10)], 0, 1), g(T, [], 1, 2)], [], (A, 0, 0))
    return dict(b, c=1), [pr(A, 0)], dict(A=act(A, 1, True, 0, [], [(P, 10)]))


@sc('target has no entry', ['entry'])
def _(o):
    return (
        build(o, [g(A, [sp(A, 10), ch(A, 0)], 0, 1), g(T, [out(P, 10, entry=False)], 1, 2)], [(1, 0)], (T, 0, 0)),
        [pr(A, 0)],
        {},
    )


@sc('other rcm strands the gift', ['rcm'])
def _(o):
    return (
        build(o, [g(A, [sp(A, 10), ch(A, 0)], 0, 1), g(T, [out(P, 10, rcm=False)], 1, 2)], [(1, 0)], (T, 0, 0)),
        [pr(A, 0)],
        {},
    )


@sc('guest signs the transparent part', ['lane'])
def _(o):
    return (
        build(
            o, [g(A, [sp(A, 10), ch(A, 0)], 0, 1), g(T, [out(P, 10)], 1, 2)], [(1, 0)], (T, 0, 0), 0, (A, 50, [(T, 50)])
        ),
        [pr(A, 0, lane=True)],
        {},
    )


@sc('guest seat, then deposit under a one-time key', ['tmp', 'moth', 'ahold', 'asec'])
def _(o):
    return (
        build(o, [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(Tmp, [out(P, 10)], 1, 2)], [(1, 0)], (Tmp, 0, 0), -5, (A, 5, [])),
        [pr(A, 0, 'a'), (A, 0, 1, dict(tmp=Tmp, lane=True), 'a')],
        {},
    )


@sc('share 900 for 100', ['aput'])
def _(o):
    return (
        build(o, [g(A, [sp(A, 900), ch(A, 0)], 0, 1), g(T, [sp(T, 100), out(P, 1000)], 1, 2)], [(1, 1)], (T, 0, 0)),
        [pr(A, 0)],
        dict(A=act(A, 2, False, 100, [(P, 1000)])),
    )


@sc('holder expects help, gets none', ['aput'])
def _(o):
    return (
        build(o, [g(T, [sp(T, 5), out(T, 5)], 0, 1), g(Cr, [sp(Cr, 11), out(P, 10)], 1, 2)], [(1, 1)], (Cr, 1, 1)),
        [pr(Cr, 1)],
        dict(C=act(Cr, 2, True, 5, [(P, 10)], cap=1)),
    )


@sc('line to another address or a hot account', ['acom'])
def _(o):
    return (
        build(o, [g(A, [sp(A, 10), ch(A, 0, T)], 0, 1), g(T, [out(T, 10)], 1, 2)], [(1, 0)], (T, 0, 0)),
        [pr(A, 0)],
        dict(A=act(A, 2, False, 10, [(P, 10)])),
    )


@sc('unmeant private payee', ['apriv'])
def _(o):
    return (
        build(o, [g(A, [sp(A, 20), ch(A, 0), out(T, 10)], 0, 1), g(T, [out(P, 10)], 1, 2)], [(1, 0)], (T, 0, 0)),
        [pr(A, 0)],
        dict(A=act(A, 2, False, 10, [(P, 10)])),
    )


@sc('another account pays', ['aacct'])
def _(o):
    return (
        build(o, [g(Pot, [sp(Pot, 10), ch(Pot, 0)], 0, 1), g(T, [out(P, 10)], 1, 2)], [(1, 0)], (T, 0, 0)),
        [pr(Pot, 0, 'A')],
        dict(A=act(A, 2, False, 10, [(P, 10)])),
    )


@sc('cap 900', ['acap'])
def _(o):
    return (
        build(o, [g(T, [], 0, 1), g(Cr, [sp(Cr, 910), out(P, 10)], 1, 2)], [], (Cr, 900, 900)),
        [pr(Cr, 1)],
        dict(C=act(Cr, 2, True, 0, priv=[(P, 10)], cap=1)),
        900,
    )


@sc('payout to a thief', ['asec'])
def _(o):
    return (
        build(o, [g(T, [], 0, 1), g(Cr, [out(P, 10)], 1, 2)], [], (Cr, 0, 0), -10, (Cr, 60, [(T, 50)])),
        [pr(Cr, 1, lane=True)],
        dict(C=act(Cr, 2, True, 0, priv=[(P, 10)], sec=(10, [], 0))),
    )


@sc('solo act on a joint body', ['aseats'])
def _(o):
    return (
        build(o, [g(T, [], 0, 1), g(Cr, [sp(Cr, 11), out(P, 10)], 1, 2)], [], (Cr, 1, 1)),
        [pr(Cr, 1)],
        dict(C=act(Cr, 1, True, 0, priv=[(P, 10)], cap=1)),
    )


@sc('holder on another rule', ['tag', 'neg'])
def _(o):
    return (
        build(
            o,
            [
                g(A, [sp(A, 10), ch(A, 0)], 0, 1),
                g(T, [out(T, 10)], 1, 2),
                g(Cr, [sp(Cr, 10), out(P, 10)], 2, 3, untag=True),
            ],
            [(2, 1)],
            (Cr, 0, 0),
        ),
        [pr(A, 0), pr(Cr, 2, untag=True)],
        {},
    )


@sc('giver has no row after restore', ['name'])
def _(o):
    return (
        build(o, [g(A, [sp(A, 5)], 0, 1), g(Cr, [sp(Cr, 6), out(P, 10)], 1, 2)], [(1, 1)], (Cr, 1, 1)),
        [pr(A, 0), pr(Cr, 1)],
        {},
    )


@sc('two payers, each promised a third')
def _(o):
    return (
        build(o, [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(Cr, [sp(Cr, 6), out(P, 10)], 1, 2)], [(1, 1)], (Cr, 1, 1)),
        [pr(A, 0), pr(Cr, 1)],
        {},
    )


@sc('retry from another account of the seed, same body', ['akin'])
def _(o):
    return (
        build(
            o,
            [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(A2, [sp(A2, 5), ch(A2, 0)], 1, 2), g(T, [out(P, 10)], 2, 3)],
            [(2, 0)],
            (T, 0, 0),
        ),
        [pr(A, 0), pr(A2, 1)],
        dict(A=act(A, 3, False, 5, [(P, 10)]), A2=act(A2, 3, False, 5, [(P, 10)])),
    )


@sc('same, second account holds', ['akin'])
def _(o):
    return (
        build(o, [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(A2, [sp(A2, 5), out(P, 10)], 1, 2)], [(1, 1)], (A2, 0, 0)),
        [pr(A, 0), pr(A2, 1)],
        dict(A=act(A, 2, False, 5, [(P, 10)]), A2=act(A2, 2, True, 5, [(P, 10)])),
    )


@sc('flow own accounts, named')
def _(o):
    return (
        build(o, [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(A2, [sp(A2, 5), out(P, 10)], 1, 2)], [(1, 1)], (A2, 0, 0)),
        [pr(A, 0), pr(A2, 1)],
        dict(A=act(A, 2, False, 5, [(P, 10)]), A2=dict(act(A2, 2, True, 5, [(P, 10)]), kin=['A'])),
    )


@sc('members see {P,X} and {P,Y}', ['K'])
def _(o):
    return (
        build(
            o,
            [g(Q, [sp(Q, 50), ch(Q, 0)], 0, 1), g(T, [sp(T, 50), out(P, 0), out(X, 50), out(Y, 50)], 1, 2)],
            [(1, 1), (1, 2)],
            (T, 0, 0),
        ),
        [pr(Q, 0, 'm0', 0, K=[(1, 1), (1, 2)]), pr(Q, 0, 'm1', 1, K=[(1, 1), (1, 3)])],
        {},
    )


@sc('row planted on an unshown output', ['rrng'])
def _(o):
    return (
        build(
            o,
            [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(T, [sp(T, 10), out(P, 10), out(X, 5, ovk=A)], 1, 2)],
            [(1, 1)],
            (T, 0, 0),
        ),
        [pr(A, 0)],
        {},
    )


@sc('record planted in the holder range', ['rgrp'])
def _(o):
    return (
        build(
            o,
            [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(T, [sp(T, 5), out(P, 10), out(A, 0, -1, (X.fp(1), 0, 0, 2))], 1, 2)],
            [(1, 1)],
            (T, 0, 0),
        ),
        [pr(A, 0)],
        {},
    )


@sc('second own text', ['one'])
def _(o):
    return (
        build(
            o, [g(A, [sp(A, 5), ch(A, 0), ch(A, 0, X)], 0, 1), g(T, [sp(T, 5), out(P, 10)], 1, 2)], [(1, 1)], (T, 0, 0)
        ),
        [pr(A, 0)],
        {},
    )


@sc('signed range is no tile', ['own', 'net'])
def _(o):
    return (
        build(o, [g(T, [], 0, 1), g(T, [out(T, 3)], 1, 3), g(A, [sp(A, 5), out(P, 1)], 1, 3)], [(2, 1)], (A, 1, 1)),
        [pr(A, 2, sign=(2, 3))],
        {},
    )


@sc('same, two signed ranges in one tile', ['own'])
def _(o):
    return (
        build(
            o, [g(T, [], 0, 1), g(A, [sp(A, 5), out(P, 5)], 1, 3), g(A, [sp(A, 5, 2), out(P, 5)], 1, 3)], [], (A, 0, 0)
        ),
        [pr(A, 2, 'x', sign=(2, 3)), pr(A, 2, 'y', sign=(1, 3))],
        {},
    )


@sc('retry on another card, matched by the name of id', ['idn'])
def _(o):
    return (
        build(
            o,
            [
                g(A, [sp(A, 5), ch(A, 0)], 0, 1),
                g(Pot, [sp(Pot, 5), ch(Pot, 0)], 1, 2),
                g(T, [out(P, 10), out(T, 1)], 2, 3),
            ],
            [(2, 0)],
            (T, 0, 0),
            -1,
            (T, 1, []),
        ),
        [pr(A, 0), pr(Pot, 1)],
        dict(Pot=dict(act(Pot, 3, False, 5, [(P, 10)]), held='id', retry=A)),
    )


@sc('flow guest is the payee')
def _(o):
    return (
        build(
            o, [g(A, [sp(A, 2), ch(A, 0, A)], 0, 1), g(Cr, [sp(Cr, 4), out(A, 5, ovk=A)], 1, 2)], [(1, 1)], (Cr, 1, 1)
        ),
        [pr(A, 0), pr(Cr, 1)],
        {},
    )


@sc('record beside an input that readers do not know', ['each'])
def _(o):
    return (
        build(
            o,
            [g(A, [sp(A, 0), ch(A, 0)], 0, 2, False), g(A, [sp(A, 5)], 0, 2), g(T, [sp(T, 5), out(P, 10)], 2, 3)],
            [(2, 1)],
            (T, 0, 0),
        ),
        [pr(A, 0)],
        {},
    )


def run(f, o):
    r = f(o)
    return play(o, *r)


for n, m, f in S:
    print(n, ':', run(f, set()), '|| off', list(m), ':', run(f, set(m)) if m else '')
# The traces above delete these four checks only together with others. Delete each alone, on every scenario.
for m in 'net tag tmp ahold'.split():
    print('alone, off', m, ': losses in', [n for n, _, f in S if run(f, {m}).startswith('LOSS')])
# probes: does a refusal or a repeated word name the account?
for off in (set(), {'mD'}, {'mrest'}):
    old = build(
        off, [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(T, [sp(T, 5), out(P, 10)], 1, 2)], [(1, 1)], (T, 0, 0), mask=7
    )
    res = []
    for w in (A, Cr):
        b = build(off, [old['gs'][0], g(w, [sp(w, 5, 2), out(P, 10)], 1, 2)], [(1, 1)], (w, 0, 0), mask=7)
        r1 = device(off, w, b, 1) is None
        b2 = build(off, [g(w, [sp(w, 5, 3), ch(w, 0)], 0, 1), old['gs'][1]], [(1, 1)], (T, 0, 0), mask=7)
        res.append((r1, b2['gs'][0]['z'] == old['gs'][0]['z']))
    print('probe off', off, 'same account', res[0], 'other', res[1])
old = build(
    set(),
    [g(A, [sp(A, 5), ch(A, 0)], 0, 1), g(T, [], 1, 2), g(T, [sp(T, 5), out(P, 10)], 2, 3)],
    [(2, 1)],
    (T, 0, 0),
    mask=7,
)
print(
    'probe, three seats, last group replayed (no host coin):',
    [
        device(
            set(),
            w,
            build(set(), [old['gs'][0], g(w, [sp(w, 1), ch(w, 1)], 1, 2), old['gs'][2]], [(2, 1)], (T, 0, 0), mask=7),
            1,
        )
        is None
        for w in (A, Cr)
    ],
)


def rnd(off, N):
    random.seed(1)
    n = dict()
    for _ in range(N):
        c = random.randint(2, 4)
        cuts = sorted({0, c} | set(random.sample(range(1, c), random.randint(1, c - 1))))
        gs = []
        for l, h in zip(cuts, cuts[1:]):
            o = random.choice([A, A, Cr, Q, T, T])
            for j in range(l, h):
                ac = [sp(o, random.choice([0, 5, 10]), random.randint(1, 2))] if random.random() < 0.8 else []
                for _ in range(random.randint(0, 2)):
                    ac.append(
                        out(
                            random.choice([P, X] if o.hon else [P, X, T]),
                            random.choice([5, 10]),
                            entry=random.random() < 0.95,
                            rcm=random.random() < 0.95,
                            ovk=None if o.hon else random.choice([None, A, Cr]),
                        )
                    )
                if o.hon:
                    ac.append(
                        ch(o, random.choice([0, 0, 5]), random.choice([P, P, X]))
                        if (ac and ac[0]['k'] == 's') != (random.random() < 0.1)
                        else out(o, random.choice([0, 5]), -1)
                    )
                gl, gh = (l, h) if o.hon or random.random() < 0.8 else (random.randint(0, j), random.randint(j + 1, c))
                gs.append(g(o, ac, gl, gh, j == h - 1 and random.random() < 0.85))
        if random.random() < 0.3:  # twin seats of one account, a hostile tail that fits
            o = random.choice([A, Cr])
            v = random.choice([0, 5])
            pv = random.choice([0, 5])
            mk = random.random() < 0.5
            c = 3
            cuts = [0, 1, 2, 3]
            o2 = random.choice([o, o, Q, Dv])
            gs = [
                g(
                    z,
                    [sp(z, v + pv, j + 1), ch(z, 0)] + ([out(X, pv)] if pv else []),
                    j,
                    j + 1,
                    mk or z is not o or o2 is not o,
                )
                for j, z in enumerate((o, o2))
            ] + [
                g(
                    T,
                    [sp(T, random.choice([0, 5])), out(P, random.choice([5, 10])), out(T, random.choice([0, 5]))],
                    2,
                    3,
                )
            ]
        pl = [
            (j, i)
            for j, x in enumerate(gs)
            for i, y in enumerate(x['acts'])
            if y['k'] == 'o' and y['j'] > 0 and y['a'] is not T and (j >= cuts[-2] or random.random() < 0.2)
        ]
        kk = lambda: [random.choice(pl) for _ in range(random.randint(0, 2))] if pl else []
        t = sum(x['v'] if x['k'] == 's' else -x['v'] for y in gs for x in y['acts'])
        ho = gs[-1]['own']
        part = None
        vb = 0
        if t < 0 or random.random() < 0.2:
            w = random.choice([0, 5])
            vb = t - w
            lo_ = random.choice([ho, ho, A, T])
            vin = max(0, -vb) + random.choice([0, 5])
            part = (lo_, vin, [(X if ho.hon else T, vin + vb)] if vin + vb else [])
        else:
            w = t
        cap = random.choice([0, w])
        b = build(off, gs, kk(), (ho, w, cap), vb, part)
        ps = []
        for l in cuts[:-1]:
            o = gs[l]['own']
            for m in range(o.t if o.hon else 0):
                lie = {}
                if random.random() < 0.3:
                    lie['K'] = kk()
                if random.random() < 0.2:
                    lie[random.randrange(c)] = random.choice([dict(sig=random.choice(gs)['sig']), dict(z=0)])
                if 'tile' in off and random.random() < 0.5:
                    cs = sorted(
                        {0, c, l, gs[l]['hi']}
                        | set(random.sample(range(1, c), random.randint(0, c - 1))) - set(range(l + 1, gs[l]['hi']))
                    )
                    lie['R'] = list(zip(cs, cs[1:]))
                if random.random() < 0.1:
                    u = random.randrange(c)
                    lie['sign'] = (u, random.randint(u + 1, c))
                if part and part[0] is o:
                    lie['lane'] = True
                ps.append((o, m, l, lie, (o.n, m)))
        if not ps:
            continue
        try:
            r = play(off, b, ps, {}, random.choice([0, cap]))
        except (ValueError, StopIteration, IndexError):
            r = 'error'  # counted apart from refusals
        if off == {'none'} and r[0] == 'L':
            print(
                'CASE',
                r,
                [
                    (
                        x['own'].n,
                        x['lo'],
                        x['hi'],
                        x['mk'],
                        [(y['k'], y['a'] and y['a'].n, y['j'], y['v']) for y in x['acts'] if y['a']],
                    )
                    for x in gs
                ],
                b['K'],
                w,
                cap,
                vb,
                part and (part[0].n, part[1], [(p.n, v) for p, v in part[2]]),
                [(p[0].n, p[1], p[2], p[3]) for p in ps],
                flush=True,
            )
        r = r.split()[0]
        n[r] = n.get(r, 0) + 1
    return n


N = int(sys.argv[1])
for m in 'none own net open gam tile K neg sum mown moth last dup entry rcm name each one rrng lane'.split():
    print('random, off', m, rnd({m}, N * (8 if m == 'none' else 1)), flush=True)
