# Exhaustive search of a small ledger. Usage: search.py full TXS | mutants TXS
# Alice (two notes) pays Bob's request any number of times; Mallory deposits up to twice and has all viewing keys.
import sys, os, multiprocessing
from ledger import *

LAST, DEPOSITS = 5, 2
KEY = {x: (ak_of(x, 0), ('nk', x)) for x in 'ABM'}
PK = {x: pk_of(*KEY[x]) for x in 'ABM'}
N = T('N', 'k psi v ht who a j win z r rho')  # a note with its true opening; j is None if it is plain


class Alarm(Exception):
    pass


def classes(m):
    w, late = Win(2, 4, m), Win(4, 9, m)
    j = lambda a, x: (a, H('j', a, PK[x]))
    return [
        (*j('a', 'B'), w, 1),
        (*j('a', 'B'), late, 1),
        (*j('a', 'B'), w, 2),
        (*j('a2', 'B'), w, 1),
        (*j('a', 'M'), w, 1),
    ]


cls = lambda n: (n.j, n.win, n.v)
member = lambda n: n.j and (n.win.m or n.z == n.psi)
payee = lambda n: 'B' if n.j == H('j', n.a, PK['B']) else 'M'


def output(rho, who, v, c=None, junk=False):
    if not c:
        return Out(own(rho, PK[who]), 0, v), N(own(rho, PK[who]), H('pad', rho, 0), v, 0, who, 0, None, 0, 0, rho, rho)
    r = H('r', rho, *c[1:]) if who == 'A' else 0
    s = H('ref', r, PK[who])
    psi = H('pad', rho, s)
    z = H('junk') if junk else H('z', who, psi) if c[2].m else psi
    return Out(kt(c[1], c[2], z), s, v), N(kt(c[1], c[2], z), psi, v, 0, who, c[0], c[1], c[2], z, r, rho)


def inputs(S, notes, who):
    "every witness for an input under who's keys, true or not"
    ak, nk = KEY[who]
    for p, n in enumerate(notes):
        if not n.j:
            if n.who == who == 'A':
                yield In('spend', ak, nk, n.v, n.psi, p, n.ht, rcm=n.r)
            continue
        for pos, ht in ((p, n.ht), (p, 0), (p, n.win.h0)):  # the true place, or a false height
            base = dict(ak=ak, nk=nk, v=n.v, psi=n.psi, pos=pos, ht=ht, j=n.j, win=n.win, z=n.z)
            if who != 'A':
                yield In('claim', a=n.a, **base)
            if who == 'B':
                continue
            mine = H('ref', 0, PK[who])
            for r, s, rho, psi in {
                (n.r, H('ref', n.r, PK[n.who]), n.rho, n.psi),
                (0, mine, n.rho, n.psi),
                (0, mine, 0, H('pad', 0, mine)),
            }:
                yield In('refund', r=r, lend=Lend(n.j, s, psi, n.win, n.v, pos, rho, None), **base)
                if ht != n.ht:
                    continue
                yield In('refund', r=r, lend=Lend(n.j, s, psi, n.win, n.v, pos, rho, Cite(1, 1, -1, n.win.h0)), **base)
                for q, c in enumerate(notes):
                    for lp in {pos, 99} if c.j else ():
                        yield In(
                            'refund',
                            r=r,
                            lend=Lend(c.j, s, psi, c.win, c.v, lp, rho, Cite(c.z, c.psi, q, c.ht)),
                            **base,
                        )


def moves(R, W, C):
    S, notes, used, deps = W

    def step(Y, n, i=None):
        tx = R.tx(Y)
        S2 = R.apply(S, Y, {(Y.avk, tx), (Y.tid, tx)})
        return S2, notes + (n._replace(ht=S.h),), used + ((i, Y.avk),) * bool(i), deps + (not i)

    if deps < DEPOSITS:
        for c in C:
            for junk in (False, True):
                Y = Ver((), (), 'M', (), 0, None, -c[3], (deps, c[3]), ell=S.h)
                o, n = output(R.rho(Y), 'M', c[3], c, junk)
                yield step(Y._replace(outs=(o,)), n)
    ells = {
        max(l for l in range(S.h + 1) if R.ep(l) == e) for e in {R.ep(l) for l in range(S.h + 1)} if e >= S.h // R.E - 1
    }
    for who in 'ABM':
        for i in set(inputs(S, notes, who)):
            if who == 'A' and i.kind == 'refund' and notes[i.pos].who != 'A':
                continue
            for ell in ells:
                Y = Ver((i,), (), who, (0,), 0, 0, ell=ell)
                try:
                    R.check_input(S, Y, i, R.ep(ell))
                except Refuse:
                    continue
                for c in ([C[0]] * (i.v == 1) + [None] * (i.kind == 'refund') if who == 'A' else [None]):
                    o, n = output(R.rho(Y), who, i.v, c)
                    try:
                        yield step(Y._replace(outs=(o,)), n, i)
                    except Refuse:
                        pass


def monitor(R, W, C, ticked):
    S, notes, used, _ = W

    def once(xs, what):
        if len(set(xs)) < len(xs):
            raise Alarm(what)

    once([n.psi for n in notes], 'nonce made twice')
    once([R.mk(i) for i, _ in used], 'stream spent twice')
    once([(i.kind, i.pos) for i, _ in used], 'leaf opened twice by one kind')
    once([cls(i) for i, _ in used if i.kind == 'claim'], 'class claimed twice')
    for i, who in used:
        if who != (payee(notes[i.pos]) if i.kind == 'claim' else notes[i.pos].who):
            raise Alarm('theft')
    low = {}
    for p, n in enumerate(notes):
        if member(n) and good(n.win, n.ht):
            low.setdefault(cls(n), p)
    gone = {(i.kind, i.pos) for i, _ in used}
    claimed = {cls(i): i.pos for i, _ in used if i.kind == 'claim'}
    rights = sum(
        n.v
        for p, n in enumerate(notes)
        if (not n.j and ('spend', p) not in gone) or (member(n) and low.get(cls(n)) != p and ('refund', p) not in gone)
    )
    if rights + sum(c[2] for c in low if c not in claimed) > S.pool:
        raise Alarm('pool does not cover the rights')
    if any(('refund', p) in gone for p in low.values()):
        raise Alarm('lowest good leaf refunded')
    if not ticked:
        return

    def passes(i, who):
        Y = Ver((i,), (), who, (0,), 'fresh', 0, ell=S.h)
        o, _ = output(R.rho(Y), who, i.v)
        Y = Y._replace(outs=(o,))
        try:
            R.apply(S, Y, {(who, R.tx(Y))})
            return True
        except Refuse:
            return False

    known = [
        p
        for p, n in enumerate(notes)
        if n.j and cls(n) == C[0][1:] and good(n.win, n.ht) and (n.who == 'A' or n.z == n.psi)
    ]
    wire = lambda p, n, who: dict(
        ak=KEY[who][0], nk=KEY[who][1], v=n.v, psi=n.psi, pos=p, ht=n.ht, j=n.j, win=n.win, z=n.z
    )
    for c, p in low.items():
        if (
            c not in claimed
            and payee(notes[p]) == 'B'
            and not passes(In('claim', a=notes[p].a, **wire(p, notes[p], 'B')), 'B')
        ):
            raise Alarm('payee cannot claim')
    for p, n in enumerate(notes):
        if n.j and n.who == 'A' and ('refund', p) not in gone:
            if good(n.win, n.ht) and known[0] == p:
                if not n.win.m and claimed.get(cls(n), p) < p:
                    raise Alarm('open mode: no citation in sight')
                continue
            q = known[0] if good(n.win, n.ht) else None
            cite = q is not None and Cite(notes[q].z, notes[q].psi, q, notes[q].ht)
            L = Lend(n.j, H('ref', n.r, PK['A']), n.psi, n.win, n.v, p, n.rho, cite)
            if not passes(In('refund', r=n.r, lend=L, **wire(p, n, 'A')), 'A'):
                raise Alarm('payer cannot refund')


def search(off, m, txs):
    "depth first over all plays with at most txs transactions in blocks 1 to LAST; returns (states, alarm)"
    R, C = Rules(off), classes(m)
    notes = tuple(output(t, 'A', 1)[1] for t in (1, 2))
    W = (State(1, tuple((cm_of(*n[:3]), 0) for n in notes), pool=2), notes, (), 0)
    seen, todo = set(), [W]
    while todo:
        W = todo.pop()
        S = W[0]
        nxt = [((S._replace(h=S.h + 1), *W[1:]), True)] if S.h <= LAST else []
        if len(W[1]) - 2 < txs and S.h <= LAST:
            nxt += [(X, False) for X in moves(R, W, C)]
        for X, ticked in nxt:
            key = hash((X[0], tuple((i.kind, i.pos, w) for i, w in X[2])))
            if key in seen:
                continue
            seen.add(key)
            try:
                monitor(R, X, C, ticked)
            except Alarm as a:
                return len(seen), str(a)
            todo.append(X)
    return len(seen), None


# fmt: off
RULES = [
    'C1-3 owner', 'C4 a', 'C4 j', 'C4 v', 'C4 win', 'C4 no psi', 'C5 path', 'C7 good', 'C8', 'C8 from h0', 'B2 pad',
    'B4 psi', 'B5 path', 'B6 cite', 'B8 path', 'B9 below', 'B9 strict', 'B10 h0', 'B11', 'S3', 'S6 s', 'S6 psi', 'S6 j',
    'S6 win', 'S6 v', 'S6 pos', 'S7 claim', 'S7 refund', 'S7 cite', 'C4 a+C4 j',
]
# fmt: on


def mutant(job):
    name, txs = job
    for t in range(1, txs + 1):
        for m in (0, 1):
            alarm = search(name.split('+'), m, t)[1]
            if alarm:
                return f'{name:12} {alarm} ({t} transactions, {["open", "sealed"][m]})'
    return f'{name:12} -'


if __name__ == '__main__':
    txs = int(sys.argv[2])
    with multiprocessing.Pool(int(os.environ.get('JOBS', 4))) as P:
        if sys.argv[1] == 'full':
            for m, r in enumerate(P.starmap(search, [((), m, txs) for m in (0, 1)])):
                print(['open', 'sealed'][m], 'mode,', txs, 'transactions:', r[0], 'states, alarm:', r[1])
        else:
            for line in P.imap(mutant, [(n, txs) for n in RULES]):
                print(line, flush=True)
