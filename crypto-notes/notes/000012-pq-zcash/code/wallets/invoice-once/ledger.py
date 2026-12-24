# The ledger with claims and refunds: ideal hash, signatures and proofs, one group per transaction.
# Every rule has a name, and Rules(off=...) removes the named ones (a mutant).
from collections import namedtuple as T

_ids = {}


def H(*t):
    return _ids.setdefault(t, len(_ids) + 1)  # injective and never 0


class Refuse(Exception):
    pass


Win = T('Win', 'h0 h1 m')
# kind: spend, claim, refund
In = T('In', 'kind ak nk v psi pos ht th rcm a j win z r lend', defaults=[0] * 8)
Lend = T('Lend', 'j s psi win v pos rho cite')  # wires of a refund's lending slot
Cite = T('Cite', 'z psi pos ht')
Out = T('Out', 'k s v th', defaults=[0])
Fee = T('Fee', 'k w cap')
Ver = T('Ver', 'ins outs avk betas tau g vb tid memo exp note fee ell', defaults=[0, 0, (), 0, None, 0, 0])
State = T('State', 'h leaves F tids pool', defaults=[0, (), frozenset(), frozenset(), 0])

ak_of = lambda avk, beta: H('ak', avk, beta)
pk_of = lambda ak, nk: H('pk', ak, H('nk', nk))
own = lambda rcm, pk: H('own', rcm, pk)
kt = lambda j, win, z: H('kt', j, win, z)
cm_of = lambda k, psi, v: H('cm', k, psi, v)
good = lambda win, ht: win.h0 <= ht <= win.h1


class Rules:
    def __init__(R, off=(), E=2):
        R.off, R.E = frozenset(off), E

    def need(R, name, ok):
        if not ok and name not in R.off:
            raise Refuse(name)

    def u(R, name, x):
        return 0 if name in R.off else x

    def ep(R, ell):
        return max(ell - 1, 0) // R.E

    def k(R, i):
        return own(i.rcm, pk_of(i.ak, i.nk)) if i.kind == 'spend' else kt(i.j, i.win, i.z)

    def cm(R, i):
        return cm_of(R.k(i), i.psi, i.v)

    def mk(R, i):
        if i.kind == 'spend':
            return H('mk', i.nk, i.ak, i.rcm, i.psi)
        if i.kind == 'refund':
            return H('md', i.nk, i.ak, i.r, R.u('B4 psi', i.psi))
        return H(
            'mc',
            i.nk,
            R.u('C4 a', i.a),
            R.u('C4 j', i.j),
            R.u('C4 v', i.v),
            R.u('C4 win', i.win),
            i.psi if 'C4 no psi' in R.off else 0,
        )

    def start(R, i):
        return (i.win.h0 if i.kind == 'claim' and 'C8 from h0' not in R.off else i.ht) // R.E

    def alpha(R, kind, th, cm):
        return H('alpha', kind if kind == 'out' else R.u('S1', kind), th, cm)

    def rho(R, Y):
        if Y.g is None:
            return H('rho', 'tid', Y.tau, Y.tid)
        i = Y.ins[Y.g]
        return H('rho', R.u('S3', i.kind), Y.tau, R.cm(i))

    def made(R, Y):
        "the notes (k, psi, v) that Y makes, the fee change last"
        rho = R.rho(Y)
        ns = [(o.k, H('pad', rho, o.s), o.v) for o in Y.outs]
        return ns + ([(Y.note.k, R.cell(Y), Y.note.w - Y.fee)] if Y.note else [])

    def cell(R, Y):
        rho = R.rho(Y)
        al = [R.alpha(i.kind, i.th, R.cm(i)) for i in Y.ins]
        al += [R.alpha('out', o.th, cm_of(o.k, H('pad', rho, o.s), o.v)) for o in Y.outs]
        return H('cell', Y.avk, tuple(i.ak for i in Y.ins), tuple(al), rho, Y.note)

    def tx(R, Y):
        return H('tx', R.cell(Y), Y.vb, Y.tid, Y.memo, Y.exp)

    def check_input(R, S, Y, i, e):
        leaf = lambda cm, pos, ht: 0 <= pos < len(S.leaves) and S.leaves[pos] == (cm, ht) and ht < Y.ell
        name = {'spend': 'V', 'claim': 'C', 'refund': 'B'}[i.kind]
        R.need({'V': 'V7', 'C': 'C5 path', 'B': 'B5 path'}[name], leaf(R.cm(i), i.pos, i.ht))
        if name == 'C':
            R.need('C1-3 owner', i.j == H('j', i.a, pk_of(i.ak, i.nk)))
            R.need('C7 good', good(i.win, i.ht))
            R.need('S7 claim', i.win.m or i.z == i.psi)
        if name == 'B':
            L = i.lend
            R.need('S6 s', L.s == H('ref', i.r, pk_of(i.ak, i.nk)))
            R.need('B2 pad', L.psi == H('pad', L.rho, L.s))
            for f in ('psi', 'j', 'win', 'v', 'pos'):
                R.need('S6 ' + f, getattr(L, f) == getattr(i, f))
            R.need('S7 refund', i.win.m or i.z == i.psi)
            R.need('B6 cite', L.cite or not good(i.win, i.ht))
            if L.cite:
                c = L.cite
                R.need('B8 path', leaf(cm_of(kt(L.j, L.win, c.z), c.psi, L.v), c.pos, c.ht))
                R.need('B9 below', c.pos <= L.pos)
                R.need('B9 strict', c.pos != L.pos)
                R.need('B10 h0', c.ht >= L.win.h0)
                R.need('S7 cite', L.win.m or c.z == c.psi)
        mk = R.mk(i)
        R.need(
            {'V': 'V8', 'C': 'C8', 'B': 'B11'}[name], all((f, H('nf', mk, f)) not in S.F for f in range(R.start(i), e))
        )
        return H('nf', mk, e), H('nf', mk, e + 1)

    def apply(R, S, Y, sigs):
        "the state after version Y in the open block; sigs holds the signed (account or coin, tx)"
        e, y, tx = R.ep(Y.ell), S.h // R.E, R.tx(Y)
        R.need('N2', Y.ell <= S.h and e >= y - 1)
        R.need('N7', not Y.exp or S.h <= Y.exp)
        R.need('ground', Y.g is not None or Y.tid)
        R.need('N6', not Y.tid or (Y.tid not in S.tids and (Y.tid, tx) in sigs and Y.tid[1] >= -Y.vb))
        R.need('N6', Y.tid or Y.vb >= 0)
        R.need(
            'S',
            (Y.avk, tx) in sigs
            and all(i.ak == ak_of(Y.avk, b) for i, b in zip(Y.ins, Y.betas))
            and len(Y.betas) == len(Y.ins),
        )
        R.need('S6 slot', sum(i.kind == 'refund' for i in Y.ins) <= len(Y.outs))
        w = Y.note.w if Y.note else 0
        R.need('balance', sum(i.v for i in Y.ins) - sum(o.v for o in Y.outs) - w == Y.vb)
        R.need('fee', 0 <= Y.fee <= (Y.note.cap if Y.note else 0) <= w and all(o.v >= 0 for o in Y.outs))
        made = R.made(Y)
        pairs = [R.check_input(S, Y, i, e) for i in Y.ins]
        pairs += [(cm_of(*n), n[1]) for n in made[: len(Y.outs)]]
        words = [x for p in pairs for x in p]
        R.need('N3', len(set(words)) == len(words))
        R.need('N4', all((e, p[0]) not in S.F and (e + 1, p[1]) not in S.F for p in pairs))
        return State(
            S.h,
            S.leaves + tuple((cm_of(*n), S.h) for n in made),
            S.F | {(y, p[y - e]) for p in pairs},
            S.tids | {Y.tid},
            S.pool - Y.vb - Y.fee,
        )
