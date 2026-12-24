# Keys, memos, the device, the reader and the chain with forks, on top of ledger.py. Masks and the KEM are ideal.
from ledger import *

FIN, DEP, LIFE, CAP = 4, 1, 5, 2  # final depth, depth of an anchor, life of an approval, fee cap
Idx = T('Idx', 'inner bit x')
Addr = T('Addr', 'idx pk tag ek')
Id = T('Id', 'h0 h1 m n tag')
Req = T('Req', 'addr v text id')
Entry = T('Entry', 'w0 wid wmu wpk whr box ct')
# kind: plain, req, change; the last four are a host's claims
Line = T('Line', 'kind addr v text x hide r pk0 z', defaults=[0] * 8)
mask = lambda key, m: (key, m)
unmask = lambda key, c: c[1] if c[0] == key else None
hr_of = lambda ad: H('hr', ad.ek, ad.pk, ad.tag)
fp_of = lambda idx, pk, hr: H('fp', idx, pk, hr)
win_of = lambda i: Win(i.h0, i.h1, i.m)
a_of = lambda i, idx, pk, hr, v, text: H('a', i, fp_of(idx, pk, hr), v, text, hr)
fq_of = lambda Q: H('fq', a_of(Q.id, Q.addr.idx, Q.addr.pk, hr_of(Q.addr), Q.v, Q.text))
req_line = lambda Q: Line('req', Q.addr, Q.v, Q.text, Q.id)


class Acct:
    def __init__(A, name, single=True):
        A.name, A.single, A.avk = name, single, H('avk', name)
        A.ik, A.ovk, A.chg = (H(k, name) for k in ('ik', 'ovk', 'chg'))
        A.ek = H('ek', A.ik)

    def keys(A, idx):
        b = H('beta', A.name, idx)
        return b, ak_of(A.avk, b), H('nkey', A.name, idx)

    def pk(A, idx):
        return pk_of(*A.keys(idx)[1:])

    def addr(A, idx):
        return Addr(idx, A.pk(idx), H('at', A.ik, idx, A.pk(idx)), A.ek)

    def request(A, h0, h1, m, n, v, text):
        ad = A.addr(Idx(0, 1, H('ri', A.ik, h0, h1, m, n, v, text)))
        return Req(
            ad, v, text, Id(h0, h1, m, n, H('tag', A.ik, fp_of(ad.idx, ad.pk, hr_of(ad)), h0, h1, m, n, v, text))
        )

    def refund(A, rho, place, j, win, v):
        r = H('r', A.chg, rho, place, j, win, v)
        return r, Idx(1, 0, r)


def output(A, l, rho, place, s):
    "the output that line l makes, and a function from the descriptor to its memo entry"
    if l.kind == 'change':
        return Out(own(H('rcm', H('ret', A.chg, l.x, l.v), H('pad', rho, s)), A.pk(l.x)), s, l.v), None
    ad, hr = l.addr, hr_of(l.addr)
    fp = fp_of(ad.idx, ad.pk, hr)
    if l.kind == 'plain':
        psi = H('pad', rho, s)
        k = own(H('rcm', H('seed', l.x, fp, l.v, l.text, hr), psi), ad.pk)
        ct = (ad.ek, H('coin', A.ovk, fp, cm_of(k, psi, l.v), place))
        mu = H('mu', ct)
        key = l.x
    else:
        a = a_of(l.x, ad.idx, ad.pk, hr, l.v, l.text)
        j, win = H('j', a, ad.pk), win_of(l.x)
        r, i0 = A.refund(rho, place, j, win, l.v)
        s = H('ref', l.r or r, l.pk0 or A.pk(i0))
        psi = H('pad', rho, s)
        ct = (ad.ek, H('coin', A.ovk, fp, a, psi, place))
        mu = H('mu', ct)
        xi = H('x', mu, psi)
        k = kt(j, win, l.z or (H('z', xi) if win.m else psi))
        key = xi if win.m else H('y', l.x, ad.pk)
    cm = cm_of(k, psi, l.v)
    return Out(k, s, l.v), lambda cell: Entry(
        mask(H(0, mu), (ad.idx, place)),
        mask(H(1, mu, cm), l.x),
        mask(H(2, A.ovk, ct, cell), mu),
        mask(H(3, mu, cm), ad.pk),
        mask(H(4, A.ovk, ct, cm), hr),
        mask(H(5, key, ct), (l.v, l.text)),
        ct,
    )


def build(R, A, ins, lines, h, z, coin=0, cap=CAP, avk=None):
    "an honest plan: ins are (input, beta), and the change comes last; returns the version and all its lines"
    rest = sum(i.v for i, _ in ins) + (coin[1] if coin else 0) - sum(l.v for l in lines) - cap
    if rest < 0:
        raise Refuse('funds')
    lines = [*lines, Line('change', v=rest, x=Idx(1, 0, H('ci', z)))]
    Y = Ver(
        tuple(i for i, _ in ins),
        (),
        avk or A.avk,
        tuple(b for _, b in ins),
        H('tau', z),
        None if coin else 0,
        -coin[1] if coin else 0,
        coin,
        exp=h + LIFE,
    )
    rho = R.rho(Y)
    made = [output(A, l, rho, p, H('s', z, p)) for p, l in enumerate(lines)]
    Y = Y._replace(outs=tuple(o for o, _ in made), note=Fee(own(H('frcm', A.chg, rho), A.pk(lines[-1].x)), cap, cap))
    return seal(R, A, Y, [e for _, e in made if e], rho, lines[-1]), lines


def seal(R, A, Y, entries, rho, c):
    cell = R.cell(Y)
    return Y._replace(memo=(mask(H(6, A.chg, cell), (rho, Y.note.w, c.x, c.v)), *(e(cell) for e in entries)))


def device(R, A, Y, lines):
    "the checks of the paying device for enrolled account A; returns what it shows"
    R.need('base', Y.memo and len(lines) == len(Y.outs) and (Y.avk == A.avk or not Y.ins))
    cell, rho = R.cell(Y), R.rho(Y)
    rec = unmask(H(6, A.chg, cell), Y.memo[0])
    R.need('base', rec)
    kept = not Y.tid or (A.single and Y.tid[0] == A.name)
    shown = []
    R.need('D5 fee', Y.note.k == own(H('frcm', A.chg, rec[0]), A.pk(rec[2])) and Y.note.w == rec[1])
    for p, (l, o) in enumerate(zip(lines, Y.outs)):
        l = l._replace(r=l.r * ('D3 r' in R.off), pk0=l.pk0 * ('D3 key' in R.off), z=l.z * ('D10' in R.off))
        o2, e = output(A, l, rho, p, o.s)
        R.need('base', o.v == l.v)
        if l.kind == 'change':
            R.need('D6', o == o2 and (l.x, l.v) == rec[2:])
            continue
        R.need('D2 class' if l.kind == 'req' else 'base', o == o2)
        R.need('D2 bit', not l.addr.idx.inner and l.addr.idx.bit == (l.kind == 'req'))
        e = e(cell)
        f = [x for x in Y.memo[1:] if x.ct == e.ct]
        R.need('base', f)
        f = f[0]
        R.need('base', f.w0 == e.w0 and (l.kind == 'req' or f == e))
        R.need(
            'D4 payee', f.ct[0] == l.addr.ek and Y.memo.count(f) == 1 and (f.wid, f.wpk, f.box) == (e.wid, e.wpk, e.box)
        )
        R.need('D4 payer', (f.wmu, f.whr) == (e.wmu, e.whr))
        if l.kind == 'req':
            R.need('D5 rho', rec[0] == rho)
            R.need('D8', kept)
            R.need('D1', not l.hide)
            if not l.hide:
                shown.append(('req', fq_of(Req(l.addr, l.v, l.text, l.x)), l.v))
        else:
            shown.append(('plain', fp_of(l.addr.idx, l.addr.pk, hr_of(l.addr)), l.v))
    return shown


class Chain:
    def __init__(C, R, genesis):
        C.R, C.sigs, C.open = R, set(), {}
        S = State(1, tuple((R.cm(i), 0) for _, i, _ in genesis), pool=sum(i.v for _, i, _ in genesis))
        C.genesis, C.blocks = genesis, [(S, [])]  # the state after each block, and its versions

    S = property(lambda C: C.blocks[-1][0])
    h = property(lambda C: len(C.blocks))

    def mined(C):
        return [(h, Y) for h, (_, Ys) in enumerate(C.blocks) for Y in Ys]

    def prove(C, Y, S, fee=0):
        "Y at the newest anchor, by a prover who knows every opening"
        R, at = C.R, {cm: (p, ht) for p, (cm, ht) in reversed(list(enumerate(S.leaves)))}
        ins = []
        for i in Y.ins:
            pos, ht = at.get(R.cm(i), (-1, 0))
            i = i._replace(pos=pos, ht=ht)
            if i.kind == 'refund':
                low = [
                    Cite(z, psi, *at[cm])
                    for cm, (c, z, psi) in C.open.items()
                    if c == (i.j, i.win, i.v)
                    and cm in at
                    and at[cm][0] < pos
                    and good(i.win, at[cm][1])
                    and (i.win.m or z == psi)
                ]
                i = i._replace(lend=i.lend._replace(pos=pos, cite=low[0] if low else None))
            ins.append(i)
        return Y._replace(ins=tuple(ins), ell=S.h, fee=fee)

    def mine(C, Ys):
        S, ok = C.S, []
        for Y in Ys:
            try:
                S = C.R.apply(S, Y, C.sigs)
                ok.append(Y)
            except Refuse:
                pass
        C.blocks.append((S._replace(h=S.h + 1), ok))

    def fork(C, d):
        del C.blocks[max(1, C.h - d) :]


# an input that a wallet counts, its date, and whether to sweep it first
Have = T('Have', 'acct i beta date sweep')


def read(R, C, accts, hints=(), since=0):
    "scan whole blocks, with memos from height since; returns inputs held, rows that say paid, credited (id, text, v), and openings of class leaves"
    tip, off, have, mine, got, opens, shown, pos = C.h, R.off, [], [], [], [], [], len(C.genesis)
    public = []
    for h, Y in C.mined():
        shown += [(h, H('nf', R.mk(i), R.ep(Y.ell)), R.ep(Y.ell)) for i in Y.ins]
    spent = lambda i, lo=0: any(h >= lo and w == H('nf', R.mk(i), e) for h, w, e in shown)

    def plain(A, idx, rcm, psi, v, cm, p, h):
        b, ak, nk = A.keys(idx)
        i = In('spend', ak, nk, v, psi, p, h, rcm=rcm)
        if R.cm(i) == cm and v:
            have.append(Have(A, i, b, h, False))

    have += [Have(A, i, b, 0, False) for A, i, b in C.genesis if A in accts]
    for h, Y in C.mined():
        made, cell = [(cm_of(*n), n[1]) for n in R.made(Y)], R.cell(Y)
        public += [(cm, psi, pos + p, h) for p, (cm, psi) in enumerate(made)]
        for A in accts * (h >= since):
            # stands for the test of own streams
            spends = any(i.ak == ak_of(A.avk, b) for i, b in zip(Y.ins, Y.betas))
            rec = unmask(H(6, A.chg, cell), Y.memo[0]) if Y.memo and (spends or 'R1 record' not in off) else None
            if rec:
                rho, w, idx, v = rec
                plain(A, idx, H('frcm', A.chg, rho), cell, w - Y.fee, made[-1][0], pos + len(made) - 1, h)
                for p, (cm, psi) in enumerate(made[:-1]):
                    plain(A, idx, H('rcm', H('ret', A.chg, idx, v), psi), psi, v, cm, pos + p, h)
            for e in Y.memo[1:]:
                for payer, mu in (
                    (0, e.ct[0] == A.ek and H('mu', e.ct)),
                    (1, rec and unmask(H(2, A.ovk, e.ct, cell), e.wmu)),
                ):
                    w0 = mu and unmask(H(0, mu), e.w0)
                    if not w0 or not 0 <= w0[1] < len(made) - 1:
                        continue
                    (idx, p), (cm, psi) = w0, made[w0[1]]
                    x, pk = unmask(H(1, mu, cm), e.wid), unmask(H(3, mu, cm), e.wpk)
                    hr = unmask(H(4, A.ovk, e.ct, cm), e.whr) if payer else hr_of(A.addr(idx))
                    if None in (x, pk, hr) or (not payer and pk != A.pk(idx)):
                        continue
                    if not isinstance(x, Id):
                        box = unmask(H(5, x, e.ct), e.box)
                        if box and not payer and not idx.bit:
                            plain(
                                A,
                                idx,
                                H('rcm', H('seed', x, fp_of(idx, pk, hr), *box, hr), psi),
                                psi,
                                box[0],
                                cm,
                                pos + p,
                                h,
                            )
                        continue
                    xi = H('x', mu, psi)
                    for m in ((0, 1) if 'P3 mode' in off and not payer else (x.m,)):
                        box = unmask(H(5, xi if m else H('y', x, pk), e.ct), e.box)
                        if not box:
                            continue
                        a = a_of(x, idx, pk, hr, *box)
                        j, win, v = H('j', a, pk), win_of(x), box[0]
                        z = H('z', xi) if m else psi
                        if cm != cm_of(kt(j, win, z), psi, v) and (payer or 'P3 cm' not in off):
                            continue
                        leaf = dict(v=v, psi=psi, pos=pos + p, ht=h, j=j, win=win, z=z)
                        opens.append((A, payer, (j, win, v), Cite(z, psi, pos + p, h)))
                        if payer:
                            r, i0 = A.refund(rec[0], p, j, win, v)
                            b, ak, nk = A.keys(i0)
                            s = H('ref', r, A.pk(i0))
                            if psi == H('pad', rec[0], s) or 'R1 own' in off:
                                mine.append(
                                    (
                                        A,
                                        In(
                                            'refund',
                                            ak,
                                            nk,
                                            r=r,
                                            lend=Lend(j, s, psi, win, v, pos + p, rec[0], None),
                                            **leaf,
                                        ),
                                        b,
                                        spends or (Y.tid and Y.tid[0] == A.name),
                                        x,
                                    )
                                )
                        elif (
                            A.request(*x[:4], *box).id == x
                            and A.request(*x[:4], *box).addr.idx == idx
                            or 'P4 tag' in off
                        ):
                            b, ak, nk = A.keys(idx)
                            got.append((A, In('claim', ak, nk, a=a, **leaf), b, x, box[1]))
        pos += len(made)
    final = lambda h, rule: h + FIN < tip or rule in off
    lag = 0 if 'H5 usable' in off else FIN - DEP
    credit, rows, seen = [], set(), set()
    for A, i, b, x, text in got:
        if (
            (good(i.win, i.ht) or 'P5 good' in off)
            and final(i.ht, 'P5 final')
            and ((x, text, i.v) not in credit or 'P5 once' in off)
        ):
            credit.append((x, text, i.v))
        if not good(i.win, i.ht) or ((i.j, i.win, i.v) in seen and not off & {'P4 once', 'H4'}):
            continue
        seen.add((i.j, i.win, i.v))
        if not spent(i, i.ht if 'P4 h0' in off else 0):
            have.append(Have(A, i, b, i.ht + lag, False))
    for A, i, b, approved, x in mine:
        c, g = (i.j, i.win, i.v), good(i.win, i.ht)
        if (g or 'R4 good' in off) and final(i.ht, 'R4 final') and (approved or 'R4 own' in off):
            rows.add(x)
        low = [(B, t) for B, payer, d, t in opens if payer and d == c and (B is A or 'R2 pool' not in off)]
        low += [
            (None, t._replace(pos=p, ht=h))
            for d, t in hints
            for cm, psi, p, h in public
            if d == c and cm == cm_of(kt(i.j, i.win, t.z), t.psi, i.v)
        ]
        if not i.win.m and 'R2 scan' not in off:
            low += [
                (None, Cite(psi, psi, p, h)) for cm, psi, p, h in public if cm == cm_of(kt(i.j, i.win, psi), psi, i.v)
            ]
        low = [(B, t) for B, t in low if t.pos < i.pos and good(i.win, t.ht) and (i.win.m or t.z == t.psi)]
        if (low or not g) and (not spent(i) or 'R3 unspent' in off):
            i = i._replace(lend=i.lend._replace(cite=low[0][1] if g else None))
            have.append(Have(A, i, b, i.ht + lag, g and all(B is not A for B, _ in low) and 'H6' not in off))
    have = [x for x in have if x.i.kind != 'spend' or not spent(x.i)]
    return have, rows, credit, opens


def redeem(R, C, have):
    "spend each counted input to its own account in the next block; returns the value, or raises Refuse"
    S = C.S
    for n, x in enumerate(have):
        Y, lines = build(R, x.acct, [(x.i, x.beta)], [], S.h, ('redeem', n), cap=0)
        Y = Y._replace(ell=S.h)
        device(R, x.acct, Y, lines)
        S = R.apply(S, Y, {(Y.avk, R.tx(Y))})
    return sum(x.i.v for x in have)
