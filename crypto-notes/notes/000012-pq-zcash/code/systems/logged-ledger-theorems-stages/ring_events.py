# Ring ledger on a symbolic hash whose collisions are planted by tag: a test of Lemma S9.5. Every event (Sup, Dbl, Dev,
# Thf) must come with Short (a collision of names, txids or bn outputs), a collision of a witness with the history Z,
# X1, X2 or Fg.
# Lines "less X" count events left unexplained when the calls of class X are not searched. An unexplained event prints
# COUNTER.
# Usage: python3 ring_events.py SEED CHAINS [noplant | noseat]; noplant plants nothing, noseat drops seats, approvals
# and the theft event.
import random, sys, collections as co

R = random
VB, MB, E, G0, LAM, HD, PD, MAT = 32, 1024, 4, 1, 3, 5, 4, 2
TOP = 1 << 60
ct = [0]
MODE = sys.argv[3] if len(sys.argv) > 3 else ''
assert MODE in ('', 'noplant', 'noseat'), MODE


def fr():
    ct[0] += 1
    return ('r', ct[0])


SHORT = ('nm', 'tx', 'bn')
SEAT = ('po', 'pn', 'kd', 'vk', 'pp')


class W:
    def __init__(s):
        s.T = {}
        s.rec = None
        s.tr = None
        s.PL = {}
        s.pl = []
        s.clear = set()
        s.fill = set()
        s.mc = set()
        s.t = 0
        s.lv = {}
        s.first = {}
        s.F = co.defaultdict(set)
        s.pool = 0
        s.ids = set()
        s.rt = {}
        s.nd = {}
        s.Z = {}
        s.forms = []
        s.log = []
        s.tries = {}
        s.mq = co.defaultdict(list)
        s.known = []
        s.dup = 0
        s.file = {}
        s.pos = 0
        s.nc = {}
        s.cc = {}
        s.hid = []
        s.er = co.defaultdict(list)
        s.snap()

    def H(s, tag, inp, lab=None):
        k = (tag, inp)
        if k not in s.T:
            o = [R.randrange(1, TOP), fr(), fr()]
            if lab in s.PL and MODE != 'noplant':
                g = s.PL.pop(lab)
                lv = 2 if tag == 'cm' else 1 if tag in ('nm', 'tx', 'k1') or lab[-1] == 'al' else 3
                if R.random() < 0.04:
                    lv = R.randrange(1, 4)
                o[:lv] = (list(g) + o[len(g) :])[:lv]
                s.pl.append((tag, lab[-1], lv))
            s.T[k] = tuple(o)
        if s.rec is not None:
            s.rec.add(k)
        if s.tr is not None and lab:
            s.tr[lab] = (k, s.T[k])
        return s.T[k]

    def on(s, rec, f, *a):
        o = s.rec
        s.rec = rec
        r = f(*a)
        s.rec = o
        return r

    def nm(s, y, lab=None):
        return s.H('nm', y, lab)[0]

    def op(s, o, L=()):
        l = lambda x: L + (x,) if L else None
        ow = s.H(
            'ow',
            (o['rcm'], s.H('pk', (s.H('ak', (o['bl'], o['kd']), l('ak')), s.H('nk', o['nk'], l('nk'))), l('pk'))),
            l('ow'),
        )
        c = s.H('cm', (ow, o['al'], o['j'], o['v']), l('cm'))[:2]
        k2 = s.H('k2', (o['rcm'], c))[0]
        if L and l('kx') in s.PL:
            s.PL[l('k1')] = (s.PL.pop(l('kx')) ^ k2,)
        return c, s.H('k1', (o['nk'], c), l('k1'))[0] ^ k2, ow

    def y(s, i, f, lab=None):
        if not i['real']:
            return s.H('dm', (i['s'], f), lab)
        c, kx, _ = s.op(i)
        return s.H('nf', (kx, c, f), lab)

    def names(s, o):
        k = tuple(o[x] for x in ('kd', 'bl', 'nk', 'rcm', 'v', 'al', 'j'))
        if s.rec is not None or k not in s.nc:
            s.nc[k] = {s.nm(s.y(o, f)): f for f in range(8)}
            s.cc[k] = s.op(o)[0]
        return s.nc[k]

    def mkfile(s, t, who):  # uw: the upgrade word of a key leaf, 0 for held keys
        ks = [dict(Y=fr(), uw=0 if w == 'h' else fr(), held=w == 'h') for w in who]
        F = dict(t=t, ks=ks, hv=fr())
        F['kd'] = s.fcalls(F)
        return F

    def fcalls(s, F):
        lf = [s.H('kd', (s.H('vk', k['Y']), k['uw'])) for k in F['ks']]
        lf += [s.H('pp', p) for p in range(len(lf), 4)]
        m = [s.H('pn', (1, lf[0], lf[1])), s.H('pn', (1, lf[2], lf[3]))]
        F['lf'], F['m'] = lf, m
        F['rt'] = s.H('pn', (2, m[0], m[1]))
        return s.H('po', (F['rt'], F['hv'], 2 ** F['t'] - 1))

    def tree(s):
        cur = dict(s.lv)
        nd = [cur]
        z = 0
        zs = [0]
        for h in range(1, HD + PD + 1):
            nx = {}
            for i in {i >> 1 for i in cur}:
                nx[i] = s.H('nd', (h, cur.get(2 * i, z), cur.get(2 * i + 1, z)))
            z = s.H('nd', (h, z, z))
            zs.append(z)
            cur = nx
            nd.append(cur)
        return cur.get(0, z), nd, zs

    def snap(s):
        s.rt[s.t], *s.nd[s.t] = s.on(s.clear, s.tree)
        s.Z[s.t] = set(s.lv.values())
        if s.t % E == 0 and s.t:
            s.on(s.clear, s.close, s.t // E - 1)
        s.pos = 0
        for ow, v, al, j in s.mq[s.t]:
            s.app(s.on(s.mc, s.H, 'cm', (ow, al, j, v))[:2], None)

    def close(s, f):
        n = [0] + sorted(s.F[f]) + [TOP]
        c = [(n[i], n[i + 1]) for i in range(len(n) - 1)]
        lf = [s.H('fl', x) for x in c]
        if len(lf) % 2:
            lf.append(s.H('pad', len(lf)))
        s.file[f] = (c, lf, [s.H('fn', (lf[i], lf[i + 1])) for i in range(0, len(lf), 2)])

    def app(s, cm, mk):
        if cm in s.first:
            s.dup = 1
        s.first.setdefault(cm, mk)
        s.lv[(s.t << PD) + s.pos] = (cm, s.t // E)
        s.er[cm].append(s.t // E)
        s.pos += 1

    def tick(s):
        s.t += 1
        s.snap()

    def mint(s, L, plant=None):
        al = s.on(s.clear, s.H, 'bn', ('mint', s.t), ('mint', 'al'))[0]
        for j, (kd, v) in enumerate(L):
            o = dict(real=1, kd=kd, bl=fr(), nk=fr(), rcm=fr(), v=v, al=al, j=j)
            if plant:
                s.PL[('mo', 'cm')] = plant
            ow = s.op(o, ('mo',))[2]
            s.PL = {}
            s.known.append(o)
            s.mq[s.t + MAT].append((ow, v, al, j))
            s.pool += v

    ep = lambda s, l: (max(l - G0, 0) // E, int((l + LAM - 1) // E > max(l - G0, 0) // E))

    def D(s, w, g, id, cs):
        d = s.H('fe', (w['ow'][0] if g == 0 else 0, w['w'], w['cap'], w['lmax'], 0), (g, 'fe0'))
        d = s.H('fe', (d, id, 1), (g, 'fe1'))
        d = s.H('D', (d, cs[0], 1), (g, 'D1'))
        d = s.H('D', (d, cs[1], 2), (g, 'D2'))
        return d, s.H('D', (d, w['kd'], 3), (g, 'D3'))

    def B(s, w, D, n, g, lab, x=''):
        return s.H('B', (w['th' + x], w['sm' + x], w['acc' + x], w['rem' + x], D, n, g), lab)

    def pub(s, f):
        C = -(-f['n'] // 2)
        A = s.H('bn', (tuple(f['a']), C), ('A',))
        al = [s.H('bn', (A, 'g', g), (g, 'al'))[0] for g in range(C)]
        return C, al

    sd = lambda s, f: (
        f['n'],
        f['R'],
        f['vbal'],
        f['id'],
        tuple(f['a']),
        tuple(v for k, v in sorted(f['cm'].items()) if k != (0, 0)),
    )

    def m(s, f):
        return s.H('tx', s.sd(f), ('m',))[0]

    def fills(s, f, al, e, p):
        return s.H('cm', (0, al[-1], 1, 0))[:2], [s.nm(s.H('dm', (0, e + d))) for d in range(p + 1)]

    def rel(s, f, g, al, cm, whole):
        n, l = f['n'], f['l']
        e, p = s.ep(l)
        P, w = f['G'][g]
        C = len(al)
        fee, vb = (f['fee'], f['vbal']) if g == 0 else (0, 0)
        cs = []
        ok = 1
        for j, i in enumerate(w['in']):
            if i['real']:
                c, kx, _ = s.op(dict(i, kd=w['kd']), (g, j))
                cs.append(c)
                i = dict(i, kd=w['kd'])
                ok &= 0 <= i['v'] < VB
                if whole:
                    x = (c, i['b'])
                    pl, sb = i['path']
                    for h in range(1, HD + PD + 1):
                        x = s.H('nd', (h, sb[h - 1], x) if pl >> h - 1 & 1 else (h, x, sb[h - 1]), (g, j, h, 'nd'))
                    ok &= x == s.rt[l]
                else:
                    ok &= (c, i['b']) in s.Z[l]
                for q in range(i['b'], e):
                    nf = s.nm(s.y(i, q))
                    if whole:
                        (lo, hi), sb, ix = i['rd'][q]
                        x = s.H('fl', (lo, hi), (g, j, q, 'fl'))
                        x = s.H('fn', (sb, x) if ix & 1 else (x, sb), (g, j, q, 'fn'))
                        ok &= lo < nf < hi and x == s.file[q][2][ix >> 1]
                    else:
                        ok &= nf not in s.F[q]
            else:
                cs.append(0)
                ok &= i['v'] == 0
            for d in range(p + 1):
                ok &= P['y'][j][d] == s.y(i, e + d)
        v = [w['w'] - fee, w['v1']]
        ok &= 0 <= fee <= w['cap'] <= w['w'] < VB and 0 <= v[1] < VB and l <= w['lmax']
        for j in (0, 1):
            ok &= cm[(g, j)] == s.H('cm', (w['ow'][j], al[g], j, v[j]))[:2]
        ok &= (w['sm'] - w['smp'] - sum(i['v'] for i in w['in']) + v[1] + w['w'] + vb) % MB == 0
        ok &= P['B'] == s.B(w, s.D(w, g, f['id'], cs)[1], n, g, None) and P['Bp'] == s.B(
            w, s.H('D', (w['Ds'], w['kd'], 3)), n, (g - 1) % C, None, 'p'
        )
        if MODE == 'noseat':
            return ok, cs
        t = w['seat']
        ok &= (
            w['kd'] == s.H('po', (t['rt'], t['hv'], t['tm']), (g, 'po'))
            and t['tm'] & 1
            and P['pc'] == (t['k'], t['Y'])
            and not (t['on'] and g >= f['R'])
        )
        a0, r0 = (0, t['tm']) if g == 0 else (w['accp'], w['remp'])
        ok &= g > 0 or w['remp'] == 0
        if t['on']:
            x = s.H('kd', (s.H('vk', t['Y'], (g, 'vk')), t['uw']), (g, 'kd'))
            for h in (1, 2):
                x = s.H(
                    'pn', (h, t['sb'][h - 1], x) if t['ps'] >> h - 1 & 1 else (h, x, t['sb'][h - 1]), (g, 'pn%d' % h)
                )
            ok &= x == t['rt'] and not a0 >> t['ps'] & 1 and w['acc'] == a0 | 1 << t['ps'] and w['rem'] == r0 // 2
        else:
            ok &= (w['acc'], w['rem']) == (a0, r0)
        return ok, cs

    def build(s, pl):
        n, l, gs = pl['n'], pl['l'], pl['gs']
        e, p = s.ep(l)
        C = len(gs)
        f = {k: pl[k] for k in ('n', 'R', 'l', 'fee', 'vbal', 'id')}
        sm = 0
        a = r = 0
        B = []
        cs = []
        D2 = []
        for g, w in enumerate(gs):
            t = w['seat']
            w['ow'] = [s.op(dict(o, al=0, j=0, v=0))[2] if o else 0 for o in w['out']]
            if g == 0:
                a, r = 0, t['tm']
            q = dict(dict(smp=sm, accp=a if g else None, remp=r if g else 0), **w.get('ov', {}))
            w.update(q)
            if g:
                a, r = w['accp'], w['remp']
            if t['on']:
                a |= 1 << t['ps']
                r //= 2
            sm = (w['smp'] + sum(i['v'] for i in w['in']) - w['v1'] - w['w'] - pl['vbal'] * (g == 0)) % MB
            w.update(sm=sm, acc=a, rem=r)
            c = [s.op(dict(i, kd=w['kd']), (g, j))[0] if i['real'] else 0 for j, i in enumerate(w['in'])]
            cs.append(c)
            d2, d = s.D(w, g, pl['id'], c)
            D2.append(d2)
            B.append(s.B(w, d, n, g, (g, 'B')))
        f['a'] = [s.nm(b, (g, 'a')) for g, b in enumerate(B)]
        _, al = s.pub(f)
        f.update(cm={}, nf={}, G=[], notes=[], cs=cs)
        off = n % 2
        if off:
            fc, fn = s.fills(f, al, e, p)
            for k in pl.get('off', ()):
                if k == 'cm':
                    s.PL[(C - 1, 1, 'out')] = fc
                for d in range(p + 1):
                    if k == 'y':
                        s.PL[(C - 1, 1, d, 'y')] = s.H('dm', (0, e + d))
                    if k == 'nm':
                        s.PL[(C - 1, 1, d, 'nm')] = (fn[d],)
        for g, w in enumerate(gs):
            u = gs[g - 1]
            w.update(thp=u['th'], Ds=D2[g - 1])
            if g == 0:
                w['accp'] = u['acc']
            lk = pl.get('link')
            if lk == 'D':
                s.PL[(g, 'Dp')] = s.H('D', (D2[g - 1], u['kd'], 3))
            if lk == 'B':
                s.PL[(g, 'Bp')] = B[g - 1]
            if lk == 'a':
                s.PL[(g, 'ap')] = (f['a'][g - 1],)
            Bp = s.B(w, s.H('D', (w['Ds'], w['kd'], 3), (g, 'Dp')), n, (g - 1) % C, (g, 'Bp'), 'p')
            s.nm(Bp, (g, 'ap'))
            y = [[s.y(dict(i, kd=w['kd']), e + d, (g, j, d, 'y')) for d in range(p + 1)] for j, i in enumerate(w['in'])]
            for j in (0, 1):
                v = w['v1'] if j else w['w'] - pl['fee'] * (g == 0)
                c = s.H('cm', (w['ow'][j], al[g], j, v), (g, j, 'out'))[:2]
                nf = [s.nm(x, (g, j, d, 'nm')) for d, x in enumerate(y[j])]
                if 2 * g + j < n:
                    f['cm'][(g, j)] = c
                    f['nf'][(g, j)] = nf
                    if w['out'][j]:
                        f['notes'].append(dict(w['out'][j], real=1, v=v, al=al[g], j=j))
                i = w['in'][j]
                if i['real']:
                    nd, zs = s.nd[l]
                    pk = [k for k, x in nd[0].items() if x[0] == cs[g][j]]
                    if pk and 'b' not in i:
                        i['b'] = nd[0][pk[0]][1]
                    i.setdefault('b', e)
                    k = pk[0] if pk else R.randrange(1 << HD + PD)
                    i['path'] = (k, [nd[h].get(k >> h ^ 1, zs[h]) for h in range(HD + PD)])
                    if nd[0].get(k) != (cs[g][j], i['b']) and pl.get('tree'):
                        h = R.randrange(1, HD + PD + 1)
                        s.PL[(g, j, h, 'nd')] = nd[h].get(k >> h, zs[h])
                    i['rd'] = {}
                    for q in range(i['b'], e):
                        x = s.nm(s.y(dict(i, kd=w['kd']), q))
                        c_, lf, tp = s.file[q]
                        ix = [z for z, (lo, hi) in enumerate(c_) if lo < x < hi]
                        if ix:
                            i['rd'][q] = (c_[ix[0]], lf[ix[0] ^ 1], ix[0])
                        else:
                            z = R.randrange(len(lf))
                            i['rd'][q] = ((x - 1, x + 1), lf[z ^ 1], z)
                            if pl.get('read'):
                                s.PL.update(
                                    {(g, j, q, 'fl'): lf[z]} if R.random() < 0.5 else {(g, j, q, 'fn'): tp[z >> 1]}
                                )
            f['G'].append((dict(y=y, B=B[g], Bp=Bp, pc=(w['seat']['k'], w['seat']['Y'])), w))
        cm = dict(f['cm'])
        if off:
            cm[(C - 1, 1)] = fc
        for g in range(C):
            s.rel(f, g, al, cm, 1)
        s.m(f)
        s.PL = {}
        return f

    def approve(s, pl, f, F):  # held devices rebuild everything (clear calls), log, give a try
        c = set()
        s.on(c, s.build, pl)
        s.clear |= {
            k
            for k in c
            if k[0] not in ('nd', 'fl', 'fn', 'nf', 'dm', 'k1', 'k2')
            and not (k[0] == 'nm' and k[1] not in [x[0]['B'] for x in f['G']])
        }
        m = s.m(f)
        for g, (P, w) in enumerate(f['G']):
            t = w['seat']
            if t['on'] and F['ks'][t['ps']]['held']:
                s.tries.setdefault((m, g), set()).add(P['pc'])
                s.log.append(dict(Y=t['Y'], m=m, sd=s.sd(f), cs=f['cs'], w=f['G'][0][1]))

    def post(s, f, forge):
        n, l = f['n'], f['l']
        c = set()
        fl = set()
        C, al = s.on(c, s.pub, f)
        e, p = s.ep(l)
        m = s.on(c, s.m, f)
        if (
            not (min(C, 2) <= f['R'] <= C and 0 < f['fee'] < VB and abs(f['vbal']) < VB and l <= s.t < l + LAM)
            or s.pos + n >= 1 << PD
            or (f['vbal'] < 0 and not f['id'])
            or (f['id'] and f['id'] in s.ids)
        ):
            return 0
        cm, nf = dict(f['cm']), dict(f['nf'])
        if n % 2:
            cm[(C - 1, 1)], nf[(C - 1, 1)] = s.on(fl, s.fills, f, al, e, p)
        f.update(wc=[], pc_=[], val=[], fa=0, m_=m, cmx=cm, ci=[])
        for g, (P, w) in enumerate(f['G']):
            if (
                any(s.on(c, s.nm, P['y'][j][d]) != nf[(g, j)][d] for j in (0, 1) for d in range(p + 1))
                or s.on(c, s.nm, P['B']) != f['a'][g]
                or s.on(c, s.nm, P['Bp']) != f['a'][g - 1]
            ):
                return 0
            a, b = set(), set()
            if not s.on(a, s.rel, f, g, al, cm, 1)[0]:
                return 0
            v, cs = s.on(b, s.rel, f, g, al, cm, 0)
            f['wc'].append(a)
            f['pc_'].append(b)
            f['val'].append(v)
            f['ci'].append(cs)
            if g < f['R'] and P['pc'][1] in s.held and P['pc'] not in s.tries.get((m, g), ()):
                if not forge and MODE != 'noseat':
                    return 0
                f['fa'] = 1
        F = {q: set(s.F[q]) for q in (e, e + 1)}
        for k in sorted(f['nf']):
            if any(x in F[e + d] for d, x in enumerate(f['nf'][k])):
                return 0
            F[s.t // E].add(f['nf'][k][s.t // E - e])
        s.F.update(F)
        s.ids.add(f['id'])
        s.pool -= f['vbal'] + f['fee']
        s.clear |= c
        s.fill |= fl
        s.forms.append(f)
        f['al'] = al
        for k in sorted(f['cm']):
            s.app(f['cm'][k], (len(s.forms) - 1, k[0]))
        return 1

    def live(s, o, nm):
        return any(all(not (f >= b and y in s.F[f]) for y, f in nm.items()) for b in s.er.get(s.op(o)[0], ()))

    def events(s):  # (kind, named openings, named file, named form)
        ev = []
        K = []
        seen = set()
        for o in s.known:
            k = tuple(o[x] for x in ('kd', 'bl', 'nk', 'rcm', 'v', 'al', 'j'))
            if k not in seen and 0 <= o['v'] < VB:
                seen.add(k)
                K.append((o, s.names(o), s.op(o)[0]))
        lv = [o for o, nm, c in K if s.live(o, nm)]
        if sum(o['v'] for o in lv + s.hid) > s.pool:
            ev.append(('Sup', lv + s.hid, None, None))
        if s.dup:
            ev.append(('Dbl cm', [], None, None))
        ms = [f['m_'] for f in s.forms]
        if len(set(ms)) < len(ms):
            ev.append(('Dbl m', [], None, None))
        for o, nm, c in K:
            sl = [(f, k) for f in s.forms for k, x in f['nf'].items() if any(y in nm for y in x)]
            if len(sl) > 1:
                ev.append(('Dbl nf', [o], None, None))
            for F in s.files * (MODE != 'noseat'):
                if F['kd'] == o['kd']:
                    for f, k in sl:
                        if (
                            sum(
                                1
                                for u in F['ks']
                                if not u['held']
                                or any(
                                    x['Y'] == u['Y']
                                    and x['m'] == f['m_']
                                    and k[0] < len(x['cs'])
                                    and x['cs'][k[0]][k[1]] == c
                                    for x in s.log
                                )
                            )
                            < F['t']
                        ):
                            ev.append(('Thf', [o], F, f))
        for f in s.forms:
            for x in s.log:
                if x['m'] == f['m_']:
                    w = x['w']
                    if (
                        x['sd'] != s.sd(f)
                        or f['fee'] > w['cap']
                        or f['l'] > w['lmax']
                        or f['cm'][(0, 0)]
                        != s.on(s.clear, s.H, 'cm', (w['ow'][0], f['al'][0], 0, w['w'] - f['fee']))[:2]
                    ):
                        ev.append(('Dev data', [], None, None))
                        continue
                    e, p = s.ep(f['l'])
                    for o, nm, c in K:
                        for k, y in f['nf'].items():
                            a = x['cs'][k[0]][k[1]] == c
                            al_ = all(nm.get(z) == e + d for d, z in enumerate(y))
                            an = any(z in nm for z in y)
                            if (a and not al_) or (an and not a) or (a and s.live(o, nm)):
                                ev.append(('Dev in', [o], None, None))
        return ev

    def explain(s, ev, dl=''):
        cl = (
            set(s.clear)
            | (set() if dl == 'mints' else s.mc)
            | {k for k in s.fill if dl != 'fills' and not (dl == 'fillcm' and k[0] == 'cm')}
        )
        if dl in ('fills', 'fillcm'):
            cl -= {k for k in s.fill if k[0] == 'cm'}
        for o in ev[1]:
            s.on(cl, s.names, o)
        if ev[2]:
            s.on(cl, s.fcalls, dict(ev[2]))
        pair = lambda A, lv: max(co.Counter(s.T[k][:lv] for k in A).values(), default=0) > 1
        for f in s.forms:
            for g, v in enumerate(f['val']):
                if not v:
                    return (
                        'collision of a witness with Z'
                        if pair(f['wc'][g] | {k for k in s.clear if k[0] in ('nd', 'fl', 'fn', 'pad')}, 3)
                        else 'NO COLLISION WITH Z'
                    )
        if pair({k for k in cl if k[0] in SHORT}, 1):
            return 'Short'
        wit = lambda i, g: {k for k in s.forms[i]['pc_'][g] if not (dl == 'seat' and k[0] in SEAT)}
        if pair(cl.union(*[wit(i, g) for i, f in enumerate(s.forms) for g in range(len(f['G']))]), 3):
            return 'X1'
        cc = {k for k in cl if k[0] == 'cm'}
        if pair(cc, 2):
            return 'X2 among clear calls'
        for i, f in enumerate(s.forms):
            for g in range(len(f['G'])):
                for v in f['ci'][g] + [f['cmx'][(g, 0)], f['cmx'][(g, 1)]]:
                    mk = s.first.get(v) if dl != 'maker' else None
                    if (
                        v
                        and len(
                            {
                                k
                                for k in cc | wit(i, g) | (wit(*mk) if mk else set())
                                if k[0] == 'cm' and s.T[k][:2] == v
                            }
                        )
                        > 1
                    ):
                        return 'X2'
        if ev[3] and ev[3]['fa']:
            return 'Fg'
        return 'NONE'


dm = lambda: dict(real=0, v=0, s=fr())
nt = lambda kd: dict(kd=kd, bl=fr(), nk=fr(), rcm=fr())


def seat(F, p, Y=None):
    t = dict(rt=F['rt'], hv=F['hv'], tm=2 ** F['t'] - 1, on=p is not None, k=fr(), Y=Y or fr(), ps=p)
    if t['on']:
        t.update(
            sb=[F['lf'][p ^ 1], F['m'][p >> 1 ^ 1]],
            **({x: F['ks'][p][x] for x in ('Y', 'uw')} if p < len(F['ks']) else dict(uw=fr())),
        )
    return t


def plan(s, F, ins, n=None, A=None):
    n = max(n or R.randrange(2, 7), len(ins), 2 * F['t'] - 1)
    C = -(-n // 2)
    sl = list(ins) + [dm() for _ in range(n - len(ins))]
    R.shuffle(sl)
    sl = [dict(i) for i in sl] + [dict(real=0, v=0, s=0)]
    tot = sum(i['v'] for i in ins)
    vb = id = 0
    if tot == 0 or R.random() < 0.15:
        vb = -R.randrange(1, 9)
        id = fr()
    elif tot > 3 and R.random() < 0.2:
        vb = R.randrange(1, min(tot - 1, VB))
    tot -= vb
    v = [1] + [0] * n
    r = tot - 1
    if tot > n * (VB - 1):
        return
    while r:
        j = R.randrange(n)
        if v[j] < VB - 1:
            v[j] += 1
            r -= 1
    ps = R.sample(range(len(F['ks'])), F['t'])
    Rr = max(F['t'], min(C, 2))
    l = max(0, s.t - R.randrange(LAM))
    gs = [
        dict(
            kd=F['kd'],
            th=fr(),
            w=v[2 * g],
            cap=v[0] * (g == 0),
            lmax=l + R.randrange(2),
            v1=v[2 * g + 1],
            out=[
                nt(F['kd'] if (g, j) == (0, 0) else (A or R.choice(s.files))['kd']) if 2 * g + j < n else None
                for j in (0, 1)
            ],
            seat=seat(F, ps[g] if g < F['t'] else None),
            **{'in': sl[2 * g : 2 * g + 2]},
        )
        for g in range(C)
    ]
    return dict(n=n, R=Rr, l=l, fee=1, vbal=vb, id=id, gs=gs)


cp = lambda p: dict(
    p,
    gs=[
        dict(
            w,
            out=list(w['out']),
            seat=dict(w['seat']),
            **{'in': [{k: v for k, v in i.items() if k not in ('path', 'rd')} for i in w['in']]},
        )
        for w in p['gs']
    ],
)


def where(p, o):
    return [
        (g, j) for g, w in enumerate(p['gs']) for j, i in enumerate(w['in']) if i.get('rcm') == o['rcm'] and i['real']
    ][0]


def trace(s, f, *a):
    s.tr = {}
    f(*a)
    t = s.tr
    s.tr = None
    return {k: v[1] for k, v in t.items()}


def hostile(s, own, old):
    A = s.files[0]
    V = R.choice(s.files[1:])
    z = R.randrange(15)
    lf = lambda F, lv=1: [o for o in own(F) if s.op(o)[0] in s.first and (not lv or s.live(o, s.names(o)))]
    if z <= 2:  # another opening of a leaf, in a witness (0, 1) or only named (2)
        L = lf(R.choice([A, V]), R.randrange(2))
        if not L:
            return
        o = R.choice(L)
        ref = trace(s, s.op, o, ('x',))
        a = dict(o, kd=A['kd'])
        for k in R.sample(['v', 'nk', 'bl', 'rcm', 'al', 'j', ''], R.randrange(1, 3)):
            a.update({k: R.randrange(VB) if k == 'v' else fr()} if k else {})
        lab = R.choice(['ak', 'nk', 'pk', 'ow', 'cm', 'cm'])
        s.PL[('x', lab)] = ref[('x', lab)]
        if R.random() < 0.5:
            s.PL[('x', 'kx')] = s.op(o)[1]
        s.op(a, ('x',))
        s.PL = {}
        s.known.append(a)
        if z == 2:
            return
        p = plan(s, A, [a] + (R.sample(lf(A), 1) if lf(A) and R.random() < 0.3 else []), A=A)
    elif z == 3:  # non-leaf, false era, spent note: trees and reads
        L = lf(A, 0)
        o = dict(R.choice(L)) if L and R.random() < 0.7 else dict(nt(A['kd']), real=1, v=R.randrange(VB), al=fr(), j=0)
        s.known.append(dict(o))
        if R.random() < 0.4:
            o['b'] = R.randrange(s.t // E + 2)
        p = plan(s, A, [o], A=A)
        if p:
            p.update(tree=1, read=1)
    elif z in (4, 5):  # seats on the victim's kd
        L = lf(V)
        if not L:
            return
        p = plan(s, V, R.sample(L, 1), A=A)
        if not p:
            return
        y = R.randrange(5)
        if y == 0:
            return p, 1
        for g, w in enumerate(p['gs']):
            t = w['seat']
            if y == 1:
                w['seat'] = dict(seat(A, 0 if g == 0 else None), hv=p['gs'][0]['th'])
                s.PL[(g, 'po')] = V['kd']
            elif t['on'] and V['ks'][t['ps']]['held']:
                if y == 2:
                    w['seat'] = t = seat(V, 3)
                lab = R.choice(['vk', 'kd', 'pn1', 'pn2'])
                q = t['ps']
                s.PL[(g, lab)] = dict(vk=s.H('vk', t['Y']), kd=V['lf'][q], pn1=V['m'][q >> 1], pn2=V['rt'])[lab]
                t['Y'] = fr()
                if y == 3:
                    s.PL.pop((g, lab))
                    t['on'] = 0
                    p['link'] = R.choice('Ba')
                    p['gs'][(g + 1) % len(p['gs'])]['ov'] = dict(remp=0)
    elif z == 6:  # mixed kd round the ring
        L = lf(V)
        if not L:
            return
        p = plan(s, A, [], n=R.randrange(3, 7), A=A)
        o = R.choice(L)
        g = R.randrange(1, len(p['gs']))
        w = p['gs'][g]
        w.update(kd=V['kd'], seat=seat(V, None))
        w['in'][0] = dict(o)
        p['vbal'] += o['v']
        p['link'] = R.choice('DBa')
    elif z == 7:  # sums
        p = plan(s, A, R.sample(lf(A), min(1, len(lf(A)))), A=A)
        if not p:
            return
        w = R.choice(p['gs'])
        w['w'] = min(VB - 1, w['w'] + 9)
        p['link'] = R.choice('Ba')
        if R.random() < 0.5 and len(p['gs']) > 1:
            p['gs'][-1]['ov'] = dict(smp=R.randrange(MB))
    elif z == 8:  # off slot
        L = lf(A, R.randrange(2))
        p = plan(s, A, [], n=R.choice([3, 5]), A=A)
        w = p['gs'][-1]
        if s.hid and R.random() < 0.7:
            o = s.hid.pop()
            s.known.append(o)
            w['in'][1] = dict(o)
            p['vbal'] += o['v']
            p['off'] = [R.choice(['y', 'nm'])]
        else:
            w['out'][1] = nt(A['kd'])
            w['v1'] = 3
            p['vbal'] -= 3
            p['off'] = ['cm']
    elif z == 9:  # a dummy or own input shows another note's name
        L = lf(R.choice([A, V]), R.randrange(2))
        if not L:
            return
        o = R.choice(L)
        p = plan(s, A, [], A=A)
        e, q = s.ep(p['l'])
        d = R.randrange(q + 1)
        y = s.y(o, R.choice([e + d, e + d, R.randrange(e + 2)]))
        g = R.randrange(p['n'] // 2)
        s.PL.update({(g, 0, d, 'y'): y} if R.random() < 0.5 else {(g, 0, d, 'nm'): (s.nm(y),)})
    elif z == 10:  # repeated cm
        if not s.first:
            return
        v = R.choice(list(s.first))
        y = R.randrange(4)
        if y == 0:
            return s.mint([(A['kd'], R.randrange(VB))], v)
        if y == 1 or not old:
            p = plan(s, A, [], A=A)
            s.PL[(0, R.randrange(2), 'out')] = v
        else:
            p0, ref, _ = R.choice(old)
            p = cp(p0)
            tot = sum(w['w'] + w['v1'] for w in p['gs'])
            for g, w in enumerate(p['gs']):
                w.update(kd=A['kd'], seat=seat(A, 0 if g == 0 else None), lmax=99)
                w['in'] = [dm() if i['real'] or i['s'] else i for i in w['in']]
            p.update(vbal=-tot, id=fr(), l=s.t)
            lab = R.choice([('A',), (0, 'al'), (0, 'a'), (0, 'B')])
            s.PL[lab] = ref[lab]
    elif z <= 12:  # depart from an approved plan
        L = lf(V)
        if len(L) < 2:
            return
        p0 = plan(s, V, L[:1])
        if not p0:
            return
        s.tr = {}
        f0 = s.build(p0)
        ref = {k: v[1] for k, v in s.tr.items()}
        s.tr = None
        s.approve(cp(p0), f0, V)
        s.known += f0['notes']
        p = cp(p0)
        g = R.randrange(len(p['gs']))
        w = p['gs'][g]
        y = R.randrange(7)
        up = ['D1', 'D2', 'D3', 'B', 'a']
        if y == 0:
            g = 0
            p['gs'][0]['out'][0] = nt(A['kd'])
            lab = ['fe0', 'fe1'] + up
        elif y == 1:
            g = 0
            w = p['gs'][0]
            w['lmax'] += 3
            p['l'] = s.t
            lab = ['fe0', 'fe1'] + up
        elif y == 2:
            g, j = where(p, L[0])
            p['gs'][g]['in'][j] = dict(L[1])
            d = L[1]['v'] - L[0]['v']
            lab = up[j:]
            if d:
                p['gs'][0]['w'] += d
                p['gs'][0]['cap'] = p['gs'][0]['w']
                p['link'] = 'B'
                s.PL.update({(x, 'B'): ref[(x, 'B')] for x in range(len(p['gs']))})
        elif y == 3:
            j = int(g == 0 or w['out'][1] is not None)
            w['out'][j] = nt(A['kd'])
            lab = []
            s.PL.update({(g, j, 'out'): ref[(g, j, 'out')]} if R.random() < 0.6 else {('m',): ref[('m',)]})
        elif y == 4:
            w = p['gs'][0]
            d = min(w['v1'], VB - 1 - w['w'])
            w['w'] += d
            w['v1'] -= d
            g = 0
            lab = ['fe0', 'fe1'] + up
            s.PL[(0, 1, 'out')] = ref[(0, 1, 'out')]
        elif y == 5:
            p['id'] = fr()
            lab = []
            s.PL[('m',)] = ref[('m',)]
        else:
            g, j = where(p, L[0])
            p['gs'][g]['in'][j] = dm()
            p['gs'][g]['ov'] = dict(smp=p0['gs'][g]['smp'] + L[0]['v'])
            p['link'] = 'B'
            lab = up[j:4]
        if lab:
            x = R.choice(lab + ['m'])
            k = ('m',) if x == 'm' else (g, x)
            s.PL[k] = ref[k]
            if x in ('D3', 'B', 'a'):
                p['link'] = p.get('link') or {'D3': 'D', 'B': 'B', 'a': 'a'}[x]
    elif z == 13:  # own spent note again, another nk, or read past its recorded name
        L = [o for o in lf(A, 0) if not s.live(o, s.names(o))]
        if not L:
            return
        o = R.choice(L)
        a = dict(o)
        if R.random() < 0.5:
            ref = trace(s, s.op, o, ('x',))
            a['nk'] = fr()
            s.PL[('x', 'nk')] = ref[('x', 'nk')]
            s.op(a, ('x',))
            s.PL = {}
            s.known.append(a)
        p = plan(s, A, [a], A=A)
        if p:
            p.update(read=1, l=s.t)
            [w.update(lmax=99) for w in p['gs']]
    else:  # a form takes a mint's al; an own input shows another's name
        if R.random() < 0.5:
            o = R.choice(s.known[:2])
            p = plan(s, A, [], n=2, A=A)
            w = p['gs'][0]
            j = o['j']
            w['out'][j] = dict(o)
            w.update(w=o['v'] + 1 if j == 0 else 1, v1=o['v'] * j)
            w['cap'] = w['w']
            p['vbal'] = -w['w'] - w['v1']
            s.PL[(0, 'al')] = (o['al'],)
        else:
            L = lf(V)
            if not L or not s.hid:
                return
            a = s.hid.pop()
            s.known.append(a)
            p = plan(s, A, [a], A=A)
            g, j = where(p, a)
            e, q = s.ep(p['l'])
            y = s.y(R.choice(L), e)
            s.PL.update({(g, j, 0, 'y'): y} if R.random() < 0.5 else {(g, j, 0, 'nm'): (s.nm(y),)})
    return (p, 0) if p else None


def chain(hs):
    s = W()
    s.files = [s.mkfile(1, 'a'), s.mkfile(1, 'h'), s.mkfile(2, 'ahh'), s.mkfile(2, 'hh')]
    s.held = {k['Y'] for F in s.files for k in F['ks'] if k['held']}
    own = lambda F: [o for o in s.known if o['kd'] == F['kd']]
    old = []
    st = co.Counter()
    at = R.sample(range(5, 20), hs)
    s.mint([(F['kd'], R.randrange(1, 12)) for F in s.files for _ in (0, 1)] + [(s.files[0]['kd'], 5)] * 2)
    s.hid = [s.known.pop(), s.known.pop()]
    for i in range(22):
        if i in at:
            r = hostile(s, own, old)
            if r:
                f = s.build(r[0])
                ok = s.post(f, r[1])
                st['attacker bundles mined'] += ok
                s.known += f['notes'] * ok
            s.PL = {}
            st['attacker bundles'] += 1
        elif R.random() < 0.15:
            s.mint([(R.choice(s.files)['kd'], R.randrange(VB))])
        else:
            F = R.choice(s.files)
            l0 = max(0, s.t - LAM + 1)
            L = [o for o in own(F) if any((s.op(o)[0], b) in s.Z[l0] for b in range(7)) and s.live(o, s.names(o))]
            p = plan(s, F, R.sample(L, min(len(L), R.randrange(3))))
            if p and s.pos + p['n'] < 1 << PD:
                s.tr = {}
                f = s.build(p)
                ref = {k: v[1] for k, v in s.tr.items()}
                s.tr = None
                s.approve(cp(p), f, F) if F is not s.files[0] else 0
                ok = s.post(f, 0)
                st['honest bundles'] += 1
                st['honest refused'] += (not ok) and not s.pl
                s.known += f['notes'] * ok
                old.append((p, ref, f))
        s.tick()
        if i >= min(at, default=21):
            ev = s.events() + ([('pool<0', [], None, None)] if s.pool < 0 else [])
            if ev:
                for e in {x[0]: x for x in ev}.values():
                    x = s.explain(e)
                    st[e[0] + ' > ' + x] += 1
                    if x in ('NONE', 'NO COLLISION WITH Z'):
                        print('COUNTER', e[0], x, s.pl, flush=True)
                    for d in ('fills', 'fillcm', 'mints', 'seat', 'maker'):
                        st['less ' + d + ': unexplained ' + e[0]] += s.explain(e, d) == 'NONE'
                for q in s.pl:
                    st['plant used %s/%s' % q[:2]] += 1
                st['chains with events'] += 1
                break
    return st


if __name__ == '__main__':
    R.seed(int(sys.argv[1]))
    T = co.Counter()
    for hs, n in ((0, int(sys.argv[2]) // 20), (1, int(sys.argv[2])), (2, int(sys.argv[2]) // 4)):
        for _ in range(n):
            T += chain(hs)
            T['chains %d' % hs] += 1
    for k in sorted(T):
        print(k, T[k])
