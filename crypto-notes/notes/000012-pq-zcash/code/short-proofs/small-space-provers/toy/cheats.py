# Cheating provers for the toy. Arguments: (configuration, tuned, tape), trials, comma-separated modes.
# Modes: end (a flipped bit in the run), gam (a false weighted sum of the rows), dev (one altered message),
# val (a wrong tape read), cell (the verifier's tape differs in one cell).
# MODE:naive does not patch its messages; MODE:CHECK switches off the named check, as a control. See ../README.md.
from tuned import *
import random, sys, collections
from ast import literal_eval


def solve(A, B):
    n = len(A)
    A = [A[i] + B[i] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c]), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        A[c] = vs(inv(A[c][c]), A[c])
        for i in range(n):
            if i != c and A[i][c]:
                A[i] = vadd(A[i], vs(A[i][c], A[c]))
    return [r[n:] for r in A]


class CX(Ctx):
    off = ''

    def chk(s, c, why):
        if why != s.off:
            super().chk(c, why)

    def coin(s, n, tag=''):
        v = super().coin(n, tag)
        if tag == 'h' and s.cur.get('E'):
            a = s.cur['a'] - len(s.cur['folds'])
            lam = s.par.lam
            E = s.cur['E']
            s.ch.pred.append(math.prod(1 - c / s.par.L for c in collections.Counter(x >> lam for x in E).values()))
            s.Q = [fwd(('q', a, tuple(v)), a - lam, y, lam)[1] for y in range(1 << a - lam)]
            if not set(s.Q) & E:
                s.ch.miss.append(len(E))
        if (
            tag == 'rho3'
            and s.cur.get('E')
            and s.cur.get('cf')
            and set(s.Q) & s.cur['E']
            and cmb(tens(eqt(v)), [s.cur['D'][x] for x in s.Q], 1) == [0]
        ):
            s.ch.other.append('rho3')
        return v


class CP(TunedTP):
    n = 0
    esc = 0
    dev = None
    naive = False
    pp = None
    devt = None

    def __call__(s, d):
        P = s.P
        lam = P.lam
        m0 = m = super().__call__(d)
        s.n += 1
        k = d['w'][0] if d['t'] == 'lin' else d['t']
        r = (
            d['w'][2][-1:]
            if k == 'round'
            else (
                [d['w'][1][-1][1]]
                if k == 'ten' and d['w'][1]
                else [d['th'][(d.get('i') or len(d['th']) + 1) - 2][1]] if 'th' in d else []
            )
        )
        if s.pp and r:
            a, b, n = s.pp
            s.esc += cmb(lag(n, r[0]), a, len(a) // n) == cmb(lag(n, r[0]), b, len(a) // n)
        s.pp = None
        if s.n - 1 == s.dev:
            m = list(m)
            m[random.randrange(len(m))] ^= random.choice((1, random.randrange(1, 65536)))
            s.devt = (k, d['tab']['src'][0], 'cf' in d['tab'], 'dl' in d, d.get('i') is None)
        if s.naive:
            return m
        if d.get('fix'):
            m = d['fix'](m)
        if s.n - 1 == s.dev and m == m0:
            s.devt = 'void'
        if d['tab'].get('cf') and s.vec:
            if all(cmb(tens(eqt(d['tab']['cf']))[: len(e)], e, 1) == [0] for e in s.vec):
                s.other.append('col')
            s.vec = []
        if k == 'ten' and d['tab']['src'][0] == 'M' and 'cf' not in d['tab'] and m != m0:
            s.vec.append(vadd(m, m0))
        if m != m0 and (k == 'round' or d.get('i')):
            s.pp = (m0, m, P.D + 2 if k == 'round' else 3)
        if 'final' in d:
            tb = d['tab']
            n = tb['a'] - len(tb['folds'])
            w = len(m) >> n
            ch, Psi = d['final']
            m = list(m)
            rows = [d0 | y << lam for d0 in range(P.L) for y in range(1 << n - lam)]
            if s.n - 1 == s.dev:
                rows = [x for x in rows if m[x * w : (x + 1) * w] == m0[x * w : (x + 1) * w]]
            rows = rows[: P.Del + len(Psi)]
            E = [tens(eqt(p[0])) for p in Psi]
            sy = vadd(syn(m, w, P.Del), ch)
            B = [sy[b * w : (b + 1) * w] for b in range(P.Del)] + [vadd(cmb(e, m, w), p[1]) for e, p in zip(E, Psi)]
            if any(map(any, B)) and len(rows) == len(B):
                for x, v in zip(
                    rows,
                    solve([[pw(x, b) for x in rows] for b in range(P.Del)] + [[e[x] for x in rows] for e in E], B)
                    or [],
                ):
                    m[x * w : (x + 1) * w] = vadd(m[x * w : (x + 1) * w], v)
            tb['D'] = vadd(m, m0)
            tb['E'] = {x for x in range(1 << n) if m0[x * w : (x + 1) * w] != m[x * w : (x + 1) * w]}
        return m


per, FG, c0 = findF()
cfg, tuned, H_ = literal_eval(sys.argv[1])
N = int(sys.argv[2])
random.seed(sys.argv[3] + sys.argv[1])
m = cfg[0] * cfg[1]
for name in sys.argv[3].split(','):
    mode, _, opt = name.partition(':')
    st = collections.Counter()
    why = collections.Counter()
    ty = set()
    nm = None
    for it in range(N):
        tape = [[random.randrange(2), random.randrange(2)] for _ in range(1 << m)] if H_ else None
        P = PT(*cfg, tapeG(m) if H_ else FG, tuned, tape)
        c = [0] * P.s if H_ else c0
        tr = P.run(c, 1 << m)
        u = tape
        th = [(random.randrange(65536), random.randrange(65536)) for _ in range(m)]
        if mode == 'val':  # one step reads another value; the run goes on from there
            while True:
                ts = random.randrange(1 << m)
                p = sum(tr[ts][k] << b for b, k in enumerate(P.pos))
                tape[p][0] ^= 1
                v = P.step(tr[ts])
                tape[p][0] ^= 1
                t2 = tr[: ts + 1] + P.run(v, (1 << m) - ts - 1)
                if t2[-1] != tr[-1]:
                    tr = t2
                    break
        # V's tape differs in one cell
        if mode == 'cell':
            u = [list(x) for x in tape]
            u[random.randrange(1 << m)][it & 1] ^= 1
        if mode == 'end':
            ts = random.randrange(1 << m)
            tr = tr[: ts + 1] + P.run([tr[ts + 1][0] ^ 1] + tr[ts + 1][1:], (1 << m) - ts - 1)
        z = cmb(tens(th), sum((tr[t] + tr[t + 1] for t in range(1 << m)), []), 2 * P.s)
        if mode == 'gam':
            z[it % len(z)] ^= 1
        if mode == 'dev' and not nm:
            cx = Ctx(P, b'')
            nm = len(drive_rounds(cx, RootT(cx, c, tr[-1], [(th, z)], u), TunedTP(P, m, tr))[1])
        cx = CX(P, b'%d' % it + name.encode())
        cx.off = opt
        cx.ch = ch = CP(P, m, tr)
        ch.miss = []
        ch.pred = []
        ch.other = []
        ch.vec = []
        ch.naive = opt == 'naive'
        if mode == 'dev':
            ch.dev = it % nm if opt else random.randrange(nm)
        ok, rd = drive_rounds(cx, RootT(cx, c, tr[-1], [(th, z)], u), ch)
        if ch.devt == 'void':
            st['void'] += 1
            continue
        ty.add(ch.devt)
        st['runs'] += 1
        why[cx.why] += 1
        st['pred'] += sum(ch.pred)
        if ok:
            st[
                'acc:'
                + (
                    'h missed'
                    if ch.miss
                    else 'field' if ch.esc else 'field ' + ch.other[0] if ch.other else 'no lucky coin'
                )
            ] += 1
    st['pred'] = round(st['pred'], 1)
    print(cfg, 'tuned', tuned, 'tape', H_, name, 'msgs', nm, 'types', len(ty), dict(st), dict(why), flush=True)
