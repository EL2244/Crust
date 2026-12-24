"""outline.py IN OUT MUL SQR SEGMENT..: the multiplications that stand in line become calls.  IN.fn, IN.con, IN.probes come from symx; the segments hd and fin
give the forms of the multiplications in line; a square of a difference of two operands is a function of its own (dsq0, ..).  Writes OUT.fn (the table without these two, and with imul and isqr at its end), OUT.con and OUT.cut. Not trusted."""
import random, re
from forms import *
inp, out, mul, sqr, *names = sys.argv[1:]
T = wordfn.parse(open(inp + '.fn').read()); ids = {f.name: i for i, f in enumerate(T)}
con = {t.split()[0]: t for t in open(inp + '.con').read().split('contract ')[1:]}
pre = lambda n: dict(x.split('=') for x in con[n].split('\n pre ')[1].split('\n')[0].split())
def places(n):
    """for each input of a product: which operand, and the number of the word in its slot"""
    p = pre(n); at = {p[r].split('+')[0]: (k, int(p[r].split('+')[1])) for k, r in enumerate(('rsi', 'rbx')) if '+' in p.get(r, '')}
    by = {int(v[2:]): k.split(':') for k, v in p.items() if v.startswith('in') and ':' in k}
    return [(at[by[i][0]][0], int(by[i][1]) + (128 - at[by[i][0]][1]) // 8) for i in range(T[ids[n]].nin)]
PL = {mul: places(mul), sqr: places(sqr)}
def cell(t):
    if t.startswith('cat('): return tuple((wordfn.atom(a), int(l), int(n)) for a, l, n in (x.split(':') for x in t[4:-1].split(',')))
    return ((wordfn.atom(t) if re.fullmatch(r'n\d+|0x\w+', t) else ('c', 0), 0, 64),)
def found(n, forms):
    """occurrences in segment n: kind, arguments (as concatenations), nodes of the results"""
    f, r, res = T[ids[n]], random.Random(1), []
    runs = [f.nodes([r.getrandbits(64) for _ in range(f.nin)], T) for _ in range(3)]
    where = {}
    for k, s in enumerate(f.body):
        if s[0] != 'app': where.setdefault(tuple(v[f.first[k]] for v in runs), f.first[k])
    val = lambda c, v: sum(((a[1] if a[0] == 'c' else v[a[1]]) >> l & (1 << m) - 1) << sum(x[2] for x in c[:j]) for j, (a, l, m) in enumerate(c))
    slots = []
    for l in open(inp + '.probes'):
        w = l.split()
        if w[1] == n: slots += [[cell(t) for t in w[4 + 32 * j:36 + 32 * j]] for j in range(len(w[4:]) // 32)]
    slots = list(dict.fromkeys(map(tuple, slots)))
    for kind, pairs in ((mul, [(a, b) for a in slots for b in slots if a != b]), (sqr, [(a,) for a in slots])):
        for ops in pairs:
            args = [ops[k][j] for k, j in PL[kind]]
            ys = [forms[kind].run([val(c, v) for c in args], T) for v in runs]
            o = [where.get(t) for t in zip(*ys)]
            if None not in o and len(set(o)) == len(o) and o not in [x[2] for x in res]: res.append((kind, args, o))
    return res
def form(n, kind, name):
    f = T[ids[n]]
    (_, args, o), = [x for x in found(n, {k: T[ids[k]] for k in PL}) if x[0] == kind and all(len(c) == 1 and (c[0][0][0] == 'c' or c[0][0][1] < f.nin) for c in x[1])]
    return f.cut(name, [c[0][0] for c in args], [('n', k) for k in o])[0]
forms = {mul: form('hd', mul, 'imul'), sqr: form('fin', sqr, 'isqr')}
keep = [f for f in T if f.name not in ('hd', 'fin')]; assert keep == T[:len(keep)]
number = {mul: len(keep), sqr: len(keep) + 1}
def diffs(f, args):
    """for a square of a difference of two operands: the minuends, subtrahends and other inputs (words times eight, word 8 plain)"""
    subs = {f.first[k]: s for k, s in enumerate(f.body) if s[:2] == ('op', 'sub') and all(a[0] == 'n' for a in s[2:4]) and (s[3][1] < f.nin or f.body[f.pos[s[3][1]]][0] != 'cat')}
    cell = {c: a for (_, c), a in zip(SQPL, args)}
    def first(c):
        seen, st = set(), [x[0] for x in c]
        while st:
            x = st.pop()
            if x[0] == 'c' or x in seen or x[1] < f.nin: continue
            seen.add(x)
            if x[1] in subs: return x[1]
            st += wordfn.uses(f.body[f.pos[x[1]]])
    word = [first(cell[(s8place(k) + 128) // 8]) for k in range(9)]
    if None in word: return None
    if not all(len(cell[(s8place(k) + 128) // 8]) == 1 and cell[(s8place(k) + 128) // 8][0][0] == ('n', word[k]) or k == 8 for k in range(9)): return None
    ins = [subs[w][2] for w in word] + [subs[w][3] for w in word]
    stop, extra, seen, st = set(word), set(), set(), [x[0] for c in args for x in c]
    while st:
        x = st.pop()
        if x[0] == 'c' or x in seen or x[1] in stop: continue
        seen.add(x)
        if x[1] < f.nin: extra.add(x)
        else: st += wordfn.uses(f.body[f.pos[x[1]]])
    return ins + sorted(extra - set(ins), key=lambda a: a[1])
dsq = []
def outlined(n):  # the multiplications in line
    f, occ = T[ids[n]], found(n, forms)
    for j, (kind, args, o) in enumerate(occ):
        if kind == sqr and (ins := diffs(f, args)):
            d, _ = f.cut('dsq', ins, [('n', k) for k in o])
            i = next((i for i, u in enumerate(dsq) if u.key() == d.key()), None)
            if i is None: i = len(dsq); d.name = 'dsq%d' % i; dsq.append(d)
            occ[j] = ('dsq%d' % i, [((a, 0, 64),) for a in ins], o)
    after = {}
    for x in occ: after.setdefault(max([f.pos.get(a[1], -1) for c in x[1] for a, _, _ in c if a[0] == 'n'] + [-1]), []).append(x)
    body, to, size = [], {i: i for i in range(f.nin)}, f.nin
    r = lambda a: a if a[0] == 'c' else ('n', to[a[1]])
    fixed = {}
    for k in range(-1, len(f.body)):
        if k >= 0:
            s = f.body[k]; body.append(wordfn.rename(s, r))
            for d in range(wordfn.width(s)): to[f.first[k] + d] = fixed.get(f.first[k] + d, size + d)
            size += wordfn.width(s)
        for kind, args, o in after.get(k, ()):
            a = []
            for c in args:
                if len(c) == 1 and c[0][1:] == (0, 64): a.append(r(c[0][0]))
                else: body.append(('cat', tuple((r(x), l, m) for x, l, m in c))); a.append(('n', size)); size += 1
            body.append(('app', number.get(kind) or len(keep) + 2 + int(kind[3:]), tuple(a), len(o))); fixed.update({x: size + j for j, x in enumerate(o)}); size += len(o)
    g = wordfn.Fn(n, f.nin, body, [r(a) for a in f.outs])
    g = g.cut(n, [('n', i) for i in range(g.nin)], g.outs)[0]
    x = [random.getrandbits(64) for _ in range(f.nin)]
    assert g.run(x, keep + [forms[mul], forms[sqr]] + dsq) == f.run(x, T)
    assert not any(s[:2] in (('op', 'umulh'), ('op', 'smulh')) for s in g.body), n
    print(n, len(occ), 'products in line,', len(g.body), 'statements')
    return g
SQPL = PL[sqr]
new = {n: outlined(n) for n in names}
x = {f.name: [random.getrandbits(64) for _ in range(f.nin)] for f in new.values()}
full = keep + [forms[mul], forms[sqr]] + dsq
for n, g in new.items(): assert g.run(x[n], full) == T[ids[n]].run(x[n], T), n
open(out + '.fn', 'w').write(''.join(new.get(f.name, f).text(i) for i, f in enumerate(full)))
open(out + '.cut', 'w').write(''.join(f.text(i) for i, f in enumerate([forms[mul], forms[sqr]] + dsq + list(new.values()))))
open(out + '.con', 'w').write(''.join('contract ' + t for n, t in con.items() if n not in ('hd', 'fin')) +
                              'contract ' + con[mul].replace(mul, 'imul', 1) + 'contract ' + con[sqr].replace(sqr, 'isqr', 1))
open(out + '.con', 'a').write(''.join('contract %s %d entry 0\n pre\n post\n' % (f.name, len(keep) + 2 + j) for j, f in enumerate(dsq)))
