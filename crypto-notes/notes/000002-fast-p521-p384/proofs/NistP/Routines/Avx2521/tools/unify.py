"""unify.py K.fn A TOP PRODUCTS SEGMENTS: which words of the segments of the ladder are taken by halves (A.given); words that pass between them in TOP
are split on both sides or on neither.  A.split has the choices for the multiplications.  Not trusted."""
from forms import *
T = wordfn.parse(open(sys.argv[1]).read()); ids = {f.name: i for i, f in enumerate(T)}
A, top_, prods, segs = sys.argv[2], T[ids[sys.argv[3]]], [ids[n] for n in sys.argv[4].split(',')], [ids[n] for n in sys.argv[5].split(',')]
sp = {int(w[1]): w[3][1:] for w in map(str.split, open(A + '.split')) if w[0] != '#'}
rep = {int(w[2]): ids[w[3]] for w in map(str.split, open(A + '.split')) if w[0] == '#'}
par = {}
def root(x):
    while par.setdefault(x, x) != x: par[x] = par[par[x]]; x = par[x]
    return x
def join(a, b): par[root(a)] = root(b)
for k, s in enumerate(top_.body):
    if s[0] == 'app' and (g := rep.get(s[1], s[1])) in segs:
        for i, a in enumerate(s[2]):
            if a[0] == 'n': join(a, (g, 'i', i))
        for j in range(s[3]): join(('n', top_.first[k] + j), (g, 'o', j))
use = {}
def uses(f, name):
    """0: whole, h: a half, 1 and 2: by a product that takes signed or unsigned halves; the lower half of a word with a new upper half is only kept"""
    wide = {a for s in f.body for a in ([x[0] for x in s[1] if x[1] + x[2] > 32] if s[0] == 'cat' else wordfn.uses(s))} | set(f.outs)
    for k, s in enumerate(f.body):
        if s[0] == 'app' and s[1] in prods: l = [(a, int(sp[s[1]][i])) for i, a in enumerate(s[2]) if i or T[s[1]].nin < 30]
        elif s[0] == 'app' and rep.get(s[1], s[1]) in segs: l = []
        elif s[0] == 'app': l = [(a, 'h' if sp.get(rep.get(s[1], s[1]), '0' * len(s[2]))[i] != '0' else 0) for i, a in enumerate(s[2])]
        elif s[0] == 'cat': l = [(a, 'h' if lo + n <= 32 or lo >= 32 else 0) for j, (a, lo, n) in enumerate(s[1]) if (j, lo, n) != (0, 0, 32) or len(s[1]) == 1 or s[1][1][1:] != (3, 29)]
        elif s[1] in ('sext:32', 'mul32u', 'mul32s') or s[1] == 'add' and ('n', f.first[k]) not in wide: l = [(a, 'h') for a in s[2:4]]
        else: l = [(a, 0) for a in wordfn.uses(s)]
        for a, u in l:
            if a[0] == 'n' and name(a[1]): use.setdefault(root(name(a[1])), set()).add(u)
for g in segs:
    for j, a in enumerate(T[g].outs):
        if a[0] == 'n' and a[1] < T[g].nin: join((g, 'i', a[1]), (g, 'o', j))
for g in segs: uses(T[g], lambda i: i < T[g].nin and (g, 'i', i))
made = {top_.first[k] + j for k, s in enumerate(top_.body) if s[0] == 'app' and rep.get(s[1], s[1]) in segs for j in range(s[3])}
for a in {a for s in top_.body if s[0] != 'app' for a in wordfn.uses(s) if a[1] in made}: use.setdefault(root(a), set()).add(0)
for s in top_.body:
    if s[0] == 'app' and s[1] in prods:
        for i, a in enumerate(s[2]): use.setdefault(root(a), set()).add(int(sp[s[1]][i]))
for a in top_.outs: use.setdefault(root(a), set()).add(0)
flag = lambda x: (lambda u: 2 if 2 in u else int(1 in u or u == {'h'}))(use.get(root(x), set()))
given = [l for l in open(A + '.given') if ids[l.split()[0]] not in prods + segs]
given += ['%s b%s b%s\n' % (T[g].name, ''.join(str(flag((g, 'i', i))) for i in range(T[g].nin)), ''.join(str(flag((g, 'o', j))) for j in range(len(T[g].outs)))) for g in segs]
open(A + '.given', 'w').write(''.join(given))
