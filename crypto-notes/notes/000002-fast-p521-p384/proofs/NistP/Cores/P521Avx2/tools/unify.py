"""unify.py K.fn A UNSIGNED OUTER.. (UNSIGNED: a kernel whose halves are unsigned; its first input is not looked at): words that pass between calls are split on both sides or on neither; writes A.given"""
import os, sys; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../tools-machine'))
import wordfn
T = wordfn.parse(open(sys.argv[1]).read()); ids = {f.name: i for i, f in enumerate(T)}
sp, rep = {}, {}
for l in open(sys.argv[2] + '.split'):
    w = l.split()
    if w[0] == '#': rep[int(w[2])] = ids[w[3]]
    else: sp[int(w[1])] = (w[0], [c == '1' for c in w[3][1:]], [c == '1' for c in w[4][1:]])
uns = ids[sys.argv.pop(3)]
junk = {(uns, 0)}
for g, f in enumerate(T):
    real = {a[1] for s in f.body for i, a in enumerate(wordfn.uses(s)) if a[0] == 'n' and not (s[0] == 'app' and (s[1], i) in junk)} | {a[1] for a in f.outs if a[0] == 'n'}
    junk |= {(g, i) for i in range(f.nin) if i not in real}
par = {}
def root(x):
    while par.setdefault(x, x) != x: par[x] = par[par[x]]; x = par[x]
    return x
def join(a, b): par[root(a)] = root(b)
for n in sys.argv[3:] + [v[0] for g, v in sp.items() if v[0] not in sys.argv[3:] and '=' + v[0] not in sys.argv[3:]]:
    top = n.startswith('='); F = ids[n.lstrip('=')]; f = T[F]
    if not top:
        for i in range(f.nin): join((F, 'n', i), (F, 'i', i))
        for j, a in enumerate(f.outs):
            if a[0] == 'n': join((F, 'n', a[1]), (F, 'o', j))
    for k, s in enumerate(f.body):
        if s[0] == 'app':
            g = rep.get(s[1], s[1])
            for i, a in enumerate(s[2]):
                if a[0] == 'n' and (s[1], i) not in junk: join((F, 'n', a[1]), (g, 'i', i))
            for j in range(s[3]): join((F, 'n', f.first[k] + j), (g, 'o', j))
outer = {ids[n.lstrip('=')] for n in sys.argv[3:]}
yes, no = set(), {}
for g, (n, si, so) in sp.items():
    if g in outer: continue
    used = {a[1] for s in T[g].body for a in wordfn.uses(s) if a[0] == 'n'}
    for t, l in (('i', si), ('o', so)):
        for i, b in enumerate(l):
            if b and (t, (g, i) in junk) != ('i', True): yes.add(root((g, t, i)))
            elif t == 'i' and i in used: no[root((g, t, i))] = (n, i)
for g in outer:
    for s in T[g].body:
        if s[0] == 'cat': yes |= {root((g, 'n', a[1])) for a, lo, n in s[1] if a[0] == 'n' and n == 32 and lo in (0, 32) and a[1] >= T[g].nin and T[g].body[T[g].pos[a[1]]][0] == 'app'}
un = {root((uns, 'i', i)) for i, b in enumerate(sp[uns][1]) if b and i}
un -= {root((g, 'i', i)) for g, v in sp.items() if g != uns and not any(s[0] == 'app' for s in T[g].body) for i, b in enumerate(v[1]) if b}
print('conflicts', [no[r] for r in yes if r in no])
with open(sys.argv[2] + '.given', 'w') as o:
    for g, (n, si, so) in sp.items():
        if '=' + n in sys.argv[3:]: continue
        fl = lambda t, l: 'b' + ''.join('012'[(root((g, t, i)) in yes) + (root((g, t, i)) in un)] for i in range(len(l)))
        o.write('%s %s %s\n' % (n, fl('i', si), fl('o', so)))
