"""parts.py WORK: the stages in four lanes, and the parts that are cut out of the core.  Not trusted."""
from chain import *
core = T[S[TOP].id]; W29 = [2**(29 * i) for i in range(18)]; U = 2**28 + 2**8
el = lambda idx: list(zip(idx, W29))
node = {('n', core.first[k]): s for k, s in enumerate(core.body)}; back = {s: a for a, s in node.items()}
apps = lambda n: [(k, s) for k, s in enumerate(core.body) if s[0] == 'app' and s[1] == S[n].id]
H = ('c', 2**28); Z = ('c', 0)
# carries: limb i of the result is the low part of limb i and the high part of limb i - 1
low, high = {}, {}
for a, s in node.items():
    if s[:2] == ('op', 'sub') and s[3] == H and node.get(s[2], '0')[0] == 'cat': low[a] = node[s[2]][1][0][0]
    if s[:2] == ('op', 'sar') and s[3] == ('c', 29): high[a] = node[s[2]][2]
def twice(a):
    s = node.get(a, '0')
    return s[1][1][0] if s[0] == 'cat' and [x[1:] for x in s[1]] == [(0, 1), (0, 63)] else s[2] if s[:2] == ('op', 'add') and s[2] == s[3] else None
sums = {}
for a, s in node.items():
    if s[:2] == ('op', 'add'):
        for x, y in (s[2:4], s[3:1:-1]):
            if x in low and (y in high or twice(y) in high): sums.setdefault(low[x], []).append((a, high.get(y) or high[twice(y)], y not in high))
def chains(u, n):      # from limb n down
    if n == 0: return [[(u, a, v)] for a, v, t in sums.get(u, []) if t]
    return [c + [(u, a, v)] for a, v, t in sums.get(u, []) if not t for c in chains(v, n - 1)]
arg = lambda u: next(x for x in node[u][2:4] if x != H)
found = [c for u in {v for l in sums.values() for a, v, t in l if t} for c in chains(u, 17) if c[0][2] == u]
found = sorted(([arg(u) for u, a, v in c], [a for u, a, v in c]) for c in found)
point, found = found[:3], found[3:]
point.sort(key=lambda c: node[c[0][0]][1][0][0])
parts, grafts = {}, []
parts['limbs'] = core.cut('limbs', [('n', i) for i in range(9, 36)], [a for c in point for a in c[1]])[0]
kinds = {}
for ins, outs in found:
    k = kinds.setdefault(any(node[x][0] == 'cat' for x in node[outs[0]][2:4] if x not in low), 'carry%d' % len(kinds))
    if k not in parts: assert len(set(ins)) == 18; parts[k] = core.cut(k, ins, outs)[0]
    grafts.append((k, ins, outs))
print(len(found), 'carries;', sum(s[:2] == ('op', 'sar') and s[3] == ('c', 29) for s in core.body), 'shifts')
# digits
first = core.first[apps('qmul')[0][0]]; K = [a for a, s in node.items() if a[1] < first and s[:2] == ('op', 'mux')][:9]
K.append(next(a for a, s in node.items() if s[:2] == ('op', 'add') and ('c', 128) in s))
place = lambda x: 64 * K.index(x[0]) + x[1] if K.index(x[0]) < 9 else 513 + x[1]
digit = {place(s[1][0]): a for a, s in node.items() if s[0] == 'cat' and s[1][0][0] in K and sum(x[2] for x in s[1]) == 5}
ms = [digit[p] for p in range(1, 520, 5)]; up27 = [back[('cat', ((Z, 0, 27),) + node[m][1])] for m in ms]
flip, odd = back[('cat', ((('n', 8), 8, 1),))], back[('cat', ((K[0], 0, 1),))]; kin = [('n', i) for i in range(9)]
parts['scalar'] = core.cut('scalar', kin, [flip, odd] + ms + kin)[0]
def leaves(outs, stop):
    seen, res, st = set(), [], list(outs)
    while st:
        a = st.pop()
        if a[0] == 'c' or a in seen: continue
        seen.add(a); s = core.body[core.pos[a[1]]]
        if a in stop or s[0] == 'app' and s[1] != S['lmul'].id: res.append(a)
        elif a[1] >= core.nin: st += [x for x in wordfn.uses(s) if x[0] == 'c' or x[1] >= core.nin]
    return sorted(res)
fi = leaves(core.outs, [flip, odd]); fi = [flip, odd] + [a for a in fi if a not in (flip, odd)]; parts['fin'] = core.cut('fin', fi, core.outs)[0]
base = len(T)
open(B + 'parts.fn', 'w').write(''.join('extern %d x%d\n' % (i, i) for i in range(base)) + ''.join(f.text(base + i) for i, f in enumerate(parts.values())))
subprocess.run(['absx', B + 'parts.fn', B + 'h'] + ['%s@0*%d@0*%d' % (n, f.nin, len(f.outs)) for n, f in parts.items()], check=True)
h = open(B + 'h.fn').read(); open(B + 'p.fn', 'w').write(open(B + 'a.fn').read() + h[h.index('extern %d ' % base):])
g = {w[0]: int(w[2]) for w in map(str.split, open(B + 'h.split'))}; n = lambda l: [a[1] for a in l]
rows = [[g['scalar'], g['limbs'], g['fin']], n([flip, odd]), n(ms), n(up27), n(a for c in point for a in c[1]), n(fi)] + \
    [[g[k]] + n(i) + n(o) for k, i, o in sorted(grafts, key=lambda e: max(n(e[1])))]
open(B + 'carve', 'w').write(''.join(' '.join(map(str, l)) + '\n' for l in rows))
def run(name, fn, i, o, **k):
    r = stagex(B + 'p.fn', [spec(name, fn, i, o, **k)], B + 'c', [name]); print(r[:1800], flush=True)
    assert 'NOT PROVED' not in r and 'PROVED (' in r
    return outranges(B + 'c/%s.spec' % name)
wide = lambda R: (hex(min(a for a, b in R.values())), hex(max(b for a, b in R.values())))
i, o = Side(), Side()
for b in (0, 9, 18): i.rng(range(b, b + 8), 0, 2**58 - 1); i.rng([b + 8], 0, 2**57 - 1); i.elems.append([(b + t, 2**(58 * t)) for t in range(9)])
o.elems = [el(range(b, b + 18)) for b in (0, 18, 36)]
print(wide(run('limbs', 'limbs', i, o, lines=[], outs=[0, 1, 2])))
for k in kinds.values():
    i, o = Side(), Side(); i.rng(range(18), -2**31 + 2**28, 2**31 - 2**28 - 1); i.elems = [el(range(18))]; o.elems = [el(range(18))]
    print(wide(run(k, k, i, o, lines=[], outs=[0])))
quad = lambda s, side, r, l: [dword(s, side, r, 32 * (t % 9) + 8 * l + 4 * (t // 9)) for t in range(18)]
for name, ins, text in (('qmul', (('rsi', U), ('rdx', U)), '* v%d v%d'), ('qsqr', (('rsi', U),), 'sq v%d'), ('words0', (('rsi', 2 * U), ('rdx', 2 * U)), '- v%d v%d'), ('words1', (('rsi', U), ('rdx', U)), '* 2 - v%d v%d')):
    s, i, o = S[name], Side(), Side()
    for r, b in ins:
        for l in range(4): idx = quad(s, 'in', r, l); i.rng(idx, -b, b); i.elems.append(el(idx))
    for l in range(4): o.elems.append(el(quad(s, 'out', 'rdi', l)) if name[0] == 'q' else list(zip([word(s, 'out', 'rdi', 160 * l + (64 if k == 8 else 32 * (k % 2) + 8 * (k // 2))) for k in range(9)], W58)))
    print(wide(run(name, name, i, o, lines=[text % (l, l + 4)[:len(ins)] for l in range(4)], outs=[len(i.elems) + l for l in range(4)])), hex(ENTRY))
# the result
src = [(core.body[core.pos[a[1]]][1], a[1] - core.first[core.pos[a[1]]]) for a in fi]
names = []; i, o = Side(), Side(); i.rng([0, 1], 0, 1); i.elems = [[(0, 1)], [(1, 1)]]
for m in ('start', 'add', 'tail'):
    R = outranges(B + 'c/%s.spec' % m); t = open(B + 'c/%s.spec' % m).read().splitlines()
    terms = lambda l: [tuple(map(pnum, x.split('*'))) for x in l]
    for e in [terms(l.split()[2:]) for l in t if l.startswith('out elem')]:
        if all((S[m].id, j) in src for j, w in e):
            i.elems.append([(src.index((S[m].id, j)), w) for j, w in e]); names.append(m)
    for e in [terms(l.split()[5:]) for l in t if l.startswith('out sum')]:
        if all((S[m].id, j) in src for j, w in e): i.tie(*[(src.index((S[m].id, j)), w) for j, w in e])
    i.dvds += [(src.index((S[m].id, j)), int(l.split()[2])) for l in t if l.startswith('out dvd') for j in [int(l.split()[4][1:])] if (S[m].id, j) in src]
    for x, (q, j) in enumerate(src):
        if q == S[m].id and j in R: i.rng([x], *R[j])
for b in (0, 9, 18): o.elems.append([(b + t, 2**(58 * t)) for t in range(9)])
f = parts['fin']; x0 = core.nodes(inp(random.Random(4)), T); x0 = [x0[a[1]] for a in fi]
def at_(fl, od):
    x = [fl, od] + x0[2:]; y = f.run(x, T); val = lambda e, z: sum(w * z[j] for j, w in e) % P
    return [val(e, x) for e in i.elems], [val(e, y) for e in o.elems]
(a, y1), (_, y0) = at_(0, 1), at_(0, 0)
F = 2 + names.index('start'); inv = pow(a[F], -1, P); m = len(i.elems)
pick = lambda t, c=1: '+ v%d * v1 - v%d v%d' % (a.index(y0[t] * c % P), a.index(y1[t] * c % P), a.index(y0[t] * c % P))
lines = ['v%d' % F, pick(2, inv), '* v%d v%d' % (m, m + 1), pick(0), pick(1), '- v%d * 2 * v0 v%d' % (m + 4, m + 4)]
use = [x[:-5] for x in sorted(os.listdir(B + 'c')) if re.fullmatch(r'lmul\d+.spec', x)]
r = stagex(B + 'p.fn', [open(B + 'c/%s.spec' % x).read() for x in use] + [spec('fin', 'fin', i, o, use=use, lines=lines, outs=[m + 3, m + 5, m + 2])], B + 'c', ['fin']); print(r[:1500]); assert 'fin: PROVED' in r
# the scalar: K + 2^520 = k + f (n - 2 k) + 2^520 as integers, f the bit 520 of k
i, o = Side(), Side(); k = [(t, 2**(64 * t)) for t in range(9)]
i.sums.append((k, 0, N - 1)); i.elems = [k]; i.rng([8], 0, 511)
o.rng([0, 1], 0, 1); o.rng(range(2, 106), 0, 31)
kk = [(106 + t, 2**(64 * t)) for t in range(9)]
o.elems = [kk]; o.sums.append((kk + [(0, -2**520)], 0, 2**520 - 1))
sm = lambda e: ''.join('+ * %s v%d ' % (num(w), j) for j, w in e[:-1]) + '* %s v%d' % (num(e[-1][1]), e[-1][0])
rel = 'out rel 0 0 : - %s + %s + %s * v0 - %s * 2 %s\n' % (sm([(1, 1)] + [(2 + j, 2**(5 * j + 1)) for j in range(104)]), num(2**520), sm(kk), num(N), sm(kk))
t = spec('scalar', 'scalar', i, o, [], [0]).replace(' p521', ' 0').replace('outs', rel + 'outs')
r = stagex(B + 'p.fn', [t], B + 'c', ['scalar']); print(r[:1500]); assert 'PROVED (' in r
