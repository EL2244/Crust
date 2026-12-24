import sys, re, collections as C
o = sys.argv[1]; rd = lambda f: open(o + '/' + f).read().splitlines() if __import__('os').path.exists(o + '/' + f) else []
print(' '.join(l.split(':')[-1].strip() for l in rd('cpu.txt')[:5]))
F = C.defaultdict(lambda: [0] * 8 + [0])
for l in rd('each.txt'):
    if l.startswith('FORM'):
        w = l[5:].split('\t'); f = F[w[0]]
        for i in range(8): f[i] += int(w[1 + i])
        f[8] |= int(w[9], 16)
t = [sum(f[i] for f in F.values()) for i in range(8)]
print('each: forms %d instructions %d states %d both fault %d model stricter %d masked beyond page %d DIFFERENCES %d absent %d no meaning %d; parts ended %d' % (len(F), *t, sum(l.startswith('END') for l in rd('each.txt'))))
for k, f in F.items():
    if f[3] or f[5] or f[8] & ~0x300: print('  note', k, f[:8], hex(f[8]))
for m in 'text', 'micro':
    if not rd(m + '.txt'): continue
    e = [list(map(int, re.findall(r'\d+', l))) for l in rd(m + '.txt') if l.startswith('END')]
    info = sum('=> info' in l for l in rd(m + '.txt'))
    print('%s controls: made %d caught %d unread %d (parts %d; info lines among the missed %d)' % (m, *map(sum, zip(*e)), len(e), info))
for m, k in ('whole', 'UNIT'), ('native', 'UNIT'), ('seeded', 'SEEDED'), ('real', 'REAL'):
    U = C.defaultdict(lambda: [0] * 4)
    for l in rd(m + '.txt'):
        if l.startswith(k):
            w = l.split()
            for i, x in enumerate(w[2:]): U[w[1]][i] += int(x)
    hits = [max(c) for c in zip(*[eval(l[5:]) for l in rd(m + '.txt') if l.startswith('HITS')])]
    print(m, 'total', [sum(u[i] for u in U.values()) for i in range(4)], 'reached', sum(h > 0 for h in hits), dict(U))
print(*[l for f in ('sweep.txt', 'real.txt') for l in rd(f) if re.match('SWEEP|ENTRY|program|==|ptrace|child|uncaught', l)], sep='\n')
print('tagged differences', sum(int(l.split('\t')[6]) for l in rd('tagged.txt') if l.startswith('FORM')))
d = [l for f in ('each', 'text', 'micro', 'whole', 'native', 'real') for l in rd(f + '.txt') if l.startswith('DIFF')]
print('DIFF lines', len(d), *d[:12], sep='\n')
