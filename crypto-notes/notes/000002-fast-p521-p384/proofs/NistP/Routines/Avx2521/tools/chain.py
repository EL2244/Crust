"""chain.py WORK: specifications and certificates of the chain.  Not trusted."""
from forms import *
import forms, re
B = sys.argv[1] + '/'
S = load(B + 'o.con', B + 'a.split'); T = wordfn.parse(open(B + 'a.fn').read()); TOP = 'A_2' if 'A_2' in S else 'core'
places = [l.strip().split(' ', 1) for l in open(HERE + '/places.txt')]
at = {n: int(a) for a, n in places}
forms.SLOTS.clear(); forms.SLOTS.update({'s%d' % a: a for n, a in at.items() if not n.endswith(' words')})
old = forms.elements
def elements(s, side, xs):
    forms.WORDS.clear(); res = old(s, side, xs)
    def w(o):
        try: return word(s, side, 'rdi', o)
        except AssertionError: return None
    for n, a in at.items():
        if n.endswith(' words'):
            l = [w(a + 32 * (k % 2) + 8 * (k // 2)) for k in range(8)] + [w(at[n[:-6]] + 64 if n[:-6] in ('Y0', 'ν') else a + 64)]
            if None not in l: res.append(('w%d' % a, list(zip(l, W58)), [(lambda i: lambda x: top(x[i]))(i) for i in l]))
    return res
forms.elements = elements; forms.TIED.add(('start', 's%dp' % at['F']))
def inp(r):
    x, y = multiple(r.randrange(1, N)); k = r.randrange(1, N); z = r.randrange(1, P); x, y = x * z**2 % P, y * z**3 % P
    l = lambda v: [v >> 58 * i & (2**58 - 1) for i in range(9)]
    return [k >> 64 * i & M for i in range(9)] + l(x) + l(y) + l(z) + [r.getrandbits(64) for _ in range(T[S[TOP].id].nin - 36)]
if not os.path.exists(B + 'rec.pk') or os.path.getmtime(B + 'rec.pk') < os.path.getmtime(B + 'a.fn'):
    r = random.Random(1); pickle.dump(record(T, S[TOP].id, [inp(r) for _ in range(8)]), open(B + 'rec.pk', 'wb'))
rec = pickle.load(open(B + 'rec.pk', 'rb'))
UNIT = int(os.environ.get('UNIT', 2**28 + 2**8)); L29 = 2**29 - 1
ENTRY = (3 * L29 + 4 * UNIT) * (2**29 + 1)
entry = lambda s, o: ([word(s, 'in', 'r12', o + (64 if k == 8 else 32 * (k % 2) + 8 * (k // 2))) for k in range(9)], W58, 0, ENTRY)
extra = lambda n: [entry(S[n], o) for o in dict(start=(0, 80, 53 * 160), add=(0, 80), tail=(160, 240)).get(n, ())]
more = lambda n, side: []
def samples(n):
    r = random.Random(2); xs = [x for x, y in rec[S[n].id]]
    if len(xs) >= 60: return xs[-60:]
    a = [a for g, a in sites(T, S[TOP].id, set()) if g == S[n].id][0]
    small = {k for idx, wt, lo, hi in extra(n) for k in idx}
    return [[r.randrange(2**59) if k in small else y[s[2]] if s and s[0] == 'o' and s[1] == S['add'].id else xs[j % len(xs)][k] for k, s in enumerate(a)] for j, (x, y) in enumerate(rec[S['add'].id][:60])]
if __name__ == '__main__':
    ks = Kernels(S, [('lmul', 'lsqr'), ('imul', 'isqr')], B + 'a.fn', B + 'c')
    ks.ids = {f.name: i for i, f in enumerate(T) if f}
    ks.tapes = [f.name for f in T if f and re.fullmatch(r'dsq\d+', f.name)]; ks.start_tapes()
    solve(B + 'a.fn', S, T, S[TOP].id, rec, 'start turn last add resume tail'.split(), extra, more, samples, ks, B + 'c')
