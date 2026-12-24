#!/usr/bin/env python3
# closure.py M S [CHECK ..] : symbolic closure of the step relations (lists, promises). Free hashes, numbers mod M, files 0..M-2 on chain, terms up to size S.
# closure of dv registers; derivability of sg leaves decided backwards; win = a false un at an anchor of the chain.
# sg = a fact S, un = a fact U. Each output line drops the named checks, written RULE.CHECK. The rules are: hv = Serve; up = Join, mg = its merge;
# dv = an advance of Derive, fr = its load at lo = t, lu = its load from a U leaf, fo = its fold.
# The line SUF drops nothing. It adds a fold that the circuits do not have, which keeps the upper half's lo whenever A.x <= B.lo.
import sys, itertools
from functools import lru_cache
def run(M, S, dl, s):
    on = lambda c: c not in dl
    R = range(M); tru = lambda lo, te: not lo <= s < te
    W = [('n', f) for f in R] + [('j',)]
    def size(L): return 0 if L[0] == 'a' else 1 + size(L[1]) if L[0] == 'D' else 1 + size(L[1][2]) + size(L[2][2])
    @lru_cache(None)
    def der(l, t, L):
        if not on('up.anc') and L[0] != 'a': return True         # side anchors prove any sg
        if L[0] == 'D':
            h, n = L, 0
            while h[0] == 'D' and t - n - 1 >= 0 and not (h[2] == ('n', s) and t - n - 1 == s):
                h = h[1]; n += 1; lo = t - n
                if l == lo or not on('hv.l'): return True
                if der(l, lo, h): return True
                if not on('hv.in') and l <= lo: return True   # in untied: any junk list from l
                if not on('hv.lo') and any(der(l, m, h) for m in R): return True
                if not on('hv.l2') and any(der(m, lo, h) for m in R): return True
        if L[0] == 'P':
            (a, m, L1), (m2, b, L2) = L[1], L[2]
            if (a == l or not on('mg.lo')) and (b == t or not on('mg.te')) and (m2 <= m or not on('mg.le')) and (not on('mg.u') or der(a, m, L1)) and (not on('mg.v') or der(m2, b, L2)): return True
        return False
    free = [('a',)]; lay = free
    for _ in range(S - 1): lay = [('D', h, w) for h in lay for w in W]; free = free + lay
    sm = [h for h in free if size(h) <= 1]
    free += [('P', (a, m, x), (m2, b, y)) for a in R for m in R for m2 in R for b in R for x in sm[-1:] for y in sm[-1:] if a < m and m2 < b] if S > 3 else []
    B = set(); q = []
    def add(r):
        if r not in B and size(r[3]) <= S: B.add(r); q.append(r)
    for L in free:
        for lo, x, t in itertools.product(R, R, R):
            if (lo == t or not on('fr.lo')) and (x <= t or not on('fr.x')): add((lo, x, t, L))
            if tru(lo, t) and lo < t and (x <= t or not on('lu.x')): add((lo, x, t, L))
    small = []
    while q:
        r = q.pop(); lo, x, t, L = r
        if not tru(lo, t) and der(x, t, L): return ('WIN', r)
        for j in ([t] if on('dv.j') else R):
            for t2 in ([(t + 1) % M] if on('dv.t') else R): add((lo, x, t2, ('D', L, ('n', j))))
        if not on('dv.ka'): add((lo, x, (t + 1) % M, ('D', L, ('j',))))
        if size(L) <= S - 2:
            small.append(r)
            for y in small:
                if size(L) + size(y[3]) < S:
                    for a, b in ((r, y), (y, r)):
                        N = ('P', (a[1], a[2], a[3]), (b[1], b[2], b[3]))
                        if b[0] <= a[2] or not on('fo.le'):
                            for l2 in ([a[0]] if on('fo.lo') else R):
                                for x2 in ([a[1]] if on('fo.x') else R): add((l2, x2, b[2], N))
                        if not on('fo.ka'): add((0, a[1], b[2], N))
                        if a[2] < b[0] and (a[1] <= a[2] or not on('fo.ax')): add((b[0], a[1], b[2], N))
                        if not on('SUF') and a[1] <= b[0]: add((b[0], a[1], b[2], N))
    return ('ok', len(B))
if __name__ == '__main__':
    if len(sys.argv) < 3 or int(sys.argv[1]) < 2: sys.exit('usage: closure.py M S [CHECK ...], with M >= 2')
    M, S = int(sys.argv[1]), int(sys.argv[2])
    from multiprocessing import Pool
    ds = [''] + 'SUF up.anc hv.l hv.in hv.lo hv.l2 mg.lo mg.te mg.le mg.u mg.v fr.lo fr.x lu.x dv.j dv.t dv.ka fo.le fo.lo fo.x fo.ax fo.ka mg.le+fo.le mg.lo+fo.x mg.le+mg.lo+mg.te'.split()
    if sys.argv[3:]: ds = [''] + sys.argv[3:]
    with Pool() as p: r = p.starmap(run, [(M, S, set(d.split('+')), s) for d in ds for s in range(M - 1)])
    for i, d in enumerate(ds):
        x = r[i*(M-1):(i+1)*(M-1)]; w = [y for y in x if y[0] == 'WIN']
        print(d or 'none', 'wins', len(w), 'of', M - 1, w[0][1] if w else x[0][1])
