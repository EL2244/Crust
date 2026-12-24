#!/usr/bin/env python3
"""lean_rows.py: writes the Lean rows of the parameter sets, Certificates/RowGroupOne.lean to RowGroupFour.lean and
AppendixRows.lean in lean/short-proofs/projected-quotient-testing, from layers.json.

It evaluates the checker of KernelChecker.lean in logarithms and picks the free parameters (r, eps', eps'', the cuts m0, m1
and the sizes J1, J2). Nothing here is trusted: Lean's kernel evaluates the checker on what is written."""
import json, collections, os
from math import log2, lgamma, log, floor, inf
from multiprocessing import Pool
os.chdir(os.path.dirname(os.path.abspath(__file__)))
LEAN = '../../../lean/short-proofs/projected-quotient-testing/Certificates/'
lf = lambda a: lgamma(a + 1) / log(2)
def lC(a, b):
    b = min(b, a - b); return sum(log2(a - i) for i in range(b)) - lf(b)
def ls(*v):
    m = max(v); return m if m == -inf else m + log2(sum(2.0**(t - m) for t in v))
bits = lambda t: log2(t[0]) + t[1]
dy = lambda b: (int(2.0**(b - floor(b) + 24)), 24 - floor(b))        # m / 2^e just below 2^b
def row(x):
    n, d, L, s, A, c, l, wp, kind = x['n'], x['k'] - 1, x['L'], x['s'], x['A'], x['c'], x['l'], x['wp'], x['kind']
    N = A - d - 1; h = L * s // 2; wb = -log2(1 - n / 2.0**(L * s)); q1 = -log2(1 - 2.0**-L); dF = lambda m: lf(N) - lf(N - m); B0 = lC(n, d + 1) - lC(A, d + 1)
    t1, tg = bits(x['t1']), bits(x['tg']); last = wb - L * s * min(x['r0'] + 1, x['cp']); cnt = collections.Counter(x['lA'])
    ltot = ls(*x['lA']); a0 = log2(2**128 - 2**65)
    def col(db, t):          # t = log2 of the extra term
        if kind == 'strata': return l * (ls(log2(db) if db else -inf, t + ltot) - log2(l)) - sum(x['lA'])
        return sum(ls(log2(db + c * i) - a0 if db + c * i else -inf, t) for i in range(l))
    r0 = next(r for r in range(1, N + 1) if lC(n, d + r + 1) - lC(A - r - 1, d) - L * s * (r + 1) < tg - .2)
    for r in range(r0, min(r0 + 3, N + 1)):
        left = log2(2.0**tg * (1 - 1e-6) - 2.0**(lC(n, d + r + 1) - lC(A - r - 1, d) - L * s * (r + 1)) - 2.0**last)
        nu = min(r, A - d - 2); bin_ = lambda v, J: lC(n, d + J) - lC(A - v - 2, A - d - J)
        f = lambda m: m * (log2(n) - h) - dF(m)
        far = ls(f(min(2 * r, N)), L * (2 - s) * r + N * (log2(n) - L) - dF(N) if N < 2 * r else -inf)
        tail = lambda m: -inf if 2 * r < m else 2 * log2(r + 1) + q1 + wb + ls(f(m) if m <= N else -inf, far)
        for share in (.995, .9, .5, .1):
            e1, e2 = dy(left + log2(share)), dy(left + log2(1 - share)); b1, b2 = (log2(e[0]) - e[1] for e in (e1, e2))
            cap = wb if s == 1 else b1; om = (0 if s == 1 else wb - b1) - L * s * c; de = log2(wp - 1) - L * c if wp > 1 else -L * c
            s1 = lambda v, y: 2 * (L * (v + 1) - log2(2**L - 1)) + y
            if kind == 'long': cl = lambda db: ls(log2(d + 2 * r) - L * c, de); sp = lambda J, v: s1(v, de)
            elif kind == 'strata': cl = lambda db: col(db, ls(de, om)); sp = lambda J, v: s1(v, col(J - 2, de))
            else:
                ka = 2 * c * c - 2 * c; cl = lambda db: col(db, ls(de, om))
                sp = lambda J, v: log2((l + 1) * (v + 2)) + (l + 2) * q1 + L * max(v, 3 * v + ka + 1 - J) + col(J, log2(wp) - L * c)
            term = lambda J, v: sp(J, v) - b2 - L * s * v + bin_(v, J)
            Js = lambda v: [v + 2] if kind != 'iid' else sorted({max(v + 2, min(2 * v + ka + 1, A - d - i)) for i in range(4)})
            J1 = min(Js(nu), key=lambda J: term(J, nu)); J2 = min(Js(nu - 1), key=lambda J: term(J, nu - 1))
            split = ls(term(J1, nu), log2(nu) + term(J2, nu - 1))
            for m0 in range(1, 25):
                cell = lambda i, u: 2 * i * log2(n) + u * log2(A) - dF(2 * i + u) + min(cap, wb + u * log2(n) - lf(u) - L * s * (i + u))
                La = B0 + ls(*(cell(i, u) for i in range(m0) for u in range(m0 - 2 * i)), tail(m0))
                pair = lambda m1: ls(2 * La + cl(d + m1 - 1), 1 + La + B0 + tail(m1) + cl(d + 2 * r)) - 2 * b1
                m1 = min([2 * r + 1] + [m for m in range(2, 40, 2) if m <= N], key=lambda m: round(pair(m), 1))
                if ls(pair(m1), split, 1 - L * (c - c // 2) if kind == 'long' else -inf) < t1 - 1e-3:
                    pw = lambda t: '(%d,%d)' % (t[0], -t[1])
                    law = ('.long %d' % max(wp - 1, 1) if kind == 'long' else '.one %d %d (2^128-2^65)' % (l, wp) if kind == 'iid' else
                           '.classes %d %d (%s) (2^%d)' % (l, wp, '+'.join('%d*2^%d' % (v, t) for t, v in sorted(cnt.items())), sum(x['lA'])))
                    st = collections.Counter(x['st'])
                    pts = ('.distinct %d %d' % (x['st'][0], x['q']) if x['qk'] == 'distinct' else '.independent %d %d' % (x['st'][0], x['q']) if x['qk'] == 'iid' else
                           '.strata [%s]' % ','.join('(%d,%d)' % t for t in sorted(st.items())))
                    return '⟨%d,%d,%d,%d,%d,%d,%d,%d,%d,%s,%s,%s,%s,%s,(%d,%d),(%d,%d),%d,%d,%d,%d⟩' % (n, d, L, s, A, c, x['r0'], x['cp'], r, law, pts, pw(x['t1']), pw(x['tg']), pw(x['tq']), *e1, *e2, m0, m1, J1, J2)
    raise ValueError('no parameters for %s' % x)
def write(file, name, rows, doc=''):
    t = 'import ProjectedQuotients.KernelChecker\n/-! Written by code/short-proofs/projected-quotient-testing/lean_rows.py. -/\nset_option maxRecDepth 100000\nnamespace ProjQuotientTest\n'
    ch = [rows[i:i + 8] for i in range(0, len(rows), 8)]
    for i, v in enumerate(ch): t += 'def %s_%d : List Row := [\n  %s]\ntheorem %s_%d_ok : %s_%d.all Row.check := by decide +kernel\n' % (name, i, ',\n  '.join(v), name, i, name, i)
    t += doc + 'def %s : List Row := %s\n' % (name, ' ++ '.join('%s_%d' % (name, i) for i in range(len(ch))))
    t += 'theorem %s_ok : %s.all Row.check := by\n  simp only [%s, List.all_append, Bool.and_self, %s]\nend ProjQuotientTest\n' % (name, name, name, ', '.join('%s_%d_ok' % (name, i) for i in range(len(ch))))
    open(LEAN + file, 'w').write(t)
if __name__ == '__main__':
    R = json.load(open('layers.json'))
    # Appendix A: (k, A, w') and the bits at the sample
    T = [dict(next(x for x in R if (x['k'], x['A'], x['wp']) == key), t1=[1, -b]) for key, b in (((624, 904, 0), 121), ((233, 326, 114), 140), ((448, 609, 46), 162), ((1165, 2582, 44), 226))]
    T[0]['tq'] = [1, -112]; T[1]['tq'] = [851700, -136]  # 116.3 bits
    with Pool() as P: S = P.map(row, R + T, 1)
    for g, nm in enumerate(('One', 'Two', 'Three', 'Four'), 1): write('RowGroup%s.lean' % nm, 'group%d' % g, [s for s, x in zip(S, R) if x['grp'] == g])
    write('AppendixRows.lean', 'tableRows', S[len(R):], '/-- The four sets of Appendix A, with the error of the sample at 121, 140, 162 and 226 bits. -/\n')
    print(len(R), 'rows and', len(T), 'rows of Appendix A written')
