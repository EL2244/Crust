#!/usr/bin/env python3
"""lean_rows.py: writes the Lean certificates of the staggered layers, Certificates/StaggeredLayers*.lean,
StaggeredLayerGroup.lean and StaggeredTableRows.lean in lean/short-proofs/projected-quotient-testing, from layers.txt.

It mirrors the checker of StaggeredTermChecker.lean and BoxTreeChecker.lean in integers, picks the free parameters of
Theorem 5, and splits the box of (norm, norm, degree, misses, common points) until the prices of the cells fit the budget.
Nothing here is trusted: Lean's kernel evaluates the checker again on what is written."""
import heapq, os, re, sys
from math import ceil, log2
from multiprocessing import Pool
os.chdir(os.path.dirname(os.path.abspath(__file__)))
LEAN = '../../../lean/short-proofs/projected-quotient-testing/'
FT = int(re.search(r'def FT : ℕ := (0x[0-9a-f]+)', open(LEAN + 'ProjectedQuotients/ExponentBounds.lean').read())[1], 16)
F = [(FT >> 32 * x) % 2**32 for x in range(2101)]        # 65536 log2 x!, rounded down
B, Z = 65536, 240 * 65536
sub = lambda a, b: max(a - b, 0)                          # subtraction in the naturals
up = lambda a: (B + a % B) << (a // B)
fin = lambda S, b: S**10 << b <= 1 << 2560
def least(ok, lo, hi):
    while lo < hi:
        m = (lo + hi) // 2
        if ok(m): hi = m
        else: lo = m + 1
    return lo

class Row:
    def __init__(x, n, k, L, A, e, ep, cp, b1, b2, b3):
        x.n, x.d, x.L, x.A, x.e, x.ep, x.cp, x.b = n, k - 1, L, A, e, ep, cp, (b1, b2, b3)
        x.l = B * L; x.N = (n**B - 1).bit_length(); x.V = A - x.d
    sl = lambda x, u: sub(x.N, x.l) if u == 0 else 0
    w1 = lambda x, i, u: up(sub(x.N * u + x.sl(u) + Z, F[u] + x.l * (i + u)))
    w = lambda x, i, u: sub(F[u] + x.l * (i + u), x.N * u + x.sl(u) + B * x.x1)
    bp = lambda x, v: x.N * (x.d + v) + F[x.d] + F[sub(x.A, v + x.d)]
    bn = lambda x, v: F[x.d + v] + F[sub(x.A, v)]
    def high(x): return [(i, u) for i in range(x.r + 1) for u in range(x.r + 1 - i) if not (i <= x.I and u <= x.U and 2 * i + u < x.V)]
    def cC(x):
        s = 0
        for i, u in x.high():
            j = sub(x.d + 1 + 2 * i, x.e)
            s += up(sub(x.N * (u + j) + F[sub(x.A, u + j)] + B * x.x1 + Z, F[u] + x.l * 2 * (i + u) + F[x.A - u]))
        return s
    def mx(x):
        m = min(x.I + 1, sub(x.V, x.U) // 2)
        return sum(x.w1(m if u <= x.U else 0, u) for u in range(x.r + 1)), x.w1(m, 0) + x.w1(0, x.U + 1)
    first = lambda x: up(sub(x.bp(x.r + 1) + B * x.x1 + Z, x.bn(x.r + 1) + x.l * 2 * (x.r + 1)))
    lost = lambda x: up(sub(x.N * x.A + B * x.x1 + Z, F[x.A] + x.l * (x.r2 + x.V)))
    sa = lambda x: up(sub(Z, x.l * x.e)) + x.w1(0, x.r1) + x.w1(0, x.n0) + x.mx()[0] + 5 * up(Z - B * x.x2) + x.first() + x.lost() + x.cC()
    sb = lambda x: 3 * up(Z - B * x.x1) + x.mx()[1] + up(sub(Z, x.l * x.cp))
    def caps(x):
        x.cA = max([sub(x.bp(v + 2), x.bn(v + 2)) for v in range(x.r1)] + [0])
        x.cB = max(sub(2 * x.bp(v + 2), 2 * x.bn(v + 2) + x.l * v) for v in range(x.r + 1))
        t = []
        for i, u in x.high():
            j = min(2 * i + 1, sub(x.V, u))
            t.append(x.l * sub(sub(2 * i + 2, j), 1) + x.N * (x.d + j + u) + F[sub(x.A, u + x.d + j)] + B * 41 - F[x.A - u] - F[u] - x.l * 2 * (i + u))
        m = max(max(t) - 40 * B, 0); x.cC_ = least(lambda c: sum(up(sub(a, c)) for a in t) <= 2**56, m, m + 20 * B)
        x.cD = min([x.l * (v + x.V) - B - x.l * sub(sub(2 * v + 2, x.V), 1) for v in range(x.n0, x.r2)] + [x.l * (x.r2 + x.V)])
    def s1(x):
        y = x.x1 + x.x2; g = max(x.r2 - x.n0, 1).bit_length() - 1
        return (up(sub(B * (y + 12) + x.cA + Z, x.l * x.e)) + up(sub(B * (2 * y + 38) + x.cB + Z, 2 * x.l * x.e)) +
                up(sub(B * (3 * y + 14) + 3 * x.cC_ + Z, 2 * x.l * x.e)) +
                up(sub(B * (2 * (y + g) + 16) + 2 * x.N * x.A + Z, x.l * x.e + 2 * (F[x.A] + x.cD))) + up(sub(B + x.l * (x.e // 2) + Z, x.l * x.e)))
    def table(x):
        x.M = [0]
        for i in range(x.I + 1):
            c = x.d + 1 + 2 * i
            t = [x.M[i] + 40 * B] + [x.N * c + F[x.A - u - c] + 40 * B - x.w(i, u) - F[x.A - u] for u in range(x.U + 1) if c + u <= x.A]
            m = max(max(t) - 40 * B, 0); x.M.append(least(lambda a: sum(up(sub(s, a)) for s in t) <= 2**56, m, m + 20 * B))
    def choose(x):
        """Cutoffs as small as the budgets allow, each term at most 1/32 of its round's error; then the smallest box of low types."""
        T1, T2, T3 = (int(2**(256 - b / 10)) for b in x.b)
        x.x2 = ceil(x.b[1] / 10 + 2.9)
        x.x1 = next(a for a in range(60, 200) if 3 * up(Z - B * a) + up(sub(Z, x.l * x.cp)) <= T3 - T3 // 64)
        x.r = 0
        while x.first() > T2 // 32: x.r += 1
        x.n0 = min(x.r + 1, sub(x.V, x.ep)); x.r1 = next(a for a in range(x.r + 2) if x.w1(0, a) <= T2 // 32)
        x.r2 = x.n0
        while x.lost() > T2 // 32: x.r2 += 1
        assert x.r2 <= x.r + 1
        def good(I, U):
            x.I, x.U = I, U
            if not (fin(x.sa(), x.b[1]) and fin(x.sb(), x.b[2])): return False
            x.caps(); return x.s1() <= T1 // 4
        top = min((x.V - 1) // 2, x.r); best = None
        for U in range(x.r1 - 2, x.r, 3):
            hi = min(top, x.r - U)
            if best and U > best[1] + 12: break
            if hi >= 0 and good(hi, U):
                I = least(lambda i: good(i, U), 0, hi)
                if not best or I < best[0] - 1: best = (I, U)
        assert best and good(*best), 'no box of low types'
        x.table(); x.budget = T1 - x.s1() - 1
    def fix(x, r, r1, r2, I, U, x1, x2):
        """Given parameters, as in the tables of section S5."""
        x.r, x.r1, x.r2, x.I, x.U, x.x1, x.x2 = r, r1, r2, I, U, x1, x2; x.n0 = min(r + 1, sub(x.V, x.ep))
        assert fin(x.sa(), x.b[1]) and fin(x.sb(), x.b[2])
        x.caps(); x.table(); x.budget = int(2**(256 - x.b[0] / 10)) - x.s1() - 1; assert x.budget > 0
    def leaf(x, b):
        """The cheapest leaf for a box, as (log2 price, letter, count, exponent)."""
        i0, i1, h0, h1, t0, t1, u0, u1, y0, y1 = b; d, A, l, e, M, N = x.d, x.A, x.l, x.e, x.M, x.N
        if i1 < h0 or t1 < i0 or d + i1 + h1 < y0 + t0 or A < d + 1 + 2 * h0 + u0: return (-1.0, 'e', 0, 0)
        o = []; J = sub(2 * t1 + 1, i0); c = t1 + 1 - t0
        if J + u1 + y1 <= A:
            p = M[i1 + 1] + N * J + F[A - u1 - y1 - J] - F[A - u1 - y1] - l * (e + min(t1, e)); o.append(('a', c, p))
            if d + 2 * h1 + i0 <= 3 * t0: o.append(('b', c, p + B - x.w(h0, u0)))
        if y0 <= d + 1:
            o.append(('c', c, M[i1 + 1] + M[h1 + 1] + 2 * F[A] + B - N * y0 - F[y0] - 2 * F[A - y0] - l * (e + min(t0, e))))
            if d + 1 + 2 * h1 + u1 <= A:
                o.append(('d', c * (h1 + 1 - h0) * (u1 + 1 - u0), M[i1 + 1] + N * (d + 1 + 2 * h1 - y0) + F[A - u1 - d - 1 - 2 * h1] + F[A] + B -
                          F[y0] - F[A - y0] - F[A - u1 - y0] - x.w(h0, u0) - l * (e + min(t0, e))))
        o = [(log2(c) + 16 + a / B, m, c, a) for m, c, p in o for a in [max(p + B * x.x2 + Z, 0)]]
        return min(o, default=(1e9, '?', 0, 0))
    def tree(x):
        """Split the dearest box, along the side that lowers the dearer half most, until the prices fit."""
        root = (0, x.I, 0, x.I, 0, x.d + 2 * x.I, 0, x.U, 0, x.d + x.I); node = {}; lim = log2(x.budget)
        price = lambda f: f[2] * up(f[3]) if f[0] < 400 else 1 << 400
        f = x.leaf(root); heap = [(-f[0], root, f)]; total = price(f)
        while total > x.budget:
            _, b, f = heapq.heappop(heap); total -= price(f); best = None
            for s in range(5):
                lo, hi = b[2 * s], b[2 * s + 1]
                if lo == hi: continue
                cut = lambda m: (b[:2 * s] + (lo, m) + b[2 * s + 2:], b[:2 * s] + (m + 1, hi) + b[2 * s + 2:])
                ms = {(lo + hi) // 2}
                if s == 2:      # in the degree, cut where a cheap leaf ends
                    a = least(lambda m: x.leaf(cut(m)[0])[0] > lim - 14, lo, hi) - 1; z = least(lambda m: m == hi or x.leaf(cut(m)[1])[0] <= lim - 14, lo, hi)
                    ms |= {m for m in (a, z) if lo <= m < hi}
                for m in ms:
                    p, q = cut(m); fp, fq = x.leaf(p), x.leaf(q); w = sum(max(g[0] - lim + 14, 0) for g in (fp, fq)) + max(fp[0], fq[0]) - 1e-3 * (hi - lo)
                    if not best or w < best[0]: best = (w, s, m, p, q, fp, fq)
            assert best, 'a single cell is too dear'
            _, s, m, p, q, fp, fq = best; node[b] = (s, m, p, q)
            for c, g in ((p, fp), (q, fq)): heapq.heappush(heap, (-g[0], c, g)); total += price(g)
        leaves = {b: f[1] for _, b, f in heap}
        def show(b, defs):
            if b in leaves: return leaves[b]
            s, m, p, q = node[b]; t = '(%s %d %s %s)' % ('ihtuy'[s], m, show(p, defs), show(q, defs))
            if len(t) > 600: defs.append(t); return '@%d' % len(defs)
            return t
        defs = []; t = show(root, defs); return defs, t
def lean(a):
    name, x, given = a; x.fix(*given) if given else x.choose(); defs, t = x.tree(); nm = lambda s: s.replace('@', name + '_')
    s = 'def %s : RowStaggered := ⟨%s⟩\nnamespace StaggerCheckTables\nopen Tr\n' % (name, ', '.join(map(str, (x.n, x.d, x.L, x.A, x.e, x.ep, x.cp, x.r, x.r1, x.r2, x.I, x.U, x.x1, x.x2, *x.b))))
    s += 'def %s_h : Hint := ⟨%d, %d, %s, %d, %d, %d, %d⟩\n' % (name, x.N, x.l, hex(sum(m << 32 * i for i, m in enumerate(x.M))), x.cA, x.cB, x.cC_, x.cD)
    s += ''.join('noncomputable def %s_%d : Tr := %s\n' % (name, i + 1, nm(d)) for i, d in enumerate(defs)) + 'noncomputable def %s_t : Tr := %s\nend StaggerCheckTables\n' % (name, nm(t))
    return s + 'theorem {0}_holds : {0}.Holds := StaggerCheckTables.sound (h := StaggerCheckTables.{0}_h) (tr := StaggerCheckTables.{0}_t)\n'.format(name) + '  (by decide +kernel)' * 6 + '\n'
HEAD = 'import ProjectedQuotients.BoxTreeChecker\n/-! Written by code/short-proofs/projected-quotient-staggered/lean_rows.py. -/\nnamespace ProjQuotientTest\n'
# Section S5: n, k, log Q, A, e, e', c'; r, rho_1, rho_2, I, U, bits of eps', eps''; the three errors in tenths of a bit
TABLE = [(1 << 23, 450, 23, 708, 348, 75, 5, 219, 33, 212, 91, 59, 115, 119, 1704, 1166, 1129),
         (1 << 23, 390, 24, 609, 289, 65, 5, 183, 27, 176, 84, 56, 118, 119, 1375, 1165, 1162),
         (1 << 24, 240, 24, 395, 221, 60, 5, 133, 33, 131, 46, 36, 118, 119, 2150, 1165, 1162)]
if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    T = [l.split() for l in open('layers.txt')]
    R = [('lay' + p[0], Row(*map(int, p[1:8]), *(ceil(10 * float(b)) for b in p[11:14])), None) for p in T]
    R += [('stag%d' % i, Row(*v[:7], *v[14:]), v[7:14]) for i, v in enumerate(TABLE, 1)]
    with Pool() as P: S = P.map(lean, R, 1)
    S, table = S[:len(T)], S[len(T):]
    open(LEAN + 'Certificates/StaggeredTableRows.lean', 'w').write(HEAD + ''.join(table) + 'end ProjQuotientTest\n')
    files = [S[i:i + 6] for i in range(0, len(S), 6)]
    assert 0 < len(files) <= 26
    for c, f in zip('ABCDEFGHIJKLMNOPQRSTUVWXYZ', files):
        open(LEAN + 'Certificates/StaggeredLayers%s.lean' % c, 'w').write(HEAD + ''.join(f) + 'end ProjQuotientTest\n')
    g = ''.join('import Certificates.StaggeredLayers%s\n' % c for c, f in zip('ABCDEFGHIJKLMNOPQRSTUVWXYZ', files))
    g += '/-! Written by code/short-proofs/projected-quotient-staggered/lean_rows.py. -/\nnamespace ProjQuotientTest\n/-- A layer, then `q, t, λ`: `q` distinct points, grinding `t / 2^64`, target `λ` bits. -/\n'
    g += 'def group5 : List (RowStaggered × ℕ × ℕ × ℕ) := [\n' + ',\n'.join('  (lay%s, %s, %s, %s)' % (p[0], *p[14:17]) for p in T) + ']\n'
    g += 'theorem group5_ok : ∀ ρ ∈ group5, ρ.1.Holds :=\n' + ''.join('  List.forall_mem_cons.2 ⟨lay%s_holds,\n' % p[0] for p in T) + '  List.forall_mem_nil _' + '⟩' * len(T) + '\nend ProjQuotientTest\n'
    open(LEAN + 'Certificates/StaggeredLayerGroup.lean', 'w').write(g)
    print(len(T), 'layers written;', sum(map(len, S)), 'bytes')
