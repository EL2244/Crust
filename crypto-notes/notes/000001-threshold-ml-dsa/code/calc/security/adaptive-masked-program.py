#!/usr/bin/env python3
# Run from code/: python3 calc/security/adaptive-masked-program.py
"""Exact checks of Lemma L3 (a small masked program) and Lemma T (late falls against a test of degree)."""
import hashlib, itertools, math, sys, random
from fractions import Fraction as Fr
from collections import defaultdict
def prf(seed, hist, mod): return int.from_bytes(hashlib.sha256(repr((seed, hist)).encode()).digest()[:8], 'big') % mod

# Lemma L3 at N = 3, f = 1, field F_p, points 1..3, D = 1, D' = 2. R = (a, b, r), M = twin of r.
# Extraction is folded into fresh uniform polynomials (its fibres are uniform by rank), so the check is on openings and shares.
# Program: product opening e = a b + M; linear opening of w = a + (e - r); linear opening of z = a + c b, with c chosen after w.
# One corruption at a time chosen from the view. The game on constants returns (e0, w0, z0).
p = 5; N = 3; pts = [1, 2, 3]
ev = lambda poly, x: sum(c * x ** k for k, c in enumerate(poly)) % p
def when(seed, hist, fallen):
    if fallen is not None: return None
    k = prf(seed, ('f', hist), 2 * N); return k if k < N else None
def real(seed, consts):
    law = defaultdict(Fr); n = len(consts) * p ** 5
    for (a0, b0, r0) in consts:
        for a1, b1, r1, m1, m2 in itertools.product(range(p), repeat=5):
            a, b, r, M = (a0, a1), (b0, b1), (r0, r1), (r0, m1, m2); hist, fallen = (), None
            st = lambda i: (ev(a, pts[i]), ev(b, pts[i]), ev(r, pts[i]), ev(M, pts[i]))
            def maybe():
                nonlocal hist, fallen
                i = when(seed, hist, fallen)
                if i is not None: fallen = i; hist += (('fall', i, st(i)),)
            maybe(); e = tuple((ev(a, x) * ev(b, x) + ev(M, x)) % p for x in pts); hist += (('e', e),); e0 = (a0 * b0 + r0) % p
            maybe(); w = tuple((ev(a, x) + e0 - ev(r, x)) % p for x in pts); hist += (('w', w),)
            maybe(); c = 1 + prf(seed, ('c', w), p - 1); z = tuple((ev(a, x) + c * ev(b, x)) % p for x in pts); hist += (('z', z),)
            maybe(); law[hist] += Fr(1, n)
    return law
def sim(seed, consts, fault=None):
    """Sees only the constants that the game on constants returns, one at a time, by their conditional law."""
    law = defaultdict(Fr)
    def polys(deg, c0, fix):
        return [q for rest in itertools.product(range(p), repeat=deg) for q in [(c0,) + rest] if fix is None or ev(q, pts[fix[0]]) == fix[1]]
    def fall(hist, sent, c, e0, i):
        out = []
        for A, B, Rr in itertools.product(range(p), repeat=3):
            if 'w' in sent and (A + e0 - Rr) % p != sent['w'][i]: continue
            if 'z' in sent and (A + c * B) % p != sent['z'][i] and fault != 'ignore-z': continue
            for Mi in ([(sent['e'][i] - A * B) % p] if 'e' in sent else range(p)): out.append((A, B, Rr, Mi))
        return out
    def rec(stage, hist, fallen, state, sent, cs, c, e0, wt):
        i = when(seed, hist, fallen)
        if i is not None:
            o = fall(hist, sent, c, e0, i)
            for s in o: go(stage, hist + (('fall', i, s),), i, s, sent, cs, c, e0, wt / len(o))
        else: go(stage, hist, fallen, state, sent, cs, c, e0, wt)
    def go(stage, hist, fallen, state, sent, cs, c, e0, wt):
        if stage == 3: law[hist] += wt; return
        if stage == 2: c = 1 + prf(seed, ('c', sent['w']), p - 1)
        f = [lambda k: (k[0] * k[1] + k[2]) % p, lambda k: (k[0] + e0 - k[2]) % p, lambda k: (k[0] + c * k[1]) % p][stage]
        by = defaultdict(list)
        for k in cs: by[f(k)].append(k)
        for x0, sub in by.items():
            fix = None
            if fallen is not None:
                A, B, Rr, Mi = state; fix = (fallen, [(A * B + Mi) % p, (A + e0 - Rr) % p if stage else 0, (A + (c or 0) * B) % p][stage])
            ps = polys(2 if stage == 0 else 1, x0, fix)
            for q in ps:
                v = tuple(ev(q, x) for x in pts); s2 = dict(sent); s2['ewz'[stage]] = v
                rec(stage + 1, hist + (('ewz'[stage], v),), fallen, state, s2, sub, c, x0 if stage == 0 else e0, wt * Fr(len(sub), len(cs)) / len(ps))
    rec(0, (), None, None, {}, consts, None, None, Fr(1)); return law
tv = lambda a, b: sum(abs(a.get(k, 0) - b.get(k, 0)) for k in set(a) | set(b)) / 2
def check_L3():
    consts = [(a, b, r) for a in (0, 1) for b in (1, 3) for r in range(p)]  # a and b are 'short' secrets, r is uniform
    d = c = 0
    for seed in range(5):
        R = real(seed, consts); d = max(d, tv(R, sim(seed, consts))); c = max(c, tv(R, sim(seed, consts, 'ignore-z')))
    print('Lemma L3: 5 adversaries; largest distance', d, '(want 0); control that ignores z at a corruption', c, '(want > 0)'); return d == 0 and c > 0

# Lemma T: one corrupt dealer, |S| = 2f + 1, degree f, two dealt vectors combined by a coin gamma in F_p.
def on_poly(xs, ys, deg, p):
    base = list(zip(xs, ys))[:deg + 1]
    for x, y in list(zip(xs, ys))[deg + 1:]:
        s = 0
        for i, (xi, yi) in enumerate(base):
            n = d = 1
            for j, (xj, _) in enumerate(base):
                if j != i: n = n * (x - xj) % p; d = d * (xi - xj) % p
            s += yi * n * pow(d, -1, p)
        if (s - y) % p: return False
    return True
def check_T():
    ok = True; rnd = random.Random(1)
    for f, p in ((3, 1009), (4, 4001), (5, 10007)):
        S = 2 * f + 1; H = list(range(2, S + 1)); e1 = [rnd.randrange(p) for _ in H]; e2 = [rnd.randrange(p) for _ in H]
        sets = [c for j in range(f) for c in itertools.combinations(range(len(H)), len(H) - j)]
        false = [c for c in sets if not (on_poly([H[i] for i in c], [e1[i] for i in c], f, p) and on_poly([H[i] for i in c], [e2[i] for i in c], f, p))]
        bad = set(); static = 0
        for c in false:
            b = [g for g in range(p) if on_poly([H[i] for i in c], [(e1[i] + g * e2[i]) % p for i in c], f, p)]
            static = max(static, len(b)); bad |= set(b)
        bound = sum(math.comb(len(H), j) for j in range(f))
        print(f'Lemma T: f = {f}, p = {p}: bad coins for one set at most {static}, for a late choice {len(bad)}, sets of f + 2 survivors {math.comb(2*f, f+2)}, bound {bound}; the static count (control) is passed: {len(bad) > static}')
        ok &= static <= 1 and static < len(bad) <= bound
    for f in (8, 33): print(f'  f = {f}: log2 of the sets of f + 2 survivors {math.log2(math.comb(2*f, f+2)):.1f}, of the bound {math.log2(sum(math.comb(2*f, j) for j in range(f))):.1f}, of the sets of f + 1 survivors {math.log2(math.comb(2*f, f+1)):.1f}')
    return ok
if __name__ == '__main__':
    r = [check_T(), check_L3()]; print('PASS' if all(r) else 'FAIL'); sys.exit(0 if all(r) else 1)
