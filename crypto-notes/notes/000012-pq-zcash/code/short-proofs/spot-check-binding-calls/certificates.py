# Writes Lean certificates of the window condition for the shapes of shapes.txt.
# Usage: python3 certificates.py FOLDER v..   (one file FOLDER/Shape<v>.lean for each v)
# The search uses floating point; the tables and states written out follow WindowCheck.lean in integers.
import sys, re, math, numpy as np
from functools import lru_cache
from scipy.special import gammaln
C, ELL, Q = 640, 133, 1 << 24
THETAS = [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 17, 20, 24, 28, 34, 40, 48, 56, 68, 80, 96, 112, 128, 150]
up = lambda x: (x - 1).bit_length() if x > 1 else 0
unit = lambda a: 16 if a < 10 else 4 if a < 32 else 2
def loss(b, U, nu, de):
    x, y = nu**U, de**U
    return ((y // x).bit_length() - 1) // b if 0 < x <= y else 0
def starts(a, end):      # first counts of the groups, up to the first one that is at least end
    x = [0, 1]
    while x[-1] < end: x.append(x[-1] + 1 + x[-1] // (2 * a + 16))
    return x
@lru_cache(None)
def table(n, s, a, b, U, c1, c2):
    P = 2**s; N = [1] * (c1 + a)
    for _ in range(a): N = [c * P * N[c] + max(n - c, 0) * N[c + 1] for c in range(len(N) - 1)]
    o = 3 + up(n + 1); de = (n * P)**a; ch = 1; S = X = s * n + o; lo = 0; nx = 1; t = []
    for c in range(max(c1, c2)):
        ch = ch * max(n - c, 0) // (c + 1)
        if nx > c + 1: continue
        l = loss(b, U, n**b, P**b * n) if c == 0 and a == 1 else loss(b, U, N[c] if c < c1 else ((c + a) * P + n)**a, de)
        t.append((lo, S, X, l)); lo = c + 1; nx = lo + 1 + lo // (2 * a + 16)
        S, X = min(s * n, up(ch) + s * max(n - lo, 0)) + o, S
    return t + [(lo, S, X, 0)]
@lru_cache(None)
def moments(n, s):      # log2 of the moments at every exponent, for counts up to 3,000
    cap = min(n, 3000); c = np.arange(cap + THETAS[-1] + 1.); L = np.zeros(len(c)); rows = {}
    with np.errstate(divide='ignore'): lc, lm = np.log2(c), np.log2(np.maximum(n - c, 0) / 2.**s)
    for a in range(1, THETAS[-1] + 1):
        L = np.logaddexp2(lc[:len(L) - 1] + L[:-1], lm[:len(L) - 1] + L[1:])
        if a in THETAS: rows[a] = np.minimum(0, L - a * math.log2(n))
    return cap, rows
@lru_cache(None)
def floats(n, s, a):      # the groups with exact losses (negated, in bits), and with the closed bound
    cap, rows = moments(n, s); c = np.array(starts(a, n)); hi = c[1:] - 1; k = np.minimum(c, n)
    S = np.minimum(s * n, np.ceil((gammaln(n + 1) - gammaln(k + 1) - gammaln(n - k + 1)) / math.log(2) - 1e-9) + s * (n - k)) + 3 + up(n + 1)
    rnd = lambda x: np.append(-np.floor(-np.minimum(0, x) * unit(a)) / unit(a), 0)
    closed = a * np.log2((hi + a + n / 2.**s) / n)
    return rnd(np.where(hi <= cap, rows[a][np.minimum(hi, cap)], closed)), rnd(closed), S, np.append(S[0], S[:-1]), c
MU = np.geomspace(2e-4, 0.2, 240)[:, None]
def slack(d, lam, M, a):      # for each window (last first, then T = 0) and multiplier, after rounding
    R = ELL + a * lam; A = D = np.zeros(len(MU)); out = []; mu = MU[:, 0]
    for n, s in d:
        l, _, S, X, c = floats(n, s, a)
        out.append(mu * 567 - R - np.maximum((l + MU * S).max(1) + A + D, (l + MU * X).max(1) + A))
        g0, g1 = (l + MU * (S - C * c)).max(1), (l + MU * (X - C * c)).max(1)
        A, D = A + g0, np.maximum(D, g1 - g0)
    out.append(mu * 567 - R - A - D - mu * M)
    return np.array(out)
def lag_step(st, t):
    out = []
    for p, A, D in st:
        g0 = max(p * (S - C * c) - Q * l for c, S, X, l in t); g1 = max(p * (X - C * c) - Q * l for c, S, X, l in t)
        out.append((p, A + g0, max(D, g1 - g0)))
    return out
lag_close = lambda st, t, G: any(all(A + D + Q * (G - 1 - l) < p * (567 - S) and A + Q * (G - 1 - l) < p * (567 - X)
                                     for c, S, X, l in t) for p, A, D in st)
def knapsack(d, lam, a, b, U, caps):      # which windows close
    G = -(-U * (ELL * b + a * lam) // b); F0 = F1 = np.zeros(G, dtype=np.int64); ok = []
    for (n, s), cap in zip(d, caps):
        t = [e for e in table(n, s, a, b, U, *cap) if e[3] < G]
        ok.append(all(F1[G - 1 - l] + S <= 566 and F0[G - 1 - l] + X <= 566 for c, S, X, l in t))
        R0 = np.full(G, -10**15); R1 = R0.copy()
        for c, S, X, l in t:
            R0[l:] = np.maximum(R0[l:], F0[:G - l] + S - C * c)
            R1[l:] = np.maximum(R1[l:], np.maximum(F1[:G - l] + S, F0[:G - l] + X) - C * c)
        F0, F1 = R0, R1
    return G, ok
def lag_job(d, lam, M, a, sl, js):      # multipliers and caps for the windows js
    U = unit(a); G = U * (ELL + a * lam); ms = []; left = list(js)
    while left:
        good = np.array([sl[j] > 0.05 for j in left]); k = 1
        while k < len(left) and good[:k + 1].all(0).any(): k += 1
        ms.append(int(np.argmax(np.min([sl[j] for j in left[:k]], 0)))); left = left[k:]
    st = [(round(MU[m, 0] * U * Q), 0, 0) for m in ms]; caps = []; states = [st]
    for j, (n, s) in enumerate(d[:max(js) + 1]):
        l, lb, S, X, c = floats(n, s, a); mu = MU[ms]
        worse = lambda x: np.any([(x + mu * (Y - C * c) > (l + mu * (Y - C * c)).max(1)[:, None]).any(0) for Y in (S, X)], 0)
        last = lambda bad: int(c[min(np.flatnonzero(bad).max(initial=0) + 1, len(c) - 1)])
        c2 = last(worse(0)); c1 = min(c2, last(worse(lb)))
        while j in js and not lag_close(st, table(n, s, a, 1, U, c1, c2), G):
            if c2 < n + 1 and not lag_close([st[np.argmax(sl[j][ms])]], table(n, s, a, 1, U, c1, c2)[-1:], G): c2 = min(n + 1, c2 + c2 // 8 + 1)
            else: assert c1 < c2; c1 = min(c2, c1 + c1 // 4 + 1)
        caps.append((c1, c2)); st = lag_step(st, table(n, s, a, 1, U, c1, c2)); states.append(st)
    if len(d) in js: assert lag_close(st, [(0, M, M, 0)], G)
    return U, G, caps, states
def wrap(x):
    out, line = [], ''
    for w in str(x).split(' '):
        if len(line) + len(w) > 96: out.append(line); line = ''
        line += w + ' '
    return '\n    '.join(s.rstrip() for s in out + [line])
def certify(v, lam, M, d):
    J = len(d); todo = list(range(J + 1)); jobs = []      # window j has T = J - j
    small = next(j for j, x in enumerate(d) if x[0] > 130)
    G, ok = knapsack(d[:small], lam, 1, 128, 8, [(1, 1)] * small); k = (ok + [False]).index(False)
    jobs.append(('knapsack', 1, 128, 8, G, [(1, 1)] * k, None, 0, k - 1))
    sl = {a: slack(d, lam, M, a) for a in THETAS}; j = J
    def run(a, j):
        i = j
        while i >= k and sl[a][i].max() > 0.05: i -= 1
        return j - i
    @lru_cache(None)
    def plan(j):      # the cheapest sequence of exponents for the windows from j down to k
        if j < k: return 0, None
        return min((a * sum(min(n, 10 * a) + 40 for n, s in d[:j + 1]) + plan(j - run(a, j))[0], a) for a in THETAS if run(a, j))
    while j >= k:
        a = plan(j)[1]; r = run(a, j)
        U, G, caps, states = lag_job(d, lam, M, a, sl[a], range(j - r + 1, j + 1))
        jobs.append(('lagrange', a, 1, U, G, caps, states, j - r + 1, j)); j -= r
    o = ['import WindowCheck', 'import CascadeGame', '/-! Written by code/short-proofs/spot-check-binding-calls/certificates.py. -/',
         'namespace SpotCheckBinding.CascadeBinding.Shape%d' % v, 'set_option maxRecDepth 100000', '',
         '/-- Calls and digest bits of each stratum, first stratum first. -/',
         'def shape : List (ℕ × ℕ) :=\n  ' + wrap(d[::-1]),
         'lemma sizes (s : ℕ) : (0 < nOf shape s ∧ nOf shape s ≤ 2 ^ 32) ∧ sOf shape s ≤ 256 :=',
         '  shape_all (p := fun x => (0 < x.1 ∧ x.1 ≤ 2 ^ 32) ∧ x.2 ≤ 256) (by decide +kernel) (by decide +kernel) s', '']
    cases = []; cost = 0
    for i, (kind, a, b, U, G, caps, states, j0, j1) in enumerate(jobs):
        lo, hi, n = max(J - j1, 1), J - j0, len(caps); m = 'knapsack %d' % G if states is None else 'lagrange %d %d' % (G, Q)
        D = 'Done %d (nOf shape) (sOf shape) %d %d (%s) %d %d %d %d %d' % (M, J, lam, m, a, b, U, lo, hi)
        go = '(%s).go (tables (nOf shape) (sOf shape) cap%d %d %d %d) %d %d' % (m, i, a, b, U, lo, hi)
        nxt = 'Done.next (fun s => (sizes s).1.1) (by decide) (by decide) (by decide) (by decide)'
        o.append('/-- θ = %d/%d, for %d ≤ T ≤ %d. -/' % (a, b, J - j1, hi))
        o.append('def cap%d (s : ℕ) : ℕ × ℕ := %s.getD (%d - s) (0, 0)' % (i, wrap(caps), J - 1))
        if states is None:
            o += ['lemma run%d : (%s %d %d\n    (List.replicate %d 0, List.replicate %d 0)).isSome = true := by decide +kernel' % (i, go, J - n, n, G, G),
                  'lemma job%d : ∃ st, %s %d st :=\n  have ⟨st, h⟩ := Option.isSome_iff_exists.1 run%d' % (i, D, J - n, i),
                  '  ⟨st, %s h (Done.init (knapsack_init _))⟩' % nxt]
            cost += len(caps) * G * 6
        else:
            prev, k0, w, r = '(Done.init (lagrange_init _ _ %s))' % [x[0] for x in states[0]], 0, 0, 0
            for k1 in range(1, n + 1):
                if k1 == 1 or (d[k1 - 1], caps[k1 - 1]) != (d[k1 - 2], caps[k1 - 2]) or w == 0: 
                    x = a * (caps[k1 - 1][0] + a // 2) + 3 * caps[k1 - 1][1] + 150 * len(table(*d[k1 - 1], a, 1, U, *caps[k1 - 1])); w += x; cost += x
                if w > 200000 or k1 == n:
                    ty = '(%s : List (ℕ × ℤ × ℤ))'
                    p = 6400 // a**2 if r == 0 and a > 32 else n      # the first run at a large exponent goes p strata at a time
                    parts = ''.join('\n  Mach.go_add %d %d %s (by decide +kernel) <|' % (k1 - k, p, ty % wrap(states[k])) for k in range(k0 + p, k1, p))
                    o += ['lemma run%d_%d : %s %d %d\n    %s = some (α := (%s).St)\n    %s :=%s by decide +kernel' % (i, r, go, J - k1, k1 - k0, ty % wrap(states[k0]), m, ty % wrap(states[k1]), parts),
                          'lemma job%d_%d : %s %d\n    %s :=\n  %s run%d_%d %s' % (i, r, D, J - k1, ty % wrap(states[k1]), nxt, i, r, prev)]
                    prev, k0, w, r = 'job%d_%d' % (i, r), k1, 0, r + 1
            o.append('lemma job%d : ∃ st, %s %d st := ⟨_, %s⟩' % (i, D, J - n, prev))
            if j1 == J: zero = '%s.zero (by decide) (by decide) (by decide) (by decide) (by decide +kernel)' % prev
        if lo <= hi: cases.append((lo, hi, i))
        o.append('')
    o += ['/-- The shape meets the window condition at level %d, for strings of up to 2^%d + 6,300 bits. -/' % (lam, up(M) - 1),
          'theorem window {M : ℕ} (hM : M ≤ 2 ^ %d + 6300) :' % (up(M) - 1),
          '    WindowCondition M (nOf shape) (sOf shape) 640 %d ((1 / 2) ^ 133) ((1 / 2) ^ %d) := by' % (J, lam),
          '  refine WindowCondition.shorter (M := %d) hM fun T hT => ?_' % M, '  show Win %d (nOf shape) (sOf shape) %d %d T' % (M, J, lam),
          '  rcases (by omega : T = 0 ∨ %s) with h%s' % (' ∨ '.join('(%d ≤ T ∧ T ≤ %d)' % c[:2] for c in cases), ' | h' * len(cases)),
          '  · rw [h]; exact ' + zero]
    o += ['  · exact job%d.choose_spec.2.2 T (by omega) hT h.1 h.2' % c[2] for c in cases]
    o += ['', 'open Classical in', '/-- With %d checked calls, all but a 2^-1000 fraction of the maps are binding at level %d. -/' % (v, lam),
          'theorem binding {X : Type} [Fintype X] [Nonempty X] (hX : Fintype.card X = 2 ^ 768)',
          '    {M : ℕ} (hM : M ≤ 2 ^ %d + 6300) :' % (up(M) - 1),
          '    pr (fun e : EE M (nOf shape) (sOf shape) X %d × (Z M (nOf shape) (sOf shape) %d → X) =>' % (J, J),
          '      ¬ Binding (maps %d e.1) e.2 %d) ≤ (1 / 2) ^ 1000 :=' % (J, lam),
          '  cascade_binding hX %d (by norm_num) (fun s => (sizes s).1) (fun s => (sizes s).2) (window hM)' % lam,
          '', '#print axioms binding', 'end SpotCheckBinding.CascadeBinding.Shape%d' % v]
    print(v, lam, M, [(x[0][0], x[1], x[2], x[3], len(x[6][0]) if x[6] else 0, x[7], x[8]) for x in jobs], 'steps', cost, flush=True)
    return '\n'.join(o) + '\n'
if __name__ == '__main__':
    left = set(sys.argv[2:])
    for line in open('shapes.txt'):
        m = re.match(r"v=(\d+) lam'=(\d+)", line); v, lam = int(m[1]), int(m[2])
        if str(v) not in left: continue
        left.remove(str(v))
        d = [tuple(map(int, w.split('x'))) for w in line.split(':')[1].split()]
        M = 6300 + 2**{34: 16, 39: 16, 45: 16, 37: 17, 49: 17, 42: 19, 43: 19, 50: 19, 58: 19, 47: 21, 65: 21, 52: 23, 73: 23}[v]
        text = certify(v, lam, M, d)
        open('%s/Shape%d.lean' % (sys.argv[1], v), 'w').write(text)
    if left or len(sys.argv) < 3: sys.exit('usage: certificates.py FOLDER SHAPE.., with the numbers v of shapes.txt')
