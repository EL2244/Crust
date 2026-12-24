"""Inputs of the secret rounding: binary codes for extraction, a counter of bits, the chance that 55 hints serve, the range of the cut and the terms of the link.

Run: python3 rounding_codes.py
"""
import itertools
import math
import random
import sys
from collections import Counter

import numpy as np

from _rounding_costs import CODES, HX, HY

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)

# Extraction by binary codes. k outputs come from n <= N dealers and one summand for each output that the N - f parties outside its row know.
# Condition: each row has weight f or f + 1, and each sum of two or more rows has weight f + 1 or more (modulo 2).
# Additions = n + c in all, where c counts the additions that build the distinct columns from unit vectors (transposition), so (n + c)/k per output.
def cost(cols, k):
    have = {1 << i for i in range(k)}; want = {v for v in cols if v & (v-1)}; c = 0
    while want:
        hit = [v for v in want if any((a & v) == a and (v ^ a) in have for a in have)]
        if hit: v = min(hit, key=lambda x: bin(x).count('1')); have.add(v); want.discard(v); c += 1; continue
        best = max(((sum(1 for v in want if (a | b) & v == (a | b)), bin(a | b).count('1'), a | b) for a in have for b in have if not a & b and (a | b) not in have))
        have.add(best[2]); c += 1
    return c
def short(cols, k, f):
    return sum(max(0, (f if not u & (u-1) else f+1) - sum(bin(u & v).count('1') & 1 for v in cols)) for u in range(1, 1 << k))
capped = lambda cols, k, f: all(sum(v >> s & 1 for v in cols) <= f + 1 for s in range(k))
def rank(vs):                      # modulo 2
    basis = []
    for v in vs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return len(basis)
def full_rank(cols, k, f):         # Lemma 1 itself, for each set of f parties: only the column values that the set holds in all copies are lost
    cnt = Counter(cols); vals = list(cnt)
    for pick in range(1 << len(vals)):
        lost = {v for i, v in enumerate(vals) if pick >> i & 1}; n = sum(cnt[v] for v in lost)
        unit = [1 << s for s in range(k) if n == f and lost == {v for v in vals if v >> s & 1}]      # the set is the support of row s
        if n <= f and rank([v for v in vals if v not in lost] + unit) < k: return False
    return True
def search(N, f, k, tries=60, steps=4000, seed=1):
    rnd = random.Random(seed); best = None
    for n in range(f, N+1):
        if n*(1 << (k-1)) < k*f + ((1 << k) - 1 - k)*(f+1): continue
        if best and n + 1 > best[0]: break
        for t in range(tries):
            cols = [rnd.randrange(1, 1 << k) for _ in range(n)]; val = lambda c: 3*short(c, k, f) + len({v for v in c if v & (v-1)})
            cur = val(cols)
            for s in range(steps):
                j = rnd.randrange(n); old = cols[j]; cols[j] = rnd.choice(cols) if rnd.random() < .5 else rnd.randrange(1, 1 << k); new = val(cols)
                if new <= cur or rnd.random() < 0.02: cur = new
                else: cols[j] = old
                if short(cols, k, f) == 0 and capped(cols, k, f):
                    a = n + cost(cols, k)
                    if not best or a < best[0]: best = (a, n, sorted(cols))
    return best
found = {}
for N, f, ks in ((5,2,(2,3)), (7,3,(2,3)), (9,4,(2,3)), (11,5,(2,3)), (13,6,(2,3)), (17,8,(2,3)), (25,12,(2,3,4)), (25,8,(3,4,5)), (13,4,(2,3,4))):
    for k in ks:
        b = found[N, f, k] = search(N, f, k, tries=12 if k > 3 else 30, steps=1500)
        print(N, f, k, 'additions %d, %.2f per output (plain %d), dealers %d' % (b[0], b[0]/k, f, b[1]), b[2], flush=True)
check("each code that the prices use meets the condition", all(short(c, k, f) == 0 and capped(c, k, f) and len(c) <= N for (N, f), x in CODES.items() for k, c in x))
heavy = [([1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 15], 4, 12), ([2, 4, 4, 5, 5, 5, 6, 6, 8, 8, 9, 15, 15, 15, 16, 16, 17, 17, 18, 18, 28, 28], 5, 8)]
check("control: two matrices with rows of 14 and 12 ones meet the lower bounds and miss the cap", all(short(*x) == 0 and not capped(*x) for x in heavy))
codes = [(b[2], k, f) for (N, f, k), b in found.items()] + [(c, k, f) for (N, f), x in CODES.items() for k, c in x]
check("each code, found or priced, keeps rank k outside each set of f parties", all(full_rank(*x) for x in codes))
check("control: none keeps it with two more corrupt parties", not any(full_rank(c, k, f + 2) for c, k, f in codes))
# All codes among 2f + 1 up to f = 4. The public point of a row with f + 1 ones counts as one addition, like a last summand. A lower bound on c: each distinct column with two or more ones takes an addition, and the first addition gives two ones.
# The weights of all sums of rows add up to n 2^(k-1), which is too little from k = 5 on.
def least(N, f, k):
    odd = np.array([[bin(u & v).count('1') & 1 for u in range(1, 1 << k)] for v in range(1, 1 << k)], np.int8)
    single = np.array([not u & (u-1) for u in range(1, 1 << k)]); best = None
    for n in range(k, N+1):
        if n*(1 << (k-1)) < k*f + ((1 << k) - 1 - k)*(f+1): continue
        cols = np.array(list(itertools.combinations_with_replacement(range((1 << k) - 1), n)), np.int8); w = odd[cols].sum(1)
        for c in cols[(w >= f + 1 - single).all(1) & (w[:, single] <= f + 1).all(1)]:
            ones = [bin(v + 1).count('1') for v in set(c.tolist()) if not single[v]]; low = n + len(ones) + (min(ones, default=2) > 2); best = min(best or low, low)
    return best
lows = {f: [least(2*f+1, f, k) for k in (2, 3, 4)] for f in (1, 2, 3, 4)}
for f, x in lows.items(): print('all codes at (%d, %d), k = 2, 3, 4: additions per output at least' % (2*f+1, f), ['%.2f' % (a/k) if a else 'no code' for a, k in zip(x, (2, 3, 4))])
check("up to f = 3 no code saves an addition", all(a is None or a >= f*k for f in (1, 2, 3) for a, k in zip(lows[f], (2, 3, 4))) and all((2*f+1)*(1 << (k-1)) < k*f + ((1 << k) - 1 - k)*(f+1) for f in (1, 2, 3, 4) for k in range(5, 64)))
check("control: at f = 4 three rows do, and the search meets the bound", lows[4][1] == found[9, 4, 3][0] < 12)

# Can a counter of seven bits (weights 2 and 4) be made from three quadratic forms in place of four AND gates?
# With gates sigma_2, g and sigma_4 = (sigma_2 + L) g + sigma_2 L1 + Q, where g may read sigma_2, sigma_4 must agree on each half of
# sigma_2 + L with a quadratic plus sigma_2 times an affine form. Control: on four and five bits it works.
def solv(rows):
    piv = {}
    for r in rows:
        while r > 1:
            h = r.bit_length()
            if h in piv: r ^= piv[h]
            else: piv[h] = r; break
        if r == 1: return False
    return True
def test(n):
    mons = [()] + [(i,) for i in range(n)] + list(itertools.combinations(range(n), 2)); ok = []; pts = []
    for x in range(1 << n):
        w = bin(x).count('1'); row = 0; s2 = w >> 1 & 1
        for k, m in enumerate(mons):
            if all(x >> i & 1 for i in m): row |= 2 << k
        for k, m in enumerate(mons[:n+1]):
            if s2 and all(x >> i & 1 for i in m): row |= 2 << (len(mons) + k)
        pts.append((x, s2, row | (w >> 2 & 1)))
    for L in range(1 << n):
        a = [[], []]
        for x, s2, row in pts: a[s2 ^ (bin(x & L).count('1') & 1)].append(row)
        if solv(a[0]) and solv(a[1]): ok.append(L)
    return ok
forms = {n: test(n) for n in (4, 5, 6, 7, 8, 9)}
for n, ok in forms.items(): print('counter of %d bits: %d linear forms L serve' % (n, len(ok)), ok[:8])
check("from six bits on, no form serves", not any(forms[n] for n in (6, 7, 8, 9)))
check("control: on four and five bits some do", forms[4] and forms[5])

# The chance that 55 hints serve, for c t0 plus Gaussian noise, over random keys and challenges
r = np.random.default_rng(5); G = 523776; rate = []
for s in HX[:-1]:
    ok = 0; n = 20000
    for k in range(200):
        t0 = r.integers(-4095, 4097, (6, 256))
        pos = r.choice(256, 49, replace=False); acc = np.zeros((6, 256))
        for p in pos: x = np.roll(t0, p, 1); x[:, :p] *= -1; acc += r.choice([-1, 1])*x
        d = abs(acc.ravel() + r.normal(0, s + 1e-9, (100, 1536)))/G
        ok += ((r.random((100, 1536)) < d).sum(1) <= 55).sum()
    rate.append(ok/n); print('noise %d: 55 hints serve with %s' % (s, ok/n), flush=True)
check("the prices use these rates", all(abs(a - b) < 1e-4 for a, b in zip(rate, HY)))
check("control: the rates differ from width to width", all(a - b > 1e-3 for a, b in zip(rate, rate[1:])))

# The cut: f known summands (either preimage), one hidden summand and, for a row with f + 1 ones, a public summand at the start of a cell. The cut is an integer.
q = 8380417; gam = lambda F: F - (F >> 10); F = np.arange(1 << 23, dtype=np.int64); good = wide = True
for f, b, r in ((2, 16, 10), (6, 17, 11), (8, 18, 11), (12, 19, 12), (8, 18, 12)):
    kap = -(-q >> b); off = (gam(F) << b) - (F >> (23-b))*q; start = lambda k: (gam(np.arange(1 << k, dtype=np.int64) << (23-k)) << b) - (np.arange(1 << k, dtype=np.int64) << (b-k))*q
    lo, hi = f*off.min() + start(b).min() + start(r-4).min(), f*off.max() + start(b).max() + start(r-4).max()
    print('f %d, b %d: the cut lies in (%.2f, %.2f), printed [-%d, %d]' % (f, b, lo/2**b, hi/2**b, f+1, f*kap + f + 1))
    good &= lo > -(f+2)*2**b and hi <= (f*kap + f + 1)*2**b; wide &= hi > (f-1)*kap*2**b + (f+1)*2**b
check("the printed range holds with a public summand", good)
check("control: one cell fewer does not", wide)
ps = [3, 5, 17, 257, 65537, 641, 6700417, 274177, 67280421310721, 59649589127497217, 5704689200685129054721]
ds = [math.prod(c) for k in range(12) for c in itertools.combinations(ps, k)]; top = lambda e: math.log2(max(d for d in ds if d < 2**e)); size = lambda K: math.log2(K*1536*(q-1)**2)
print('largest divisor of 2^256 - 1 under 2^63 and 2^65: 2^%.1f, 2^%.1f; log2 of the largest sum at K = 32, 42, 43, 128: %s' % (top(63), top(65), [round(size(K), 2) for K in (32, 42, 43, 128)]))
check("a gap passes the exponent with 2^-193 up to K = 42, and 2^-191 at K = 128", max(ds) == 2**256 - 1 and top(63) - 256 < -193 and size(42) < 62 < size(43) and size(128) < 64 < size(256) and -192 < top(65) - 256 < -191)
print('%d of %d checks hold' % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
