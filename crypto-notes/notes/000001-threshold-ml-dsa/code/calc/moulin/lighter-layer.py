#!/usr/bin/env python3
"""The figures of the lighter layer, from the parameter sets as they stand in Lean.

Run: python3 lighter-layer.py (under a minute)

Exact or 60-digit arithmetic, but for part 7, which samples keys and challenges with a fixed seed."""
import os, re, math, itertools
from fractions import Fraction as Fr
import numpy as np
import mpmath as mp
mp.mp.dps = 60
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'machine')
q = 8380417; P = 1944 * q + 1; CELL = 2 ** 27; STEP = 2 ** 23; GRID = 2 ** 50
P0 = 240 * q * 2 ** 13 + 1; SX2 = 472433829120          # the signing layer of specs/moulin-signing.md
FILES = {'65': ('quorum-65', 'Rows', 'row65p', 'Coin', 'p65p', 'blockA65p'),
         '87': ('quorum-87', 'Rows87p', 'row87p', 'Nums87p', 'p87p', 'blockA87p'),
         '44': ('chained-44', 'Rows44p', 'row44p', 'Nums44p', 'p44p', 'blockA44p'),
         '65, full weights': ('quorum-65', 'Rows', 'row65', 'Coin', 'p65', None)}
def read(d, *p):
    "a module under Model, from the folder d or else from its shared folders"
    where = (os.path.join(ROOT, x, 'lean', 'Model', *p) for x in (d, 'shared/' + d.split('-')[0], 'shared/all'))
    return open(next(filter(os.path.exists, where)), encoding='utf-8').read()
ints = lambda s: [int(x) for x in re.findall(r'-?\d+', s)]
def frac(s):
    a = s.split('/'); return Fr(int(a[0]), int(a[1]) if len(a) > 1 else 1)
def part(s):
    head, rest = s.split('[', 1); m, G, den, lw, al = [x.strip() for x in head.strip(' ,').split(',')]
    lists = [ints(x) for x in re.findall(r'\[([^\[\]]*)\]', '[' + rest)]
    return dict(m=int(m), G=int(G), den=int(den), lw=int(lw), al=frac(al), a=lists[0], rows=lists[1:-1], core=lists[-1])
def row(name):
    d, f, r, fp, p, blk = FILES[name]
    t = re.search(r'def %s : Row where(.*?)(?=\ndef |\nend )' % r, read(d, 'Lighter', f + '.lean'), re.S).group(1)
    lv = ints(re.search(r'def %s : Level := .(.*?).\n' % re.search(r'toLevel := (\w+)', t).group(1), read(d, 'Lighter', 'Rows.lean')).group(1))
    R = dict(zip('k l eta tau gamma1 gamma2 hc nV cap0 cap1 cap0p cap1p capc capp'.split(), lv))
    R['p'] = [part(x) for x in re.findall(r'p[12] := ⟨(.*?)⟩', t, re.S)]
    R['L'] = frac(re.search(r'L := (.*)', t).group(1)); R['wlo'], R['whi'] = (int(re.search(w + r' := (\d+)', t).group(1)) for w in ('wlo', 'whi'))
    R['F'], R['A'] = (ints(re.search(r'\n  %s := \[(.*?)\]' % w, t, re.S).group(1)) for w in 'FA')
    a, b, e = ints(re.search(r'def %s : Rat := mq (.*)' % p, read(d, 'Lighter', fp + '.lean')).group(1)); R['p0'] = Fr(a, b ** e)
    R['dir'] = d; R['blk'] = blk; R['Lp'] = R['L'] * (P - 1) / P
    return R
ROWS = {n: row(n) for n in FILES}
M = lambda x: mp.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else mp.mpf(x)
lg = lambda x: float(mp.log(M(x), 2))
def law(p):
    "the values of an entry with their counts"
    c = {}
    for t in itertools.product((1, -1), repeat=len(p['rows'])):
        w = [a + sum(s * r[i] for s, r in zip(t, p['rows'])) for i, a in enumerate(p['a'])]
        for s in itertools.product((1, -1), repeat=len(w)):
            z = sum(x * y for x, y in zip(s, w)); assert z % p['den'] == 0
            c[z // p['den']] = c.get(z // p['den'], 0) + 1
    return c
def hermite(c, var, top):
    "E h_d of the entry over its deviation, for even d up to top"
    n = sum(c.values()); sq = {}
    for z, k in c.items(): sq[z * z] = sq.get(z * z, 0) + k
    pw = list(sq.values()); mom = []; out = {}
    for j in range(top // 2 + 1): mom.append(sum(pw)); pw = [x * y for x, y in zip(pw, sq)]
    u, v = var.numerator, var.denominator
    for d in range(2, top + 1, 2):      # an exact integer over n u^(d/2)
        t = sum((-1) ** i * (math.factorial(d) // (math.factorial(i) * math.factorial(d - 2 * i) * 2 ** i)) * mom[d // 2 - i] * v ** (d // 2 - i) * u ** i for i in range(d // 2 + 1))
        out[d] = mp.mpf(t) / (n * mp.mpf(u) ** (d // 2)) / mp.sqrt(math.factorial(d))
    return out
def hadamard(p):
    c = p['core']; n = len(c); H = [[1 - 2 * (c[a] >> b & 1) for b in range(n)] for a in range(n)]
    return all(sum(H[z][a] * H[z][b] for z in range(n)) == (n if a == b else 0) for a in range(n) for b in range(n)) and n * 2 ** p['lw'] == 32 * 256 * p['m']
A = [1, 6]
while len(A) < 21: A.append(7 * A[-1] - A[-2])
def chain(R, p, f):
    sq = math.ceil(p['al'] * R['L'] * P * P / (Fr(17424, 100) * p['G'] * (f + 1)))
    n = max(n for n in range(21) if sum(a * a for a in A[:n]) <= sq); rest = sq - sum(a * a for a in A[:n])
    sh = max((rest.bit_length() + 1) // 2 - 10, 0); a = 1
    while (a << sh) ** 2 < rest: a += 1
    return n, a, sh

print('1. The prime')
print('P = %d, %.2f bits; P - 1 = 2^3 3^5 q: %s; P / 2^34 = %.4f' % (P, lg(P), P - 1 == 8 * 243 * q, P / 2 ** 34))
R = ROWS['65']; u0 = Fr(6 * SX2)
print('44-bit prime over this prime: %.0f = common factor 60 x unit %.2f x circle %.3f (%.2f against %.2f units); bits %.1f + %.1f + %.1f'
      % (P0 / P, u0 / 60 / R['L'], (P0 / u0) / (P / R['L']), P0 / u0, P / R['L'], lg(60), lg(u0 / 60 / R['L']), lg((P0 / u0) / (P / R['L']))))
print('\n2. Signs, widths and dithers')
print('signing layer: 22 signs, %d a nonce, %.0f kB at 44 bits; tested part %.0f, %.0f; dither over tested variance 1/%.0f, 1/%.0f'
      % (22 * 2816, 22 * 2816 * 5.5 / 1e3, SX2 ** .5 / 10, SX2 ** .5 / 40, SX2 / 100 / 11432 ** 2, SX2 / 1600 / 1810 ** 2))
LAW = {}
for n, R in ROWS.items():
    s = [len(p['a']) + len(p['rows']) + 1 for p in R['p']]; tot = sum(256 * p['m'] * x for p, x in zip(R['p'], s)); d = 256 * (R['k'] + R['l'])
    print('ML-DSA-%s: signs %d and %d, %d a nonce, mean %.1f, %.0f kB at 36 bits' % (n, s[0], s[1], tot, tot / d, tot * 4.5 / 1e3)); R['signs'] = tot
    for i, p in enumerate(R['p']):
        c = LAW[n, i] = law(p); var = Fr(sum(k * z * z for z, k in c.items()), sum(c.values())); p['var'] = var; N = 32 * 256 * p['m']
        sg = (R['L'] / p['G']) ** .5
        print('  part %d: g %d, lift %d, alpha %s, %d entries, Hadamard %s, variance 2gL %s, |x| < P/2 %s; tested %.0f, dither of f + 1 %.0f, sum with 2f + 1 at f = 1, 8, 33, 63: %s'
              % (i + 1, p['G'] // 2, 1944 // p['G'], p['al'], N, hadamard(p), var * N == p['G'] * R['L'], 2 * N * max(c) < P, sg, sg * p['al'] ** .5,
                 ', '.join('%.0f' % (sg * (1 + p['al'] * Fr(2 * f + 1, f + 1)) ** .5) for f in (1, 8, 33, 63))))
        print('    one dither at f = 1, 8, 33, 63: ' + ', '.join('Chain(%d; %d 2^%d)' % chain(R, p, f) for f in (1, 8, 33, 63)))
    print('  gamma1 over the deviation of z at f = 8, 63: %.2f, %.2f' % tuple(R['gamma1'] / ((R['L'] / R['p'][0]['G']) * (1 + R['p'][0]['al'] * Fr(2 * f + 1, f + 1))) ** .5 for f in (8, 63)))
# A chained batch takes 2(f + kappa - 1) + 1 of at most 128 parties; taskOf gives the least kappa.
kappa = int(re.search(r'(\d+) ≤ κ ∧ 2 \* \(c\.f \+ κ - 1\) \+ 1 ≤', open(os.path.join(ROOT, 'chained-44/lean/Moulin/Wire.lean'), encoding='utf-8').read()).group(1))
most = 127 // 2 + 1 - kappa; R = ROWS['44']; p = R['p'][1]
dev = {f: (R['L'] / p['G'] * (1 + p['al'] * Fr(2 * f + 1, f + 1))) ** .5 for f in (1, most)}
far = {f: 94953 / (R['tau'] * 2 ** 26 / 12 + y * y) ** .5 for f, y in dev.items()}
print('chained-44, noise over 94953 in a response, normal approximation: '
      + '; '.join('f = %d: part 2 %.0f, %.2f deviations, %.1f of 10^4' % (f, dev[f], far[f], 1e4 * 1024 * math.erfc(far[f] / 2 ** .5)) for f in dev))
assert '($`f = %d`$) of $`10^4`$ responses' % most in open(os.path.join(ROOT, 'chained-65/THEOREMS.md'), encoding='utf-8').read(), 'the page quotes another f'
print('\n3. What noise does to a Hermite coefficient: the factor (1 + alpha)^(-d/2)')
for al in (Fr(1, 160), Fr(1, 4), Fr(9, 2)): print('alpha %s: ' % al + ', '.join('d = %d: %.3g' % (d, (1 + al) ** (-d / 2)) for d in (4, 10, 20, 40)))
print('one sign, degree 4: %.3f, after alpha 9/2: %.4f' % (-2 / 24 ** .5, -2 / 24 ** .5 / 5.5 ** 2))
for n, R in ROWS.items():
    for i, p in enumerate(R['p']):
        h = hermite(LAW[n, i], p['var'], 240); N = 32 * 256 * p['m']
        chi = lambda al: N * sum(h[d] ** 2 * (1 + M(al)) ** -d for d in h if d > 2)
        print('ML-DSA-%s part %d: log2 |E h_d| at d = 4, 6, 8, 10: %s; entries x chi^2 (degrees to 240) at alpha, 3/4 alpha, alpha/2: %s'
              % (n, i + 1, ', '.join('%.1f' % lg(abs(h[d])) for d in (4, 6, 8, 10)), ', '.join('%.2g' % chi(p['al'] * x) for x in (1, Fr(3, 4), Fr(1, 2)))))
print('\n4. Tables, window and shifts, in units of L(1 - 1/P)')
for n, R in ROWS.items():
    Lp = M(R['Lp']); c0 = Fr(R['F'][0], GRID)
    okF = all(x == int(mp.nint(R['F'][0] * mp.exp(-m * CELL / Lp))) for m, x in enumerate(R['F']))
    okA = all(x == int(mp.nint(GRID * (1 - mp.exp(-(d + 1) * STEP / Lp)) / (1 - mp.exp(-CELL / Lp)))) for d, x in enumerate(R['A']))
    one = len({x >> 42 for x in R['F']}) == len(R['F']) and len({x >> 46 for x in R['A']}) == 15
    z = M(R['L']) / Lp ** 2
    B = mp.sqrt(2 * z * (R['tau'] * R['cap0'] + 2 * mp.sqrt(R['capc'] * R['cap1']))); Bp = mp.sqrt(2 * z * R['capp'])
    B1 = mp.sqrt(R['p'][0]['G'] * z * (R['tau'] * R['cap0p'] + 2 * mp.sqrt(R['capc'] * R['cap1p'])))
    x = 1 / Lp; b = 1 - x + x * x / 2; geo = lambda w: (1 - b ** w) / (1 - b); mean = (121 * geo(CELL) + geo(P - 121 * CELL)) / P
    print('ML-DSA-%s: tables by the rule %s, %s; one cut a bucket %s; live %d/256, %d cuts; P %.2f, cell %.4f, window %.3f to %.3f, noise under %.3f'
          % (n, okF, okA, one, c0 * 256, len(R['F']), P / Lp, CELL / Lp, R['wlo'] / Lp, R['whi'] / Lp, (len(R['F']) * CELL + 2 * STEP) / Lp))
    lo, hi = R['wlo'] - (len(R['F']) - 2) * CELL, min(R['wlo'] - 3 * STEP, R['whi'] - (len(R['F']) + 1) * CELL - 2 * STEP)
    print('  B %.6f, B+ %.6f (%.3f B), B1 %.6f; exact for a score from %.2f B to %.2f B; no wrap above %.0f B; p0 %.5f; on equal scores both sides never pass up to theta1 + theta2 = %.1f B+, and the two chances sum to 1 at %.1f B+'
          % (B, Bp, Bp / B, B1, lo / Lp / B, hi / Lp / B, (R['whi'] - P) / Lp / B, R['p0'], 2 * ((R['wlo'] - CELL - 3 * STEP) / Lp - mp.log(2 * M(c0))) / Bp, -2 * mp.log(2 * M(R['p0'])) / Bp))
    print('  one of two challenges is answered with chance %.4f; nine deviations allow %.3f for one challenge, %.3f for two orthogonal shifts, %.3f under the pair test'
          % (2 * M(R['p0']) * mean, mp.exp(-9 * B), mp.exp(-9 * B / mp.sqrt(2)), mp.exp(-9 * Bp / 2)))
print('\n5. Draws that fail')
v = (P / 2 ** 34) ** 2; tail = lambda n, p, k: sum(mp.binomial(n, j) * mp.mpf(p) ** j * (1 - mp.mpf(p)) ** (n - j) for j in range(max(0, k - 600), k))
print('a kit is void with chance %.3f; valid kits of 80: mean %.1f; lists of three that a batch serves: mean %.2f'
      % (1 - v, 80 * v, sum(min(24, j // 3) * mp.binomial(80, j) * mp.mpf(v) ** j * (1 - mp.mpf(v)) ** (80 - j) for j in range(81))))
for n in ('65', '87', '44'): print('ML-DSA-%s: a square of a batch is zero with chance 2^%.1f (32 nonces, 80 kits of 356 bits)' % (n, lg(Fr(32 * ROWS[n]['signs'] + 80 * 356, P))))
print('44-bit prime, 32 attempts: 2^%.1f' % lg(Fr(32 * (22 * 2816 + 764), P0)))
print('key generation runs short of pairs, triples (87, 44), masks: 2^%.1f, 2^%.1f, 2^%.1f, 2^%.1f'
      % tuple(lg(tail(*a)) for a in ((7800, .75, 5632), (6500, .625, 3840), (3550, .625, 2048), (92, P / 2 ** 34, 73))))
print('\n6. From one block to 2^59 blocks')
for n, d in (('65', None), ('87', None), ('44', None), ('65', 'chained-65')):
    d = d or ROWS[n]['dir']; t = read(d, 'LF', 'Inst.lean')
    b, e1, r, eB = map(int, re.search(r'⟩, (\d+), 7 / \(10 \* 2 \^ (\d+)\), 1 \+ (\d+) / \(10 \* 2 \^ 59\),\s+1 \+ 1 / 2 \^ 81, 1 / 2 \^ 1000, 1 \+ 1 / 2 \^ 19, 2 \^ (\d+)', t).groups())
    x1, x2, ey = map(int, re.search(r'\* \((\d+) / (\d+)\) \^ \d+ \* \(3 / 2 / 2 \^ (\d+)\)', t).groups())
    lnC = mp.log(1 + mp.mpf(2) ** -19) + eB * mp.log(2) + 2 ** 59 * (32 * (b + 1) * mp.log1p(mp.mpf(2) ** -81) + mp.log1p(mp.mpf(r) / 10 / 2 ** 59))
    need = mp.exp((lnC - mp.log((b + 1) * mp.mpf(3) / 2 / mp.mpf(2) ** ey)) / b)
    print('%s: order %d, delta 2^%.2f, ln R = 2^%.2f a block; blocks alone %.3f, blinds %.4f, power %.3f; factor %.4f, stated %.2f (%.2f bits); added 2^%.2f'
          % (d.split('/')[0], b + 1, lg(Fr(7, 10 * 2 ** e1)), lg(mp.log1p(mp.mpf(r) / 10 / 2 ** 59) / b), mp.exp(mp.mpf(r) / 10 / b), 2 ** (eB / b),
             ((b + 1) * mp.mpf(3) / 2 / mp.mpf(2) ** ey) ** (-mp.mpf(1) / b), need, x1 / x2, lg(Fr(x1, x2)), lg(Fr(7 * 2 ** 59, 10 * 2 ** e1) + Fr(3, 2 ** (ey + 1)))))
    for Q in (55, 59):
        c = mp.exp((mp.log(1 + mp.mpf(2) ** -19) + eB * mp.log(2) + 2 ** Q * (32 * (b + 1) * mp.log1p(mp.mpf(2) ** -81) + mp.log1p(mp.mpf(r) / 10 / 2 ** 59))) / (b + 1))
        print('  2^%d nonces: %.3f e^(%d/%d) + 2^%.1f; e = 2^-128 becomes 2^%.2f beside the added term' % (Q + 5, c, b, b + 1, lg(Fr(7 * 2 ** Q, 10 * 2 ** e1)), lg(c) - 128 * b / (b + 1)))
mq = lambda t, w: (lambda a, b, e: Fr(a, b ** e))(*ints(re.search(r'\b%s(?: : Rat)? := mq (\d+ \d+ \d+)' % w, t).group(1)))
for n, a in (('65', 1025), ('87', 1537), ('44', 1025)):
    x = '' if n == '65' else n + 'p'; d = ROWS[n]['dir']; t = read(d, 'Lighter', 'Nums%s.lean' % x).split('def num%sp' % n)[1]; k = read(d, 'Lighter', 'TeTailK%s.lean' % x)
    th = [Fr(u, v ** w) for u, v, w in zip(*[iter(ints(re.search(r'κ := (.*)', t).group(1)))] * 3)]
    B2, Bp2 = (2 * M(ROWS[n]['L'] / ROWS[n]['Lp'] ** 2) * y for y in (ROWS[n]['tau'] * ROWS[n]['cap0'] + 2 * mp.sqrt(ROWS[n]['capc'] * ROWS[n]['cap1']), ROWS[n]['capp']))
    print('ML-DSA-%s: K+/K- - 1 = %.1e, epsilon %.1e; added mass %.2e; thresholds %.1e, %.1e; in units of 2^-59 the linear term %.0f, the square about %.0f; 9 |v1 - v2|^2 = %.3f, 2 B+ = %.3f'
          % (n, mq(k, 'Ku%sp' % n) / mq(k, 'Kl%sp' % n) - 1, mq(t, 'eps'), mq(t, 'epsW'), (1 + th[1]) * (1 + th[3]) - 1, (1 + th[0]) * (1 + th[2]) - 1, a * mq(t, 'epsW') * 2 ** 59,
             a * (a - 1) // 2 * (mq(t, 'cA') - 32 * mq(t, 'cB') * mq(t, 'plo')) * 2 ** 59 * float(2 * (1 + th[1]) * (1 + th[3]) - 1) ** (a - 2), 9 * (4 * B2 - Bp2), 2 * mp.sqrt(Bp2)))
print('wide masks: deviation 2^%.2f; fields of the check: 44-bit prime, degree 8: %.0f bits; this prime, degree 8, 12: %.0f, %.0f' % (lg(13.2 * (sum(a * a for a in A[:9]) + 9437184 ** 2) ** .5), 8 * lg(P0), 8 * lg(P), 12 * lg(P)))
print('\n7. Sampled: keys, challenges and pairs')
rng = np.random.default_rng(1); tw = np.exp(1j * np.pi * np.arange(256) / 256)
F = lambda a: np.fft.fft(a * tw, axis=-1)
def norms(s):
    "coefficient 0 and the sum of squares of coefficients 1 to 127 of a self-conjugate polynomial, from its values at the roots of X^256 + 1"
    y = np.rint(s.mean(-1)); return y, np.rint(((s * s).mean(-1) - y * y) / 2)
for n in ('65', '87', '44'):
    R = ROWS[n]; K = 20000; ok = 0
    for _ in range(K // 1000):
        s = np.abs(F(rng.integers(-R['eta'], R['eta'] + 1, (1000, R['l'] + R['k'], 256)))) ** 2
        g1 = s[:, :R['l']].sum(1); (a0, a1), (b0, b1) = norms(R['p'][0]['G'] // 2 * g1 + R['p'][1]['G'] // 2 * s[:, R['l']:].sum(1)), norms(g1)
        ok += int(((a0 <= R['cap0']) & (a1 <= R['cap1']) & (b0 <= R['cap0p']) & (b1 <= R['cap1p'])).sum())
    lists = 4000; kept = pairs = good = none = depth = 0
    for _ in range(lists):
        c = np.zeros((32, 256)); at = np.argsort(rng.random((32, 256)), axis=1)[:, :R['tau']]
        np.put_along_axis(c, at, rng.choice((-1, 1), (32, R['tau'])), axis=1)
        f = F(c); keep = np.nonzero(norms(np.abs(f) ** 2)[1] <= R['capc'])[0]; kept += len(keep)
        j, i = np.tril_indices(len(keep), -1); y0, y1 = norms(np.abs(f[keep[i]] + f[keep[j]]) ** 2); r = R['capp'] - y0 * R['cap0']
        hit = (r >= 0) & (4 * R['cap1'] * y1 <= r * r); pairs += len(hit); good += int(hit.sum())
        if hit.any(): depth += keep[j[np.argmax(hit)]] + 1
        else: none += 1
    print('ML-DSA-%s: keys that pass %.4f of %d; challenges that pass the filter %.3f; pairs in a list %.0f, of which pass %.3f; lists of 32 with no pair %d of %d; mean rank of the second challenge %.1f'
          % (n, ok / K, K, kept / 32 / lists, pairs / lists, good / pairs, none, lists, depth / (lists - none)))
