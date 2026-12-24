#!/usr/bin/env python3
# entries.py search > entries.txt : writes the level lists, those of the pages and those that it finds at a given coding time
# entries.py check : the error of every round of every entry with folded rows in entries.txt, in exact arithmetic, with mean bytes and coding time
# A level is R, k, n, t, bits at folds, bits at points, samples, bits at samples or seeds, pairs of seeds.
import os, sys
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
from math import ceil, comb, isqrt, lgamma, log, log2
from multiprocessing import Pool
lg = lambda n: (n - 1).bit_length()
def L2(x): x = Fr(x); a, b = (max(0, v.bit_length() - 60) for v in (x.numerator, x.denominator)); return log2(x.numerator >> a) + a - log2(x.denominator >> b) - b
johnson = lambda n, A, k: 1 if 2 * A >= n + k else n * (A - k + 1) // (A * A - n * (k - 1))
points = lambda n, A, t: ((A - 1) * (Fr(1, n) + Fr(1, 2**64)))**t
def agreement(n, t, g, lam, extra, exact):
    """The largest A at which the draw of points errs by at most 2^(g - lam)."""
    A = int(n * 2**((g - lam) / t)) + 1
    if not exact: return A - 1
    while points(n, A, t) + extra > Fr(2**g, 2**lam): A -= 1
    return A
def root_up(x, i):
    u = max(1, int(2**(L2(x) / i)))
    while u**i < x: u += 1
    return u
def bad_folds(kind, R, k, n, A):
    """A bound on the bad challenges of a fold, the roots of its sum round included, and the list size; None if no case applies."""
    if A > n: return None
    if kind == 'unique': return (n + 2, 1) if 2 * A >= n + k else None
    if A * A <= n * (k - 1): return None
    L = johnson(n, A, k)
    if kind == 'cube-root':   # Lemma S16.1 (c) of notes/quantum-proofs/quantum-ledger-reductions-set.md, with the square root rounded down in the first term and up in the second
        s = Fr(A, n)**3; h = s - Fr(k - 1, n)
        if h <= 0 or A >= n: return None
        r = Fr(isqrt(A**3 * n * 4**40), n * n * 2**40); return ceil(n * (1 - r) / h + 2 / (h * (Fr(A, n) - r - Fr(1, 2**40)))) + 2 * L, L
    if kind == 'lists':   # case (j) of the same lemma
        if A * A <= k * n: return None
        m = max(3, int(1 / (2 * (A / (k * n)**.5 - 1))))
        while (2 * m * A)**2 < (2 * m + 1)**2 * k * n: m += 1
        return isqrt((2 * m + 1)**14 * n**7 // (9 * 2**14 * k**3)) + 1 + 2 * L, L
    best = None; lo = isqrt(n * (k - 1)) + 1; l = R + lg(k)   # values and slopes, with R + 3 samples
    for f in range(1, 24):
        j = (A - lo) * f // (24 * (R - 1)); a = A - (R - 1) * j
        if j < 1 or a < k + (R + 1) * j: continue
        x = johnson(n, a, k)**3 * (l - 1)**(R + 3)
        if x >= 2**128: continue
        D = ceil((x * (3 / R)**R)**(1 / (R + 3))); e = D + 1 + (n - a) // (j + 1) + 2 + root_up(Fr(x, D**3), R) + R - 1
        if not best or e < best: best = e
    return best and (best, 1)
LC = lambda a, b: (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)
def siblings(t, n):
    u = lambda x: x * (1 - (1 - 1 / x)**t); s = 0; m = n
    while m > 1: s += 2 * u((m + 1) // 2) - u(m) - (m & 1) * (1 - (1 - 1 / m)**t); m = (m + 1) // 2
    return s, u(n)
def price(kind, first, last, R, k, n, t, gf, gq, samples, gz, seeds):
    """Mean bytes and seconds, at the unit costs of the page on the shorter block proof."""
    w = 32 if kind == 'lists' else 16; col = 512 if first else w << R; s, u = siblings(t, n); sl = kind == 'multipliers'
    by = 32 + u * col + 32 * s + 2 * w * R + (R * (gf + 8) + gq + 8) / 8 + w * samples * (R + 1 if sl else 1) + (gz + 8) / 8 * bool(samples or seeds) + w * (k * last + (k + seeds - 1) * bool(seeds))
    sec = n * ((-(-col // 88) + 1) * 33e-9 + max(col // 4, 32) * log2(k) * .097e-9) + 33e-9 * (2**gq + R * 2**gf + 2**gz) + samples * k * col / 4 * .2e-9 * (1 if first else 3)
    return by, sec
def pareto(o):
    o.sort(key=lambda x: x[:2]); r = []
    for x in o:
        if not r or x[1] < r[-1][1] - 20: r.append(x)
    return r
@lru_cache(None)
def options(kind, lam, first, last, R, k, cap):
    o = []; q = 256 if kind == 'lists' else 128; bits = lambda e: max(4, ceil(log2(e) + lam - q + 1e-9))
    for n in (c << e for e in range(max(0, lg(k) - 4), 23) for c in range(16, 32, 1 if first else 2)):
        if n < 2 * k: continue
        if price(kind, first, last, R, k, n, 1, 0, 0, 0, 0, 0)[1] > cap: break
        for gq in range(12, 26):
            if 33e-9 * 2**gq > cap / 2: break
            if kind == 'multipliers' and last:
                for t in range(7, 30):
                    A = agreement(n, t, gq, lam, 0, False)
                    if A < k + 8 or 2 * A > n: continue
                    r = next((r for r in range(1, min((A - k - 1) // 3, 99) + 1) if (r + 1) * (R - 128) + LC(n, k + 2 * r + 1) - LC(A - r - 1, k + r) < 8 - lam - .01), 0)
                    if r: lv = (R, k, n, t, max(4, lam - 128) + 1, gq, 0, 8, r + 1); by, s = price(kind, first, last, *lv); o.append((s, by, (lv,))); break
                continue
            least = (n + k) / 2 / n if kind == 'unique' else (k / n)**(1 / 3 if kind == 'cube-root' else 1 / 2); t0 = int((lam - gq) / -log2(least)) + 1
            for t in range(t0, t0 + (2 if kind == 'unique' else 5)):
                b = bad_folds(kind, R, k, n, agreement(n, t, gq - .002, lam, 0, False))
                if not b or bits(b[0]) > (26 if lam == 130 else 24): continue
                gf = bits(b[0]); val = kind in ('lists', 'cube-root') and not first
                sm, gz = (R + 3 + 3 * first, gf) if kind == 'multipliers' else (1, bits(max(1, comb(b[1], 2)) * (R + lg(k)))) if val else (0, 0)
                lv = (R, k, n, t, gf, gq, sm, gz, 0); by, s = price(kind, first, last, *lv)
                if first and b[1] > 1: g = max(4, lam - 128 + lg(2 * b[1])); s += 550 * 33e-9 * 2**g; by += 550 * g / 8   # the rounds before the folds
                o.append((s, by, (lv,)))
    return pareto(o)
def search(kind, lam, k0, cap):
    best = None
    for depth in range(1, 6):
        for Rs in product((2, 3, 4, 5) if kind == 'lists' else (3, 4, 5), repeat=depth):
            kl = -(-k0 >> sum(Rs))
            if not 16 <= kl <= (900 if kind == 'multipliers' else 2400) or list(Rs) not in (sorted(Rs), sorted(Rs)[::-1]): continue
            o = [(0, 0, ())]
            for l in range(depth, -1, -1):
                p = options(kind, lam, l == 0, l == depth, Rs[l - 1] if l else 7, kl << sum(Rs[l:]), cap)
                o = pareto([(a[0] + b[0], a[1] + b[1], a[2] + b[2]) for a in p for b in o if a[0] + b[0] <= cap])
            if o and (not best or o[-1][1] < best[1]): best = o[-1]
    return best[2]
def check(kind, lam, lv):
    """The least bits of a round, the list size at level 0, mean bytes and seconds."""
    q = 2**(256 if kind == 'lists' else 128); least = 999; by = 512 + 2 + 12 / 8; sec = 0; up = 0
    for l in range(len(lv) - 1, -1, -1):
        R, k, n, t, gf, gq, sm, gz, seeds = lv[l]; A = agreement(n, t, gq, lam, Fr(up, q), True); e = [(points(n, A, t) + Fr(up, q)) / 2**gq]
        if seeds:
            r = seeds - 1; assert k + 3 * r < A <= n; L = 1; e += [Fr(2**R, q)**seeds * comb(n, k + 2 * r + 1) / comb(A - seeds, k + r) / 2**gz, Fr(2, q) / 2**gf]
        else:
            E, L = bad_folds(kind, R, k, n, A); e.append(Fr(E, q) / 2**gf)
            if kind == 'multipliers': assert sm == R + 3 + 3 * (l == 0) and gz >= gf and l + 1 < len(lv)
            elif L > 1 and l: assert sm == 1; e.append(Fr(comb(L, 2) * (R + lg(k)), q) / 2**gz)
        assert not l or lv[l - 1][1] == k << R
        least = min(least, *(-L2(x) for x in e)); up = L; b, s = price(kind, l == 0, l + 1 == len(lv), *lv[l]); by += b; sec += s
    if L > 1: sec += 550 * 33e-9 * 2**max(4, lam - 128 + lg(2 * L))
    return least, L, by, sec

def shape(slots, places):
    a = min(7, lg(slots)); b = 15 - a
    if slots & (slots - 1): a, b = 4, 10   # groups of 16 slots
    return a, b, -(-slots >> a) * -(-places >> b)
BASE, W = {128: 127572, 256: 140372, 512: 165972}, {128: 66211, 256: 72411, 512: 84811}   # places of a slot, by K
def listed():
    """The entries of Section S2 of notes/systems/flat-ledger-theorems-details.md, and the seven formats of set W."""
    S2 = {16: [(7,35328,589824,104,8,21),(3,4416,65536,106,5,20),(3,552,4096,118,4,20)], 128: [(7,281600,2359296,114,10,21),(4,17600,294912,104,7,21),(4,1100,18432,105,4,20)],
          1024: [(7,2252800,18874368,110,13,24),(4,140800,2359296,101,10,24),(4,8800,147456,101,6,24),(3,1100,8192,113,4,24)]}
    for n, lv in S2.items(): yield 'base-%d' % n, 'unique', 116, shape(n, BASE[256]), [x + (0, 0, 0) for x in lv]
    J = {16: (18176,13,[(39,63,18),(112,42,16),(448,31,16)]), 32: (36352,13,[(69,62,18),(288,39,17),(896,31,16),(4064,24,16)]), 64: (72704,13,[(137,61,20),(512,40,18),(1952,30,18),(7376,24,18)]),
         128: (144896,14,[(284,46,22),(1136,33,19),(9088,23,20),(36352,19,21)]), 256: (290816,15,[(108,65,20),(464,40,20),(1472,31,20),(5552,25,18),(28000,20,18)]),
         512: (581632,16,[(108,63,22),(464,40,20),(1776,30,20),(8112,23,21),(28000,20,18)]), 1024: (1159168,17,[(114,61,23),(432,40,22),(1600,30,22),(8080,23,21),(23056,20,21)])}
    for n, (k, c, lv) in J.items():
        yield 'w-%d' % n, 'lists', 134, (4, 10, 71) if n == 16 else shape(n, W[256]), [(3 if l else 7, k >> 3 * l, m << c - 3 * l, t, 4, g, int(l > 0), 4 * (l > 0), 0) for l, (m, t, g) in enumerate(lv)]
def wanted(sec):
    """name, kind, lambda, slots, places, seconds. The times are those of the listed entries, scaled by the size of the table or interpolated."""
    b = lambda n: sec['base-%d' % n]; w = lambda n: sec['w-%d' % n]
    for n in (16, 128, 1024):
        yield 'cube-%d' % n, 'cube-root', 116, n, BASE[256], b(n)
        yield 'mult-%d' % n, 'multipliers', 116, n, BASE[256], b(n)
        yield 'w-half-%d' % n, 'unique', 129, n, W[256], b(n)
        for K in (128, 512):
            yield 'base-k%d-%d' % (K, n), 'unique', 116, n, BASE[K], b(n) * BASE[K] / BASE[256]
            yield 'w-k%d-%d' % (K, n), 'lists', 134, n, W[K], w(n) * W[K] / W[256]
    for n, lo, hi in ((32, 16, 128), (64, 16, 128), (256, 128, 1024), (512, 128, 1024)):
        yield 'base-%d' % n, 'unique', 116, n, BASE[256], b(lo) * (b(hi) / b(lo))**(log2(n / lo) / 3)
    for n in (16, 128):
        yield 'cube-%d-long' % n, 'cube-root', 116, n, BASE[256], b(n) * 1.5
        yield 'mult-%d-long' % n, 'multipliers', 116, n, BASE[256], b(n) * 1.5
    yield 'w-912', 'lists', 134, 912, W[256], w(1024)
    yield 'w-80', 'lists', 134, 80, W[256], w(128)
    yield 'w-80-short', 'lists', 134, 80, W[256], w(128) / 3
    yield 'w-128-short', 'lists', 134, 128, W[256], w(128) / 3
    yield 'w-128-long', 'lists', 134, 128, W[256], w(128) * 5 / 3
    for n in (16, 128, 1024):   # the middle set grinds 20 to 26 bits at each fold of level 0, and takes a longer time
        yield 'middle-%d' % n, 'unique', 130, n, 161553, b(n) * 2.4
        yield 'pins-%d' % n, 'lists', 134, n, 72654, w(n)
def found(x): name, kind, lam, n, places, sec = x; a, b, u = shape(n, places); return name, kind, lam, (a, b, u), search(kind, lam, u << a + b - 6, sec)
def line(name, kind, lam, sh, lv):
    least, L, by, sec = check(kind, lam, lv); assert least >= lam, (name, least)
    return '%s %s %d %d %d %d %d %s' % (name, kind, lam, sh[0], sh[1], lv[0][1] >> sh[0] + sh[1] - 6, L, ' '.join(','.join(map(str, x)) for x in lv))
if __name__ == '__main__':
    if sys.argv[1:] not in (['check'], ['search']): sys.exit('usage: entries.py check|search')
    if sys.argv[1] == 'search':
        print('# name, protocol, bits, a, b, units, list size at level 0, levels (entries.py)'); sec = {}
        for e in listed(): print(line(*e)); sec[e[0]] = check(e[1], e[2], e[4])[3]
        with Pool(int(os.environ.get('JOBS', 4))) as p:
            for e in p.imap(found, wanted(sec)): print(line(*e), flush=True)
    else:
        for s in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'entries.txt')):
            x = s.split()
            if x[0][0] == '#' or x[1] == 'one-row': continue
            lam, a, b, u, L0 = map(int, x[2:7]); lv = [tuple(map(int, y.split(','))) for y in x[7:]]; least, L, by, sec = check(x[1], lam, lv)
            assert least >= lam and L <= L0 and lv[0][1] >= u << a + b - 6, x[0]
            print('%s: least bits %.2f of %d, list %d, opening %.1f kB, coding time %.2f s' % (x[0], int(least * 100) / 100, lam, L, by / 1e3, sec))
