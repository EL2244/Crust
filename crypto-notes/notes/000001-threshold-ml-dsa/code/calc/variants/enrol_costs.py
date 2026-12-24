#!/usr/bin/env python3
# Bytes of resharing by enrolled pads: the plain form, the linked forms, and pairs with no pad. Run: python3 enrol_costs.py
# Controls: the Merkle formula against a count, the chance of 2^-61.4 that 19 given pieces of 160 lie among the 26 closed ones of sealed shares, and the stored row for Graupel's resharing.
# The header of a deal, about 0.2 kB beside its flags, is not counted.
import json, math, os, random
from math import comb, log2, ceil, lgamma
q = 8380417; P = 240 * q * 2**13 + 1
GQ = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
SHARES = {  # name: [(values, prime)]
 's1 (1,280)': [(1280, q)],
 'mod q (2,816)': [(2816, q)],
 'unaided Moulin': [(5895, P), (1280, q)],
 'helped Moulin': [(2944, P), (1280, q)],
 'Graupel': [(15360, p) for p in GQ]}
CT, SIG, SALT, VK = 1568, 3309, 32, 1952
def fields(N, R): return 1 + 64 + 7 + VK + 1 + 8 * R + ceil(N / 8)   # in an enrolment: kind, hash of K, code, signing key, count and order numbers, flags
bits = lambda p: (p - 1).bit_length()
def lc(n, k): return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)
def miss(n, s, t): return 0.0 if n - s < t else math.exp(lc(n - s, t) - lc(n, t))   # t distinct leaves all miss s given ones
def siblings(n, t):
    tot, s = 0.0, 1
    while n % (2 * s) == 0: tot += n / s * (miss(n, s, t) - miss(n, 2 * s, t)); s *= 2
    return tot + n / s * miss(n, s, t)            # the top node hashes n/s subtree roots
def count_siblings(n, t, rng):
    on, tot = set(rng.sample(range(n), t)), 0
    while n > 1:
        tot += sum(1 for i in on if i ^ 1 not in on); on = {i >> 1 for i in on}; n //= 2
    return tot
def escape(n, kap, t):                            # log2 of the chance that t columns miss more than (n - kap)/2 bad ones
    e = (n - kap) // 2
    return (lc(n - e - 1, t) - lc(n, t)) / math.log(2) if n - e - 1 >= t else -1e9
def plan(share, trees, lam, h, opens, n, ell):
    """least t with escape below 2^-lam, when each tree bears opens*t columns"""
    lo = None
    for t in range(8, n // 2):
        kap = ell + opens * t
        if n < kap + 2 * ell: return None
        if escape(n, kap, t) <= -lam: lo = t; break
    if lo is None: return None
    t = lo; kap = ell + opens * t
    col = sum(ceil(L / ell) * bits(p) for L, p in share) / 8
    U = sum(kap * ceil((max(lam, 128) + log2(n) + log2(len(share))) / log2(p)) * bits(p) for L, p in share) / 8
    sib = siblings(n, t) * h
    return dict(n=n, ell=ell, t=t, kap=kap, col=col, U=U, tree=t * (col + SALT) + sib, proof=trees * (t * (col + SALT) + sib) + U + h + t * SALT + sib)
def lengths(share, cap=50000):
    """code lengths: subgroups, or up to four cosets of one; Graupel's primes are 1 modulo 197,120"""
    if share[0][1] in GQ: return [n for n in range(2048, cap, 256) if 197120 % n == 0]
    return [c * 2**a for a in range(8, 15) for c in (2, 3) if c * 2**a <= min(cap, 32768)]
def best(share, trees, lam, h, opens=2):
    out = None
    for n in lengths(share):
        for ell in [16, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096]:
            r = plan(share, trees, lam, h, opens, n, ell)
            if r and (out is None or r['proof'] < out['proof']): out = r
    return out
size = lambda share: sum(L * bits(p) for L, p in share) / 8
def run(name, N, lam, h, roots=3, low=False, posts=1):
    f = (N - 1) // 3; T = f + 1 if low else N - f; sh = SHARES[name]; r = best(sh, N + T + 1, lam, h)       # pad trees, own trees, the successor
    r.update(N=N, f=f, T=T, enrol=N * (CT + roots * h) + CT + SIG + fields(N, roots), offs=(N - T + 1) * size(sh))
    r['deal'] = r['offs'] + r['proof'] + h + ceil(N / 8) + posts * SIG   # the form with a public coin has two posts
    r['later'] = r['deal'] - (T - 1) * r['tree']
    r['board'] = N * r['enrol'] + T * r['deal']      # what a verifier reads; N deals are posted if nobody holds back
    r['kept'] = r['offs'] + N * T * h + T * ceil(N / 8)
    r['hashed'] = (N + T + 2) * r['n'] * (r['col'] + SALT + 2 * h)      # bytes that a dealer hashes
    return r
def linked(name, N, lam, johnson, work=0, roots=3, extra=0, fix=None):
    """the linked form: one tree for a candidate's own copies, one value at a random point for each pair"""
    f = (N - 1) // 3; T = N - f; sh = SHARES[name]; h = lam // 4; out = None
    for n in lengths(sh):
        for ell in [32, 48, 64, 96, 128, 160, 192, 256, 320, 384, 428, 512, 640, 704, 856, 960, 1100, 1280, 1408, 1474, 1536, 1920, 1965, 2200, 2560, 3072, 3840, 5120]:
            for mm in ((8, 20, 64) if johnson else (0,)):
                if fix and fix != (n, ell, mm): continue
                for t in range(8, 400):
                    D = ell + 2 * t + 12 + extra - 1                       # 12 bounds each extension degree
                    if D >= n - 2: t = None; break
                    if johnson:
                        A = ceil((1 + 1 / (2 * mm)) * math.sqrt(n * D)); E = 8 / 3 * n * n * (mm + .5)**3 / D; L = (n * (A - D)) // (A * A - n * D)
                    else: A, E, L = n - (n - D - 1) // 2, n, 1
                    if A > n or A <= D + ell: t = None; break
                    if (lc(A - 1, t) - lc(n, t)) / math.log(2) <= -(lam - work): break
                else: t = None
                if not t: continue
                m = [ceil(Lp / ell) for Lp, p in sh]; err = len(sh) * max(E, 2 * 128 * L * L * (D + max(m)))
                e = [ceil((lam + log2(err)) / log2(p)) for Lp, p in sh]
                if max(e) > 12: continue
                col = sum(a * bits(p) for a, (Lp, p) in zip(m, sh)) / 8; ext = sum(a * bits(p) for a, (Lp, p) in zip(e, sh)) / 8; ph = siblings(n, t) * h
                own = t * min(N * col + SALT, T * (col + SALT) + (N - T) * h) + ph
                deal = (f + 1) * size(sh) + N * (t * (col + SALT) + ph) + own + t * (col + 2 * SALT) + ph + h + ext + (D + 1) * ext + ceil(N / 8) + SIG
                enrol = N * (CT + roots * (h + ext)) + roots * h + CT + SIG + fields(N, roots)
                if out is None or deal < out['deal']: out = dict(deal=deal, enrol=enrol, n=n, ell=ell, mm=mm, t=t, e=e, D=D, col=col, ext=ext, T=T, L=L)
    return out
def stranger(r, lam, pieces, work):
    """bytes that a pair with no pad adds: cut-and-choose over seeded encapsulations"""
    h = lam // 4; out = None
    for c in range(8, 140):
        for lp in range(c // 2 + 1, c):
            if (lc(c, c - lp + 1) - lc(pieces, c - lp + 1)) / math.log(2) > -(lam - work): continue
            by = c * (CT + h + r['ext'] + 32) + (c - lp) * r['col'] * (r['D'] + 1) / lp + siblings(pieces, c) * 32 + lp * r['ext'] + 2 * h
            if out is None or by < out[0]: out = (by, c, lp)
    return out
def sealed(share, free, pieces=160, closed=26, need=8):
    """sealed shares (ideas/walls/handover.md), bytes from a dealer for one new party: a seed for each opened encapsulation, a ciphertext for each closed one,
    and corrections of an eighth of the share, which put the pieces on a code where the opened ones and any 8 more give the share. A given share needs 26 of them.
    As with offsets, T - 1 points of a deal are free, and a share that the pieces fix needs 18. The test of the pieces is not counted."""
    return (pieces - closed) * 32 + closed * CT + (closed - need * free) * sum(ceil(L / need) * bits(p) for L, p in share) / 8
if __name__ == '__main__':
    rng = random.Random(1)
    c = sum(count_siblings(2048, 190, rng) for _ in range(400)) / 400
    print('control Merkle: formula %.1f, count %.1f; wrong size %.1f' % (siblings(2048, 190), c, siblings(4096, 190)))
    assert abs(c - siblings(2048, 190)) < 3 < abs(c - siblings(4096, 190))
    one, two = (sealed(SHARES['unaided Moulin'], x) for x in (1, 0)); f = lambda N: (N - 1) // 3
    print('sealed shares, the seals alone for unaided Moulin: %.0f kB for each of T - 1 new parties, %.0f for each other; %s MB at 25, 37, 100' % (one / 1e3, two / 1e3, ', '.join('%.2f' % (((N - f(N) - 1) * one + (f(N) + 1) * two) / 1e6) for N in (25, 37, 100))))
    g = 64 + 1568 * 25 + 32 * 16 + size([(15400, p) for p in GQ]) * 9
    rows = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../benchmarks/rows/graupel.jsonl')).read().splitlines()
    stored = next(r['value'] for r in map(json.loads, rows) if r['id'] == 'graupel#bytes-reshare-t17-n25-f16')
    print('control Graupel resharing at 17 of 25, within 0.1%% of the row bytes-reshare of benchmarks/rows/graupel.jsonl: %d; with one share less it is not' % g)
    assert abs(g / stored - 1) < 0.001 < abs((g - size([(15400, p) for p in GQ])) / stored - 1)
    for lam, h, low, tag in [(128, 32, False, ''), (192, 48, False, ''), (64, 32, False, ' (public coin)'), (128, 32, True, ' (sharing at degree f, f + 1 deals)'), (192, 48, True, ' (sharing at degree f, f + 1 deals)')]:
        print('\nsoundness 2^-%d, %d-byte hashes%s; kB unless said' % (lam, h, tag))
        print('%-14s %4s %6s %5s %4s %7s %8s %8s %8s %8s %9s %8s %9s' % ('share', 'N', 'n', 'ell', 't', 'enrol', 'offsets', 'proof', 'deal', 'retry', 'board MB', 'kept', 'hash MB'))
        for name in (SHARES if not low else ['mod q (2,816)', 'helped Moulin']):
            for N in (25, 37, 100):
                r = run(name, N, lam, h, 3, low, 2 if 'coin' in tag else 1)
                print('%-14s %4d %6d %5d %4d %7.1f %8.0f %8.0f %8.0f %8.0f %9.1f %8.0f %9.1f' % (name, N, r['n'], r['ell'], r['t'], r['enrol'] / 1e3, r['offs'] / 1e3, r['proof'] / 1e3, r['deal'] / 1e3, r['later'] / 1e3, r['board'] / 1e6, r['kept'] / 1e3, r['hashed'] / 1e6))
    print('\nlinked forms: one code for each share, chosen at 37 parties; enrolment and deal in kB at 25, 37, 100')
    for lam in (128, 192):
        for name in ('s1 (1,280)', 'mod q (2,816)', 'unaided Moulin', 'Graupel'):
            for johnson, work in ((False, 0), (True, 0), (True, 16)):
                x = linked(name, 37, lam, johnson, work); rs = [linked(name, N, lam, johnson, work, fix=(x['n'], x['ell'], x['mm'])) for N in (25, 37, 100)]
                print('%d %-14s %-8s work %2d: %s | read MB %s | n %d ell %d t %d m\' %d e %s list %d' % (lam, name, 'Johnson' if johnson else 'unique', work, '; '.join('%.0f + %.0f' % (r['enrol'] / 1e3, r['deal'] / 1e3) for r in rs),
                      '; '.join('%.0f' % ((N * r['enrol'] + r['T'] * r['deal']) / 1e6) for N, r in zip((25, 37, 100), rs)), x['n'], x['ell'], x['t'], x['mm'], x['e'][:2], x['L']))
    print('\ncolumns opened in each tree at 2^-128, linked (code chosen at 37) over plain (at 25): ' + '; '.join('%s %d/%d' % (nm, linked(nm, 37, 128, True)['t'], run(nm, 25, 128, 32)['t']) for nm in ('s1 (1,280)', 'mod q (2,816)', 'unaided Moulin', 'Graupel')))
    print('an approval (kind, point, length; hash of K, name of the source, order number, thresholds, a 64-byte hash for each named post; signature), kB at 25, 37, 100: ' + '; '.join('%.1f' % ((7 + 64 + 64 + 8 + 4 + 64 * N + SIG) / 1e3) for N in (25, 37, 100)))
    print('\nstrangers, on the Johnson form with 16 bits of work: kB a pair; MB a deal beside f strangers; MB a deal with all pairs sealed')
    c = (lc(26, 19) - lc(160, 19)) / math.log(2); print('control: 19 of 26 closed among 160 (sealed shares, 2^-61.4): 2^%.1f' % c); assert abs(c + 61.4) < .1
    for lam in (128, 192):
        for name in ('s1 (1,280)', 'mod q (2,816)', 'unaided Moulin', 'Graupel'):
            for pieces in (2048, 8192):
                extra = 0
                for _ in range(4):
                    x = linked(name, 37, lam, True, 16, extra=extra); by, cl, lp = stranger(x, lam, pieces, 16); extra = lp * max(x['e'])
                rs = [linked(name, N, lam, True, 16, extra=extra, fix=(x['n'], x['ell'], x['mm'])) for N in (25, 37, 100)]
                tree = lambda r: r['t'] * (r['col'] + SALT) + siblings(r['n'], r['t']) * lam // 4
                print('%d %-14s %d pieces, %d closed, %d chunks: %.0f | %s | %s' % (lam, name, pieces, cl, lp, by / 1e3, '; '.join('%.2f' % ((r['deal'] + (N - 1) // 3 * by) / 1e6) for N, r in zip((25, 37, 100), rs)),
                      '; '.join('%.1f' % ((r['deal'] + N * by + r['T'] * siblings(r['n'], r['t']) * lam / 4) / 1e6) for N, r in zip((25, 37, 100), rs))))
