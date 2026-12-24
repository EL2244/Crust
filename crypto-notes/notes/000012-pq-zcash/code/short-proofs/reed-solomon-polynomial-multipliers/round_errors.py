#!/usr/bin/env python3
"""round_errors.py [FILE]: the errors of three rounds (multipliers, zeta, points) for every parameter set of FILE
(default parameter_sets.jsonl), and their ranges by family.
Exact integers and fractions; floats appear only when a logarithm is printed. Verdicts are integer comparisons.

Fields of a set: family, lam (target bits); n committed points, dom queried points, k, w, e, r, A, s;
eta, c: the challenge survives nu conditions with probability at most c eta^(s nu); eps2: error of a coin drawn with z;
k2, wt: degree bound of the last polynomial and cleared degree of the last equation; second: [H, beta, extra, |F0|], or
zeta: a given error of that round; codim: linear algebra passes k2 - codim points; points: law of the queries;
merge: error of the coin that merges the final equations; m1, mz, mq: factor on each round (grinding, rejection, unions);
fq: fractional grinding bits at the points; slack: the target is slack * 2^-lam; direct: direct test;
short: the set uses the threshold for short agreement sets with the exact count over strata."""
import sys, json, os
from fractions import Fraction as Fr
from math import comb, isqrt, log2
from multiprocessing import Pool
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)

def size(s):
    """'2^64', '2^192-2^128', '3^20*2^7' or a decimal -> int"""
    s = str(s)
    assert all(c in '0123456789^+-*()' for c in s), s
    return int(eval(s.replace('^', '**')))

def frac(s):
    a, _, b = str(s).partition('/')
    return Fr(size(a), size(b or 1))

def lg(x):
    """log2 of a positive Fraction or int, from the top 80 bits of each side"""
    x = Fr(x)
    def l(a):
        b = a.bit_length()
        return log2(a >> (b - 80)) + (b - 80) if b > 80 else log2(a)
    return l(x.numerator) - l(x.denominator)

def le_pow2(x, e):
    """x <= 2^(-e) for a Fraction x and a rational e, by integers only"""
    e = Fr(str(e)) if isinstance(e, float) else Fr(e)
    a, b = e.numerator, e.denominator
    cmp = lambda n, d, a: (n << a) <= d if a >= 0 else n <= (d << -a)
    if cmp(x.numerator, x.denominator, -(-a // b)): return True       # below 2^-ceil(e)
    if not cmp(x.numerator, x.denominator, a // b): return False      # not below 2^-floor(e)
    return cmp(x.numerator ** b, x.denominator ** b, a)

def eps_long(n, k, r, A, p):
    """multipliers of degree at most r; p bounds the chance of r+1 conditions"""
    return p * Fr(comb(n, k + 2 * r + 1), comb(A - r - 1, k + r))

def eps_short(n, k, e, r, A, Q):
    """multipliers of degree below e, uniform coins, r <= 2e-2; each term rounded up to a multiple of Q^-(r+1) 2^-64"""
    N, top = k + e - 1, r + 1
    up = lambda a, b: -(-(a << 64) // b)
    tot = up(comb(n, N + top), comb(A - top, N)); C = comb(n, k + 1); D = comb(A - 1, k); acc = 0
    for om in range(0, r - e + 1):               # C = C(n, k+3om+1), D = C(A-2om-1, k+om)
        acc = acc * Q + up(C, D)
        a = k + 3 * om + 1; C = C * (n - a) * (n - a - 1) * (n - a - 2) // ((a + 1) * (a + 2) * (a + 3))
        u, v = A - 2 * om - 1, k + om; D = D * (u - v) * (u - v - 1) * (u - v - 2) // (u * (u - 1) * (v + 1))
    return Fr(tot + acc * Q, Q ** top << 64)

def list_bound(n, a, b):
    """number of fraction tuples that fit a of n points and pairwise share at most b points: counting, mixed with Johnson"""
    J = lambda n, a, b: n * (a - b) // (a * a - n * b) if a * a > n * b else None
    best = comb(n, b + 1) // comb(a, b + 1)
    for j in range(0, b + 1):
        x = J(n - j, a - j, b - j)
        if x: best = min(best, comb(n, j) * x // comb(a, j))
    return best

def queries(P): return sum(t for _, t in P[1:])

def q_err(P, n, p, exact):
    """chance that all points fall in a set of p points: a bound by the inequality of means, or the exact maximum"""
    p = min(p, n) if exact else p
    if P[0] == 'independent': return Fr(p, P[1][0]) ** P[1][1]
    if P[0] == 'distinct': return Fr(comb(p, P[1][1]), comb(*P[1]))
    if P[0] == 'two':                            # two strata, several distinct points in each
        (n1, t1), (n2, t2) = P[1:]
        return max(Fr(comb(x, t1) * comb(min(p - x, n2), t2), comb(n1, t1) * comb(n2, t2)) for x in range(0, min(n1, p) + 1))
    st = sorted(x for x, c in P[1:] for _ in range(c)); t = len(st); x = Fr(1)
    if not exact:
        for y in st: x *= Fr(p, t * y)
        return min(Fr(1), x)
    for i, y in enumerate(st):                   # water filling, smallest stratum first
        a = min(y, p // (t - i)); p -= a; x *= Fr(a, y)
    return x

def run(sh):
    n, dom, k, e, r, A, s, k2, P = (sh[x] for x in ('n', 'dom', 'k', 'e', 'r', 'A', 's', 'k2', 'points'))
    g = lambda x, d: frac(sh.get(x, d))
    lam, sl, eta = Fr(str(sh['lam'])), g('slack', 1), g('eta', 1)
    assert r <= 2 * e - 2 and A >= k + e + r
    if e <= r:
        assert eta.numerator == 1
        e1 = eps_short(n, k, e, r, A, eta.denominator ** s)
    else: e1 = eps_long(n, k, r, A, g('c', 1) * eta ** (s * (r + 1)))
    if 'eps2' in sh: e1 += list_bound(dom, A, k + 2 * r - 1) * g('eps2', 0)
    ez = g('zeta', 0)
    if 'second' in sh: H, beta, extra, F0 = sh['second']; ez = Fr(H + beta * r - 1 + extra, size(F0))
    fr = lambda i: g('fq', 0) if i == 'q' else 0
    bits = lambda x, i: -lg(x * g('m' + i, 1)) + float(fr(i))
    ok = lambda x, i: le_pow2(x * g('m' + i, 1) / sl, lam - fr(i))
    Th = max(A - 1, sh['wt']); eq = q_err(P, dom, Th, False) + g('merge', 0)
    o = dict(Th=Th, t=queries(P), e1=bits(e1, '1'), z=bits(ez, 'z') if ez else None, q=bits(eq, 'q'),
             low=[x for x, y in (('eps1', ok(e1, '1')), ('zeta', not ez or ok(ez, 'z')), ('points', ok(eq, 'q'))) if not y],
             qJ=bits(q_err(P, dom, max(isqrt(k * dom - 1) + 1, k2), False), 'q'),
             p0=k2 - sh['codim'], a0=bits(q_err(P, dom, k2 - sh['codim'], True), 'q'))
    if sh.get('direct'):
        T2 = max(k + r, -(-(A - 1 + k) // 2)) - 1; e2 = q_err(P, dom, T2, True) + g('merge', 0)
        o.update(T2=T2, q2=bits(e2, 'q'), ok2=ok(e2, 'q'))
    o['Tu'], o['qu'] = (o['T2'], o['q2']) if sh.get('short') else (Th, o['q'])
    return o

FAMILY = ['one oracle', 'last level of folding', 'several responses', 'direct', 'shared z', 'shared z, Theorem 1(a) only',
          'short multipliers', 'fractions kept', 'early coin', 'blocks', 'r = 0']
def f(x, w, d=1): return '%*s' % (w, '-') if x is None else '%*.*f' % (w, d, x)
def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'parameter_sets.jsonl')
    sets = [json.loads(l) for l in open(path)]
    with Pool() as p: res = p.map(run, sets, 1)
    fam = None
    for sh, o in zip(sets, res):
        if sh['family'] != fam:
            fam = sh['family']
            print('\n## %d %s' % (fam, FAMILY[fam - 1]))
            print('%6s %9s %5s %5s %2s %4s %4s %5s %5s %5s %3s | %7s %6s %6s | %7s | %5s %6s | %5s %6s' % ('lam', 'n', 'k', 'w', 's', 'e', 'r',
              'A', 'k2', 'Theta', 't', 'eps1', 'zeta', 'points', 'Johnson', 'p0', 'cheat', 'short', 'points'))
        print('%6s %9d %5d %5d %2d %4d %4d %5d %5d %5d %3d | %s %s %s | %s | %5d %s | %5s %s %s' % (sh['lam'], sh['dom'],
          sh['k'], sh['w'], sh['s'], sh['e'], sh['r'], sh['A'], sh['k2'], o['Th'], o['t'], f(o['e1'], 7, 2), f(o['z'], 6), f(o['q'], 6, 2), f(o['qJ'], 7),
          o['p0'], f(o['a0'], 6), o.get('T2', '-'), f(o.get('q2'), 6, 2), 'LOW:' + ','.join(o['low']) if o['low'] else 'ok'))
    print('\n## ranges over the sets with a target of at most 132 bits')
    for fam in dict.fromkeys(sh['family'] for sh in sets):
        al = [(sh, o) for sh, o in zip(sets, res) if sh['family'] == fam]; v = [x for x in al if x[0]['lam'] <= 132]
        rg = lambda h, d: '%.*f-%.*f' % (d, min(h(*x) for x in v), d, max(h(*x) for x in v))
        print('%2d %-40s %3d of %3d sets | Theta/k %-10s | bits %-11s | Johnson %-10s | margin to the cheater %s' % (fam, FAMILY[fam - 1], len(v),
          len(al), rg(lambda s, o: o['Tu'] / s['k'], 2), rg(lambda s, o: o['qu'], 1), rg(lambda s, o: o['qJ'], 1), rg(lambda s, o: max(0, o['a0'] - o['qu']), 1)))
    low = [(sh, o) for sh, o in zip(sets, res) if o['low']]; saved = [x for x in low if x[0].get('short') and x[1]['ok2'] and x[1]['low'] == ['points']]
    print('\n%d sets; %d meet the target at Theta; %d more at the short threshold (%d with r = 0); %d miss it, by at most %.2f bit' % (len(sets),
      len(sets) - len(low), len(saved), sum(x[0]['r'] == 0 for x in saved), len(low) - len(saved),
      max([float(sh['lam']) - o['q'] for sh, o in low if (sh, o) not in saved] + [0])))
    print('''
eps1, zeta, points: -log2 of the round's error with its factor.   Theta = max(A-1, wt).
Johnson: bits at the points if only agreement above max(ceil sqrt(kn), k2) were excluded (no list or gap loss charged).
p0: points passed with honest rows and a false claim.   cheat: log2 hash calls for that.
short: the threshold max(k+r, ceil((A-1+k)/2)) - 1 of the direct test, with the exact count over strata.''')
if __name__ == '__main__': main()
