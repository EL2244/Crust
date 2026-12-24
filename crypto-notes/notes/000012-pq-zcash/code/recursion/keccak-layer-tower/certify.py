#!/usr/bin/env python3
# certify.py [files]: the bits of every round of each tower in tower/params, after grinding, from exact binomials. A tower passes if every round
# reaches lam + log2(16/15) and the side conditions hold (shape.py asserts them). Algebraic rounds of one kind are shown by their worst.
import glob, os, sys
from shape import *
def irreducible(t, mid):
    "Rabin's test for x^t + sum x^m + 1 over F_2"
    f = 1 << t | 1 | sum(1 << m for m in mid)
    def sq(x):
        x = int(bin(x)[2:], 4)
        while x >> t: h = x >> t; x ^= h << t; x ^= h; x = x ^ xor(h << m for m in mid)
        return x
    def xor(v):
        s = 0
        for y in v: s ^= y
        return s
    def unit(a):
        b = f
        while a:
            while b.bit_length() >= a.bit_length(): b ^= a << b.bit_length() - a.bit_length()
            a, b = b, a
        return b == 1
    x = 2; stops = {t // p for p in range(2, t + 1) if t % p == 0 and all(p % d for d in range(2, p))}
    for i in range(1, t + 1):
        x = sq(x)
        if (i in stops or i < 12 and 2 * i <= t) and not unit(x ^ 2): return False
    return x == 2
if __name__ == '__main__':
    for f in sys.argv[1:] or sorted(glob.glob(os.path.dirname(os.path.abspath(__file__)) + '/tower/params/*.txt')):
        tw, ls = parse(open(f).read()); T = tower(tw, ls, True); goal = tw['lam'] + SLACK - 1e-6; good = True; print(os.path.basename(f)[:-4], 'lam', tw['lam'])
        for i, (p, x) in enumerate(zip(ls, T)):
            worst = {}
            for c in x['rounds']:
                if c['got'] < worst.get(c['name'], (999,))[0]: worst[c['name']] = (c['got'], c['g'])
            good &= all(v[0] >= goal for v in worst.values()); note = ''
            if p['test'] == 'pin': ir = irreducible(p['t'], ints(str(p['mod']))); good &= ir; note += ' s0 %d' % eps_pin(int(x['n'] * (1 + p.get('slack', 0))), p)[1]
            if 'state' in x: good &= x['chained'] <= 200; note += ' chain %d rounds, state %.1f bits' % (x['chained'], x['state'])
            if 'tree_terms' in x: good &= sum(x['tree_terms']) <= 2. ** (124 - tw['lam']); note += ' tree terms %.1e %.1e %.1e' % x['tree_terms']
            print(' layer %d calls %d n %d rounds %d bound met %.3f%s:' % (i, x['calls'], x['n'], len(x['rounds']), x['ok'], note), ', '.join('%s %.2f (%.2f)' % (k, *v) for k, v in worst.items()))
        print(' pass' if good else ' FAIL')
