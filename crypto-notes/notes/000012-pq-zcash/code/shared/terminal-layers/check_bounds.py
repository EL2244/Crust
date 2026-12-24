#!/usr/bin/env python3
# check_bounds.py: checks the test's errors on every layer in the shape files of the terminal block proof and of hidden proof layers.
# Plain layers: epsdp of list_test.py (integers, rounded up) against Theorem 1 evaluated directly in 200-bit floating point.
# Staggered layers: Theorem 5 of the staggered test by its certificate program (integers, rounded outward), beside the bound of staggered_cert.py.
# Bits include the grinding of the shape file. A round needs lam + lg(16/15) bits.
import glob, os, re, subprocess as S, sys, tempfile
from math import ceil, floor, log2
from multiprocessing import Pool
import mpmath as mp
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H + '/../terminal-common')
from list_test import epsdp, lst
import staggered_cert
mp.mp.prec = 200


def layers():
    plain, stag = {}, {}
    for f in sorted(glob.glob(H + '/../../short-proofs/recursive-backend-block-proof/shapes/*.txt') + glob.glob(H + '/../../zero-knowledge/hidden-proof-layers/shapes/*.txt')):
        text = [l for l in open(f) if l[0] != '#']
        lam = int(re.search(r'\blam=(\d+)', text[0]).group(1))
        rows = [dict(x.split('=') for x in l.split()[1:]) for l in text if l.startswith('layer')]
        for p in rows:
            arity = 2 if p is rows[-1] or 'hidden-proof-layers' in f else 5
            n = sum(arity ** h for h in lst(p['dep']))
            k, L, D, t, a, pin, gam = (int(p[x]) for x in 'k L D t a thrpin thrgam'.split())
            if p.get('sp') == '1':
                key, d = (n, k, L, a, t, D * int(p['k2']), D, lam, pin, gam, float(p['l0']), float(p['l2'])), stag
            else:
                key, d = (n, k, L, int(p['eta']), D, t, int(p['t0']), a, float(p['lw0']), int(p['sig0']), lam, pin, gam), plain
            d[key] = d.get(key, 0) + 1
    return plain, stag


grind = lambda thr: 64 - log2(thr) if thr else 0
down = lambda x: '%.2f' % (floor(100 * x) / 100)


def direct(key):
    n, k, L, eta, D, t, t0, a, lw0, s0 = key[:10]
    d, Q, one = k - 1, mp.mpf(2) ** L, mp.mpf(1)
    m, mu, e = a - d, mp.mpf(2) ** (-mp.mpf(round(lw0 * 2 ** 32)) / 2 ** 32), mp.exp(n / Q ** eta)
    fac, cn = [one], [one]
    for i in range(1, a + 3):
        fac.append(fac[-1] * i)
        cn.append(cn[-1] * (n - i + 1) / i)
    C = lambda x, y: fac[x] / fac[y] / fac[x - y]
    b = lambda r: cn[d + r] / C(a - r, d)
    geo = [(Q ** i - 1) / (Q - 1) for i in range(t0 + 2)]
    lam = mp.mpf(0)
    for u in range(t0):
        w = e * mp.mpf(n) ** u / fac[u] / Q ** (eta * u)
        for s in range(t0 - u):
            lam += min(geo[2 * s + 2 - j] * cn[d + j] / C(a - u, d + j) for j in {s + 1, min(2 * s + 1, m - u)}) * min(mu, mp.ldexp(w, -eta * L * s))
    e1 = (lam / mu) ** 2 * ((d + 2 * t0 - 2) / (Q ** t - 2 * mp.sqrt(Q) ** t) + Q ** -t) + Q ** (2 - t) / (2 * mu * (Q - 1) ** 2) * mp.fsum(Q ** ((2 - eta) * r) * b(r + 2) for r in range(min(t0, m - 1)))
    e2 = b(t0) / Q ** (eta * t0) + 3 * mu + e / Q ** (eta * min(s0 + 1, D))
    x, y = epsdp(*key[:10]), (mp.log(e1, 2), mp.log(e2, 2))
    return x, [float(u - v) for u, v in zip(x, y)]


def loader(key):
    n, k, L, a, t, tp, D, lam, pin, gam, l0, l2 = key
    z = staggered_cert.ST(n, k, a, L, tp, D, l0, l0, l2, h3=1)
    e1, g1 = z.err(1, t, 0)[:2]
    return e1 - .01, g1, -log2(3.02 * 2 ** -z.lmu + 2 ** (z.e - L * min(ceil((l2 + 4 + ceil(z.e)) / L), D)))


if __name__ == '__main__':
    plain, stag = layers()
    if not (plain and stag):
        sys.exit('no plain or no staggered layer in the shape files')
    bad = False
    pool = Pool(int(os.environ.get('JOBS', 4)))
    print('plain layers: %d, %d different' % (sum(plain.values()), len(plain)))
    print('n k L t t0 a | bits of sample, projection | rounded value minus direct value, in 10^-6 bit')
    for key, (x, gap) in zip(sorted(plain), pool.imap(direct, sorted(plain))):
        bits = grind(key[11]) - x[0], grind(key[12]) - x[1]
        ok = min(bits) >= key[10] + log2(16 / 15) and 0 <= min(gap) and max(gap) < 1e-3
        bad |= not ok
        print(*key[:3], *key[5:8], '|', *map(down, bits), '|', *(ceil(1e6 * g) for g in gap), 'OK' if ok else 'FAIL', flush=True)
    keys = sorted(stag)
    need = lambda lam, thr: ceil(1e4 * (lam + log2(16 / 15) - grind(thr))) / 1e4
    with tempfile.TemporaryDirectory() as tmp:
        S.run(['g++', '-O2', '-std=c++17', '-fopenmp', H + '/../../short-proofs/projected-quotient-staggered/certificate.cpp', '-o', tmp + '/c'], check=True)
        rows = ''.join('%d %d %d %d %d %d %d %d %.4f %.4f %.4f\n' % (i, *q[:7], need(q[7], q[8]), need(q[7], q[8]), need(q[7], q[9])) for i, q in enumerate(keys))
        out = S.run([tmp + '/c'], input=rows, stdout=S.PIPE, text=True, check=True).stdout.splitlines()
    out = {int(l.split()[0]): l for l in out}
    print('staggered layers: %d, %d different' % (sum(stag.values()), len(stag)))
    print('n k L a t | bits of sample and projections by Theorem 5 | by staggered_cert.py')
    for (i, q), y in zip(enumerate(keys), pool.imap(loader, keys)):
        g = grind(q[8]), grind(q[8]), grind(q[9])
        x = re.search(r'eps1 (\S+) g1 (\S+) g2 (\S+)', out[i])
        x = [down(float(v) - .005 + w) for v, w in zip(x.groups(), g)] if x else ['-']
        print(*q[:5], '|', *x, '|', *(down(v + w) for v, w in zip(y, g)), 'OK' if ' OK ' in out[i] else 'MISS', flush=True)
        bad |= ' OK ' not in out[i]
    sys.exit(bad)
