#!/usr/bin/env python3
# shapes.py: parameters and errors of the test for Wrap and Compress.
#   shapes.py certify              checks every shape in shapes/ and writes certified.h
#   shapes.py compress n-as-dep L D k k2 q gq [staggered]   prints the line of a Compress layer with the least t
#   shapes.py search inner slots l x seconds k1-from k1-to step   the best shapes of Wrap by a model of bytes and time
#   shapes.py compress-search bits elements x dep L D q gq staggered k..   the same for Compress
#   shapes.py wrap k1 q tops height eta classes rows gq     prints a Wrap shape with the least number of samples
import glob, os, subprocess, sys
from fractions import Fraction
from math import ceil, comb, floor, gcd, log2
H = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [H + '/../../../shared/' + d for d in ('terminal-common', 'terminal-layers', 'flat-proof')]
from list_test import epsdp, irr, lst
from list_test_bound import Cert, Lo, U, bits, two
LAM, SPARE = 132, log2(16 / 15)


def taps(t):
    for a in range(1, 40):
        if irr(t, [a]):
            return [a]
    return next([a, b, c] for a in range(3, 40) for b in range(2, a) for c in range(1, b) if irr(t, [a, b, c]))


def largest(ok, lo, hi):  # ok(lo) holds
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return lo


def loads(line, t, L):  # the least t from the given one on that the layer's own loader accepts too
    for t in range(t, t + 40):
        if gcd(t, L) == 1:
            name = H + '/bin/try%d.txt' % os.getpid()
            open(name, 'w').write('lam=132 V=12 R=24 lag=1\nlayer ' + line(t) + '\n')
            if subprocess.run([H + '/bin/compress', 'c', name], stdout=subprocess.DEVNULL).returncode == 0:
                return line(t)


def compress(dep, L, D, k, k2, q, gq, staggered=0, g=17):
    n = sum(2 ** h for h in lst(dep))
    a = largest(lambda a: log2(comb(a - 1, q)) - log2(comb(n, q)) - gq <= -LAM - SPARE, q + 1, 3 * k)
    thrq = floor(Fraction(15 * comb(n, q) << 64, comb(a - 1, q) << LAM + 4))
    want = LAM + SPARE - g
    head = 's=128 L=%d D=%d k=%d k2=%d eta=2 q=%d a=%d dep=%s iid=1 thrpin=%d thrgam=%d thrq=%d' % (L, D, k, k2, q, a, dep, 2 ** (64 - g), 2 ** (64 - g), thrq)
    if staggered:
        import staggered_cert
        l0, l2 = want - .6, want - 1  # the last projection is ground 2.5 bits more
        head = head.replace('thrgam=%d' % 2 ** (64 - g), 'thrgam=%d' % 2 ** (61.5 - g))
        S = staggered_cert.ST(n, k, a, L, D * k2, D, l0, l0, l2, h3=1)
        t = 1 + largest(lambda t: S.err(1, t, 0)[0] < want + .02, k // 3, 2 * k)
        return loads(lambda t: head + ' sp=1 sig0=%d t=%d m0=%s l0=%.4f l2=%.4f' % (D + 1, t, ','.join(map(str, taps(t))), l0, l2), t, L)
    lw, s0 = ceil((want + log2(4.5)) * 100) / 100, ceil((want + 6) / (2 * L)) - 1
    loader = lambda t0: log2(comb(n, k - 1) * comb(n, t0)) - log2(comb(a, k - 1)) - 2 * t0 * L  # a term of the loader's bound
    t0 = next(t0 for t0 in range(1, a - k + 2) if loader(t0) < -want - 4 and epsdp(n, k, L, 2, D, 2 * k, t0, a, lw, s0)[1] <= -want)
    t = 1 + largest(lambda t: epsdp(n, k, L, 2, D, t, t0, a, lw, s0)[0] > -want - .3, t0, 3 * k)
    return loads(lambda t: head + ' sig0=%d t=%d t0=%d m0=%s lw0=%.4f' % (s0, t, t0, ','.join(map(str, taps(t))), lw), t, L)


def wrap_errors(k1, q, tops, height, p, a, eta, classes, g1, g2, gq, rows):
    c = Cert(tops << height, 16 * k1, a, 32, 4, eta, rows // 4, LAM - g2, pack=1, iid=0 if classes else 2)
    if c.t0 is None:
        return None
    p = p or c.least(LAM - g1)
    e, Hb = U.add(*c.pin(p)), height + (tops - 1).bit_length()
    ok = e <= two(Lo, g1 - LAM) and c.proj <= two(Lo, g2 - LAM) and (a - 1) ** q << LAM <= 1 << Hb * q + gq and c.s0 <= 3
    return ok, p, bits(e) + g1, bits(c.proj) + g2, gq + q * (Hb - log2(a - 1)), c.t0


def wrap(k1, q, tops, height, eta, classes, rows, gq, g1=9):
    g2, Hb = 14 if eta == 2 else 12, height + (tops - 1).bit_length()
    a = largest(lambda a: (a - 1) ** q << LAM <= 1 << Hb * q + gq, 1, 1 << Hb)
    best = None
    for b in sorted({min(a, int(16 * k1 * f)) for f in ((1.36, 1.4, 1.5, 1.7) if eta == 2 else (2.2, 2.5, 2.8, 3.2))}):
        r = wrap_errors(k1, q, tops, height, 0, b, eta, classes, g1, g2, gq, rows)
        if r and (not best or r[1] < best[0]):
            best = r[1], b
    return best and '%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d' % (k1, q, tops, height, *best, eta, classes, g1, g2, gq)


def digests(n, q):  # mean number of digests that q paths in a binary tree need
    s, m = 0, n
    while m > 1:
        s, m = s + m * ((1 - 1 / m) ** q - (1 - 2 / m) ** q), m / 2
    return s


def seconds(k1, q, tops, height, rows, gq, arity):  # a rough model of the prover's time on one core
    leaf = 1 + max(0, ceil((rows // 2 - 20) / 16))
    return (tops << height) * (62e-9 * (leaf + 1 / (2 ** arity - 1)) + 40e-9 * ceil(rows / 64)) + 56e-9 * 2 ** gq * (2 ** (tops - 1).bit_length() / tops) ** q


def candidate(job):
    inner, slots, l, x, k1, q, tops, height, eta, gq = job
    rows = ceil(ceil(slots / k1) / 4) * 4
    s = wrap(k1, q, tops, height, eta, eta - 1, rows, gq)
    if not s:
        return None
    p, rb = int(s.split(',')[4]), (rows - 1).bit_length()
    if inner:  # calls that the next layer proves
        c = lambda lanes: ceil(lanes / 16)
        cost = c(x + 4 * tops) + c(2 * p) + l + 5 * ceil(l / 2) + 36 + 8 + ceil(rb / 2) + 2 + c(2 * k1) + 2 + c(eta * 8 * k1) + q * (1 + c(rows // 2 - 20) + height // 2)
    else:
        cost = x + 44 + 16 * (p + 13 * l + 147 + 5 + 2 * rb + 8 + k1 + 14) + 4 * eta * (16 * k1 - 1) + 4 * q * (rows - eta) + 32 * digests(tops << height, q)
    return round(cost), round(seconds(k1, q, tops, height, rows, gq, 1 + inner), 1), s, rows


def search(inner, slots, l, x, budget, k_from, k_to, step):
    """Shapes for a table of so many slots (16 symbols each), by bytes, or for an inner wrap by calls."""
    from multiprocessing import Pool
    jobs = []
    for k1 in range(k_from, k_to + 1, step):
        rows = ceil(ceil(slots / k1) / 4) * 4
        for tops, height in ((16, 16), (32, 16), (16, 18), (24, 18), (32, 18), (48, 18), (64, 18)) if inner else ((2, 20), (4, 20), (6, 20), (7, 20), (8, 20), (7, 21), (8, 21)):
            for q in range(7, 13):
                for eta in (1,) if inner else (1, 2):
                    g = [g for g in range(16, 28) if seconds(k1, q, tops, height, rows, g, 1 + inner) <= budget]
                    Hb = height + (tops - 1).bit_length()
                    if g and (1.3, 1.9)[2 - eta] * 16 * k1 < 2 ** (Hb - (LAM - g[-1]) / q) < 6 * 16 * k1:
                        jobs.append((inner, slots, l, x, k1, q, tops, height, eta, g[-1]))
    for r in sorted(filter(None, Pool().map(candidate, jobs, 1)))[:12]:
        print(*r)


def attempt(*job):
    try:
        return compress(*job)
    except (StopIteration, AssertionError, IndexError, TypeError):
        return None


def compress_search(bits, elements, x, dep, L, D, q, gq, staggered, *ks):
    from multiprocessing import Pool
    jobs = []
    for k in ks:
        k2 = min((j for j in range(2, k) if k % (j * D) == 0), key=lambda j: 2 * k // j + j * D)
        jobs.append((dep, L, D, k, k2, q, gq, staggered))
    for (_, _, _, k, k2, *_), line in zip(jobs, Pool().starmap(attempt, jobs, 1)):
        if line:
            t, r = int(line.split(' t=')[1].split()[0]), ceil(ceil(bits / (L * D)) / (k // D))
            n = sum(2 ** h for h in lst(dep))
            print(round(x + 16 * elements + 35 + L / 8 * (7 * D + t + 2 * k // k2 - 1 - D + (k2 - 1) * D + 2 * (k - 1 - q) + q * r) + 32 * digests(n, q)), r, line)


def certify():
    rows, bad = [], 0
    print('Wrap: name | n k rows a samples | bits of samples, projection, positions, with grinding | t0')
    for line in open(H + '/shapes/wrap.txt'):
        name, shape, w = line.split()
        v = list(map(int, shape.split(',')))[:11] + [int(w)]
        ok, p, e1, e2, e3, t0 = wrap_errors(*v)
        print(name, '|', v[2] << v[3], 16 * v[0], w, v[5], p, '| %.2f %.2f %.2f |' % (e1, e2, e3), t0, 'OK' if ok else 'FAIL', flush=True)
        rows, bad = rows + [v] * ok, bad + (not ok)
    open(H + '/certified.h', 'w').write('// written by shapes.py: k1 q tops height samples a eta classes g1 g2 gq rows\nstatic const int CERTIFIED[][12] = {\n'
                                        + ''.join('    {%s},\n' % ', '.join(map(str, r)) for r in rows) + '};\n')
    print('Compress: name | n k L D a t | bits of sample, (first projection,) projection, positions, fold, with grinding')
    os.makedirs(H + '/bin', exist_ok=True)
    subprocess.run(['g++', '-O2', '-std=c++17', '-fopenmp', H + '/../../projected-quotient-staggered/certificate.cpp', '-o', H + '/bin/certificate'], check=True)
    for f in sorted(glob.glob(H + '/shapes/compress*.txt')):
        p = dict(x.split('=') for x in open(f).readlines()[1].split()[1:])
        n = sum(2 ** h for h in lst(p['dep']))
        k, L, D, t, a, q, k2, s0 = (int(p[x]) for x in 'k L D t a q k2 sig0'.split())
        g = {x: 64 - log2(int(p['thr' + x])) for x in ('pin', 'gam', 'q')}
        if p.get('sp') == '1':
            need = lambda x: ceil(1e4 * (LAM - g[x])) / 1e4
            row = '0 %d %d %d %d %d %d %d %.4f %.4f %.4f\n' % (n, k, L, a, t, D * k2, D, need('pin'), need('pin'), need('gam'))
            o = subprocess.run([H + '/bin/certificate'], input=row, stdout=subprocess.PIPE, text=True, check=True).stdout.split()
            e = [float(o[o.index(x) + 1]) - .005 + g[y] for x, y in (('eps1', 'pin'), ('g1', 'pin'), ('g2', 'gam'))] if 'OK' in o else [0]
        else:
            x = epsdp(n, k, L, 2, D, t, int(p['t0']), a, float(p['lw0']), s0)
            e = [g['pin'] - x[0], g['gam'] - x[1]]
        e.append(g['q'] + log2(comb(n, q)) - log2(comb(a - 1, q)))
        # the fold: the layer grinds for 2 k1 - 2 + s0 roots among 2^(L D) points, of which those in subfields are redrawn
        e.append(LAM + SPARE + log2(1 - D * 2.0 ** (-L * D / 2)))
        ok = min(e) >= LAM and irr(t, lst(p['m0'])) and gcd(t, L) == 1
        print(os.path.basename(f)[:-4], '|', n, k, L, D, a, t, '|', *('%.2f' % (floor(100 * x) / 100) for x in e), 'OK' if ok else 'FAIL', flush=True)
        bad += not ok
    sys.exit(bad)


if __name__ == '__main__':
    if sys.argv[1:2] not in (['certify'], ['compress'], ['search'], ['compress-search'], ['wrap']):
        sys.exit('usage: see the first lines of shapes.py')
    c, v = sys.argv[1], sys.argv[2:]
    if c == 'certify':
        certify()
    if c == 'search':
        sys.exit(search(*map(int, v)))
    if c == 'compress-search':
        sys.exit(compress_search(*(x if i == 3 else int(x) for i, x in enumerate(v))))
    print(compress(v[0], *map(int, v[1:])) if c == 'compress' else wrap(*map(int, v)))
