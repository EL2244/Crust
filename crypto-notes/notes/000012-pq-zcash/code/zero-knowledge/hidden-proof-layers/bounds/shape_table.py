# shape_table.py shape.. : one row a layer (L, D | s | k | kappa, the k2 of the shape files | n | t | t0 | a | q | g_q |
# cap | bits of the last round)
import sys, os, math


def lC(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


for a in sys.argv[1:]:
    nm = os.path.basename(a)[:-4]
    f = a
    L = [l for l in open(f) if l.startswith('layer')]
    h = [l for l in open(f) if l.startswith('lam')][0]
    H = dict(x.split('=') for x in h.split() if '=' in x)
    for i, l in enumerate(L):
        d = dict(x.split('=') for x in l.split() if '=' in x)
        dp, m = map(int, d['dep'].split('x'))
        last = i == len(L) - 1
        n = m * 2**dp
        g = 64 - math.log2(int(d['thrq']))
        q = int(d['q'])
        A = int(d['a'])
        bits = g + lC(n, q) - lC(A - 1, q)
        lab = (
            (nm + ': node, %s calls' % format(int(H['nb']), ',')) if i == 0 else nm + (': last' if last else ': hidden')
        )
        print(
            '| %s | %s, %s | %s | %s | %s | %s·%d^%d | %s | %s | %s | %d | %.1f | %s | %.2f |'
            % (
                lab,
                d['L'],
                d['D'],
                128 if i == 0 else d['s'],
                format(int(d['k']), ','),
                d['k2'],
                m,
                2,
                dp,
                format(int(d['t']), ','),
                format(int(d['t0']), ',') if 't0' in d else 'st',
                format(A, ','),
                q,
                g,
                d.get('nodes') or int(d['maxpath']) // 256,
                bits,
            )
        )
