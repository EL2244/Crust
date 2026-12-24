# Whole mask classes redrawn at once, on the protocol of top_steps.py.
from top_steps import *

for zero in (0, 1):
    for sd in (3, 4, 5):
        I = inp(sd, 4)
        c = cn(sd, sd % 2)
        b = masks(sd)
        o = masks(sd + 50)
        base = run(I, b, c, '', zero)[1]
        res = {}

        def t(nm, f):
            m = {k: (v.copy() if hasattr(v, 'copy') else v) for k, v in b.items()}
            f(m)
            y = run(I, m, c, '', zero)[1]
            d = {}
            for (a, x), (_, z) in zip(base, y):
                if x != z:
                    d[a] = d.get(a, 0) + 1
            res[nm] = d

        def f1(m):
            m['low'] = o['low']
            m['seg'][:192] = o['seg'][:192]
            k = m['pi'][2304:2400].copy()
            m['pi'] = o['pi'].copy()
            m['pi'][2304:2400] = k

        def f2(m):
            m['seg'][192:] = o['seg'][192:]

        def f3(m):
            m['w'][27:29] = o['w'][27:29]

        def f4(m):
            m['pi'][2304:2400] ^= 1

        t('low,f_pad,pi_else', f1)
        t('ring', f2)
        t('ra,rb', f3)
        t('pi_pad+1', f4)
        y = run(I, o, c, '', zero)[1]
        z0 = dict(b)
        z0['w'] = [0] * 200
        tr = run(I, z0, c, '', zero)[1]
        pads = lambda out, m: sorted(x ^ v for (a, x), (_, v) in zip(out, tr) if a in ('s1', 's3', 's4')) == sorted(
            m['w'][30:] + [w for j, w in enumerate(m['w'][:27]) if j % 3 < 2]
        )
        print('zero', zero, res, 'steps 1-4 = true word + own pad', pads(base, b), pads(y, o))
