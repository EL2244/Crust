# Pin and fold forced to the tree height, query count and agreement bound (hence last grinding) of the polynomial-test
# row. The grinding of the other rounds is capped as in sizes.py.
import sizes, cost_model, ast
from sizes import *

print('log witness bits, bytes of the polynomial test, of the pin, saved, percent, then (L, D, k1, k2, r, t, t0)')
for l in open('sizes.out'):
    m, B, lam, p = l.split(' ', 3)
    p = ast.literal_eval(p)
    if m != 'rt' or lam != '128' or p['w'] > 26:
        continue
    w, h, q, a = p['w'], p['h'], p['q'], p['a']
    n = 2**h
    best = None
    cost = lambda r, L, k: ceil((r * L + 72) / 512) + 1 + r * (ceil(log2(k)) / 2 + 1) / 32
    c0 = cost(p['r'], p['L'], p['k'])
    for L in range(h, h + 5):
        for D in range(3, 8):
            kap = D * L
            if kap < 108 or kap > 128 + L:
                continue
            for k1 in range(D, 140, D):
                for k2 in range(2, 55):
                    k = k1 * k2
                    if k < a / 3.2 or k > a / 1.3 or not 0.4 < 2 * k1 / (D * k2) < 2.5:
                        continue
                    r = ceil(2**w / k / L)
                    if cost(r, L, k) > c0:
                        continue
                    t0 = t0of(n, k, L, 2, a, 128)
                    if not t0:
                        continue
                    P = pin(n, k, L, 2, a, t0, r, 128, False)
                    t = max(t0, ceil((P[0] + 128.6) / L))
                    if P[1] >= D:
                        continue
                    fs = cost_model.fac(kap)
                    g = [max(0, ceil(128.5 + x)) for x in [log2(w) - kap] + [1 - kap] * w + [-kap] * (1 + len(fs))]
                    gz = max(0, ceil(128.5 + log2(2 * k1 - 3 + D) - kap))
                    if gz > p['gq'] - 3 or 4.61 * (sum(2.0**x for x in g) + 2.0**gz) > 2.0 ** (int(B) - 3):
                        continue
                    tot = (
                        L * (t + 2 * k1 - 1 - D + D * (k2 - 1) + 2 * (k - 1 - q))
                        + q * r * L
                        + kap * (2 * w + 2 + sum(x - 1 for x in fs))
                        + sum(x + 6 for x in g if x)
                        + gz
                        + 6
                        + ceil(p['gq'])
                        + 6
                        + 256 * (1 + cost_model.nodes(h, q))
                    )
                    if not best or tot < best[0]:
                        best = (tot, L, D, k1, k2, r, t, t0)
    print(
        w,
        p['tot'],
        ceil(best[0] / 8),
        p['tot'] - ceil(best[0] / 8),
        round(100 * (1 - best[0] / 8 / p['tot']), 1),
        best[1:],
        flush=True,
    )
