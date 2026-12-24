#!/usr/bin/env python3
"""fit.py [NAME]: the weights for which 'score >= line' separates mixtures that lower the clock from those that do not.
Mixtures that step in 20 to 80% of the trials are left out.  Prints (weight of widest margin, least, greatest); without NAME, results/weights.txt.  Needs numpy and scipy."""
import sys
from summary import *
import numpy as np
from scipy.optimize import linprog
def data(cpu, groups):
    out = {}
    for g in groups:
        f = weighted(cpu, g, ('mixture',), 'share_stepped_fast', 'n_fast'); a = weighted(cpu, g, ('mixture',), 'share_stepped'); c = pooled(cpu, g, ('mixture',), ('cycles_per_loop_q1',))
        for (m,), (p, n) in f.items():
            if m != 'nothing' and n >= 10: out[m] = (dict((x.split()[1], float(x.split()[0])) for x in m.split('+')), p, a[(m,)][0], a[(m,)][1], c[(m,)]['cycles_per_loop_q1'][0])
    return out
def fit(d, unit, free, lo=.2, hi=.8):
    """unit: kinds of weight 1; free: kinds whose weight is fitted; all others weigh 0.  Nominal rates."""
    A, b, names = [], [], []
    for m, (mix, _, p, *_ ) in d.items():
        if 'smulx' in mix or 'ydirty' in mix or lo < p < hi: continue
        if 'xmadd' in mix and not any(k[0] == 'y' for k in mix): continue  # code of 128 bits alone never steps, whatever its score
        row = [mix.get(k, 0) for k in free] + [-1]; base = sum(mix.get(k, 0) for k in unit); s = -1 if p >= hi else 1
        A.append([s * x for x in row]); b.append(-s * base); names.append(m)
    A, b = np.array(A), np.array(b); n = len(free) + 1
    r = linprog([0] * n + [-1], A_ub=np.c_[A, np.ones(len(A))], b_ub=b, bounds=[(0, 3)] * n + [(-1, 1)])
    margin = r.x[-1]; slack = max(0, -margin) + 1e-9; rng = {}
    for i, k in enumerate(free + ['line']):
        e = np.eye(n)[i]; rng[k] = (round(float(r.x[i]), 3), round(linprog(e, A_ub=A, b_ub=b + slack, bounds=[(0, 3)] * n).fun, 3), round(-linprog(-e, A_ub=A, b_ub=b + slack, bounds=[(0, 3)] * n).fun, 3))
    tight = [names[i] for i in np.where(A @ r.x[:n] - b > -abs(margin) - 1e-6)[0]]
    return margin, rng, tight
SETS = {('ice-lake', 'first'): (('rule5', 'fine5'), ['ymadd', 'ymul', 'yfma'], ['xmadd', 'yload', 'xload', 'ystore', 'xstore', 'sstore']),
        ('cascade-lake', 'first'): (('rule4',), ['ymul', 'yfma'], ['yload', 'xload', 'ystore', 'xmul']),
        ('ice-lake', 'deep'): (('deep5',), ['zmadd'], ['zload', 'zstore', 'zadd', 'sstore']),
        ('cascade-lake', 'deep'): (('deep4',), ['zmul'], ['zload', 'zstore', 'zadd'])}
if __name__ == '__main__':
    for k, (g, u, f) in SETS.items():
        cpu = sys.argv[1] if len(sys.argv) > 1 else k[0]
        d = data(cpu, g)
        if d:
            margin, rng, tight = fit(d, u, f)
            print(f"# {cpu} {' '.join(g)}: {len(d)} mixtures, margin {margin:.3f}; of weight 1: {' '.join(u)}")
            for name, w in rng.items(): print(cpu, k[1], name, *(f'{abs(x):.3f}' for x in w))
            print('# nearest the line:', '; '.join(tight))
