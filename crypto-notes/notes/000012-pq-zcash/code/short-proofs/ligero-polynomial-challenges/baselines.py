# Baselines under the same cost model. A: scalar challenges with union bound (e=1,s=0). B: optimistic Johnson-radius
# Ligero (one row of k 128-bit elements, agreement sqrt(nk), no list or field loss).
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/polynomial-test'))
import cost_model
from cost_model import *

Bw = 32
for w in (17, 20, 22, 25):
    A = B = None
    for h in range(Bw - 17, Bw - 2):
        n = 2**h
        for L in range(h, h + 9):
            for D in range(2, 18):
                if not 128 - Bw + 8 <= D * L <= 128 + L + 4:
                    continue
                for k in sorted({D * m for m in range(1, 40)} | {int(24 * 1.06**i) // D * D for i in range(90)}):
                    if k * 8 > n or k < 14:
                        continue
                    eta = ceil((lCu(n, k + 1) + 129.5) / L)
                    t = ev(w, h, L, eta, D, k, Bw, Bw, 128, 256, es=(1, 0))
                    if t and (A is None or t[0] < A[0]):
                        A = t
                    a = ceil((n * k) ** 0.5)
                    if a > 2 * k:
                        keep = cost_model.eps1
                        cost_model.eps1 = lambda *x: 0
                        t = ev(w, h, L, 1, D, k, Bw, Bw, 128, 256, es=(1, a - 2 * k + 2))
                        cost_model.eps1 = keep
                        if t:
                            tot = t[1]['tot'] - t[1]['row'] + (k - t[1]['q']) * 16
                            if B is None or tot < B[0]:
                                B = (tot, h, k, t[1]['q'])
    print(Bw, w, 'scalar', A[1]['tot'], A[1]['h'], A[1]['k'], A[1]['eta'], A[1]['q'], 'johnson', B, flush=True)
