"""The sharing on replicated pieces at 13 of 19 in section 6 of proofs/rime-earned.md, by the rule of rime_capped_any.py.

Run: python3 rime_earned_sharing.py   (under a minute)
Variances are in units of the variance that the hidden piece keeps. m_0 and gamma are rounded up and the v_k to the nearest, as the proof prints them.
"""
import sys
from math import ceil, comb

import numpy as np

import _capped_joint_glaze as GL
from rime_capped_any import sharing

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
up = lambda x, d: ceil(x*10**d)/10**d
def rounded(T, N, dg, dv, near=round):
    """m_0 at the rounded variances, gamma, the v_k, and the sum of precisions, which the second file bounds by 1."""
    m, gam, v = sharing(T, N); gam, v = up(gam, dg), {k: float(near(x, dv)) for k, x in v.items()}
    p = np.array([1/gam] + [comb(N - T + 1, k)/x for k, x in v.items()])
    return up(GL.rest(T, N, T, [(k, 0) for k in v], p), 3), gam, v, p.sum()

T, N = 13, 19
m, gam, v, total = rounded(T, N, 2, 1)
seeds, groups = comb(N - 1, T - 1), sum(comb(N - 1, k - 1) for k in v)
print("%d of %d | m_0 %.3f | gamma %.2f | v_k %s | sum of precisions %.5f | seeds %d, groups %d at a party" % (T, N, m, gam, ", ".join("%.1f" % x for x in v.values()), total, seeds, groups))
check("the proof prints these values", (m, gam, list(v.values()), seeds, groups) == (2.223, 10.06, [55.7, 72.7, 297.3, 241.4, 182.3, 64.8], 18564, 12616))
narrow = 1/gam + sum(comb(N - T + 1, k)/(.99*x) for k, x in v.items())
check("the precisions sum to at most 1; control seen to fail: noises narrower by 1%% give %.4f" % narrow, total <= 1 < narrow)
m9, g9, v9, _ = rounded(9, 13, 3, 2, up)
check("control: at 9 of 13 the rule returns the row of the second file (2.005, 6.743)", (m9, g9) == (2.005, 6.743))
print("%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if all(checks) else 1)
