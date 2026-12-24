# classical.py: the classical bounds with honest work charged, for tables.py, plans.py and coin_widths.py. Ideal values
# are put in for the PRF and AES terms.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../logged-ledger-theorems-stages/bits'))
import merging_bound as mf, numpy as np, multiprocessing as mp
from math import log2 as lg


def chmax(T, P, pr):
    own, out, J, sW = pr
    W = mf.W
    ch = {k: A + B * T for k, (A, B) in own.items()}
    for n, N, HL, sw in out:
        H = np.min([A + B * T for A, B in N], 0)
        hl = max((C[:, 0] + C[:, 1] * T).min() for C in HL)
        H = np.maximum(np.maximum.accumulate(np.concatenate(([H[:25].max()] * 2, H[25:]))), hl)
        cur = H.copy()
        I = np.arange(J + 1)
        ix = I[:, None] - I[None, :]
        for _ in range(n['cb'] - 1):
            cur = np.where(ix >= 0, cur[None, :] + H[np.clip(ix + 1, 0, J)], 0).max(1)
        for i in range(8):
            ch[n['nm'], i + 1] = 2.0 ** -n['b'][i] * (
                cur[-1] if i == 1 else sw * (2 ** -n['e'][i] + T / W + (i == 0) * n['l'] * T / W)
            )
    return max(ch.values()), sW


def err(A, H, Qh, P, pr, F, ku, theft, split):
    # A attacker's own work; H honest work; Qh honest SAMPLED proof queries; F guess factor; ku keys simulated; split 0:
    # Q=A+H, 1: Q=A+Qh
    T0 = A + H
    T = T0 * P['ct']
    Q = A + Qh if split else T0
    c, sW = chmax(T, P, pr)
    p0 = 2.0**-256
    first = T / 2.0**127 + (P['ct'] > 1) * (5 * T0 * T0 * 2.0**-320 + T0 * p0)
    rest = 4.25 * T0 * T0 * p0 + 2.0**47 * T * (sW + 2.0**25 / mf.W) + 2 * T / mf.wf(P['om']) + Q * c
    if theft:
        rest += 4 * T0 * T0 * p0 + 4 * T0 * T * p0 + ku * (2 * T * p0 + 2.0**-119) + T / mf.wf(P['sg'])
    if P['xb']:
        first += T / 2.0**127 + 7 * T / mf.wf(P['om']) + 34 * T0 * T0 * p0 + 11 * T0 * T * p0 + 2.0**-46.4
    return first + F * rest


C = {240: dict(Wb=60, om=60), 255: dict()}


def cells(f, prs, n=18, d=0.002):  # largest lg A with f <= 1/2, 2^-20 over the free numbers
    o = []
    for g in (0.5, 2.0**-20):
        b = 0
        for pr in prs:
            if f(2.0 ** (b + d), pr) > g:
                continue
            x, y = b, 130
            for _ in range(n):
                m = (x + y) / 2
                x, y = (m, y) if f(2.0**m, pr) <= g else (x, m)
            b = x
        o.append(b)
    return o
