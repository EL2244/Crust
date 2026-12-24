"""Matched and clipped tables against their slope, judged by the bound Xi of proofs/all-live.md, for capped_joint.py.

Run: python3 _capped_joint_slopes.py   (about half an hour; writes _capped_joint_slopes.json)
     python3 _capped_joint_slopes.py control   (the solver beside two shipped tables)
For h honest signers and a shift B, the file holds the least log2 Xi at each slope and order, and the least main term at each slope.
"""
import json
import sys
from math import comb, exp, factorial, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "all-live"))
src = (HERE.parent / "all-live" / "tables.py").read_text()
exec(src[:src.index("for row in rows():")])      # its classes and its bound, without its table
ORD = [2.0**(k/4) for k in (24, 25, 26, 27, 28, 29, 30, 32)]
J = 30
def solve(B, cells, h, gamma, slope, kappa, cap, hard=2, keep=None):
    K = 20*cells + 2; e = np.arange(K-1)/cells - 10
    he = [np.ones(len(e)), e]
    for i in range(1, J): he.append(e*he[i] - i*he[i-1])
    phi = np.exp(-e*e/2)/sqrt(2*np.pi)
    def mass(x):  # cell masses with care in both tails
        lo = np.concatenate([[0], ndtr(x), [1]]); hi = np.concatenate([[1], ndtr(-x), [0]])
        a = np.diff(lo); b = -np.diff(hi); mid = np.concatenate([[x[0]-1], (x[1:]+x[:-1])/2, [x[-1]+1]])
        return np.where(mid < 0, a, b)
    w = mass(e); tm = mass(e + B)
    d = [w] + [np.diff(np.concatenate([[0], -phi*he[i], [0]])) for i in range(J)]
    c = [[comb(j, i)*B**(j-i)/sqrt(factorial(j)) for i in range(j+1)] for j in range(J+1)]
    H = np.array([sum(c[j][i]*d[i] for i in range(j+1))/w for j in range(J+1)]); HT = H*tm
    eps = np.array([0 if j <= hard else kappa*(h/gamma)**j for j in range(J+1)]); eps[0] = 0
    al = np.zeros(J+1); at = None; goals = [slope] + [k/4 for k in range(0, 33) if k > 4*slope]
    while goals:
        p = exp(-goals[-1]*B - B*B/2); ps0 = p*tm/w; hi = np.minimum(1/ps0 - 1, cap); hi[-1] = -1
        def pt(a):
            raw = a@H; rho = np.minimum(hi, np.maximum(raw, -1)); g = HT@(rho+1); g[0] -= 1
            return raw, rho, g + eps*a, (tm@(rho*rho))/2 - a@g - (eps@(a*a))/2
        a = al; st = pt(a); done = False
        for _ in range(80):
            raw, rho, g, dual = st
            if np.abs(g).max() < 3e-14: done = True; break
            fr = (raw > -1) & (raw < hi); M = H[:, fr]@HT[:, fr].T + np.diag(eps)
            s = np.sqrt(np.maximum(np.diag(M), 1e-300))
            try: step = np.linalg.lstsq(M/s/s[:, None], -g/s, rcond=1e-15)[0]/s
            except Exception: break
            t = 1.0
            while (tr := pt(a + t*step))[3] < dual - 1e-15*abs(dual) and t > 1e-9: t /= 2
            if np.abs(tr[2]).max() >= np.abs(g).max() and np.abs(g).max() < 1e-11: done = True; break
            a, st = a + t*step, tr
        if done:
            al, at = a, goals.pop()
            if keep is not None and abs(4*at - round(4*at)) < 1e-9: keep[at] = np.clip(ps0*(rho+1), 0, 1)
        else:
            if at is None or at - goals[-1] < 0.02: return None
            goals.append((at + goals[-1])/2)
    return np.clip(ps0*(rho+1), 0, 1)
def L2(R, h, gamma):
    N = [0] + [R.norm(gamma*r/h)*1.003 for r in range(1, h+1)]
    return 2*log2(sum(comb(h, r)*N[r]**r for r in range(1, h+1)))
def bits(x, releases, level=LEVEL): return min(level/a + releases*2.0**min(v, 0)/a/log(2) for a, v in zip(ORD, x))
def slopes(h, B, gamma=0.9):
    out = {"matched": {}, "clipped": {}, "L2": {}}
    for s in np.arange(1.0, 7.6, 0.25):
        try: out["clipped"]["%.2f" % s] = [round(x, 6) for x in xi(Clipped(B, s), h, gamma, ORD)[0]]
        except AssertionError: pass
    tabs = {}
    for kappa in (1e-2, 1e-4, 1e-6, 1e-8, 1e-10, 1e-12, 1e-15, 1e-18, 1e-21):
        for cap in (0.012, 0.018, 0.027, 0.04, 0.06, 0.09):
            k = {}; solve(B, 10, h, gamma, 0.75, kappa, cap, keep=k)
            for s, ps in k.items():
                if s <= 6.5: tabs.setdefault(s, []).append((kappa, cap, ps))
    for s in sorted(tabs):
        cand = sorted(((L2(Rule(B, 10, ps), h, gamma), kappa, cap, ps) for kappa, cap, ps in tabs[s]), key=lambda r: r[0]); xs = []
        for l2, kappa, cap, ps in cand:
            if l2 > -24 or l2 > cand[0][0] + 16: continue
            try: xs.append(xi(Rule(B, 10, ps), h, gamma, ORD)[0])
            except AssertionError: pass
        out["L2"]["%.2f" % s] = round(cand[0][0], 6)
        if xs: out["matched"]["%.2f" % s] = [round(min(x[i] for x in xs), 6) for i in range(len(ORD))]
    return out
if __name__ == "__main__":
    if "control" in sys.argv:
        for row in rows():
            if (row["kind"], row["t"]) in (("narrow", 13), ("narrow", 17)):
                R = Rule(row["B"], row["cells"], [v/2.0**63 for v in row["table"]]); x, l2 = xi(R, row["h"], row["gamma"], ORD)
                ps = solve(row["B"], row["cells"], row["h"], row["gamma"], 81/16 if row["t"] == 13 else 77/16, 1e-20 if row["t"] == 13 else 1e-21, 0.018)
                print(row["kind"], row["t"], "shipped: L^2 %.1f, loss %.2f; solved: L^2 %.1f" % (l2, bits(x, 2.0**65), L2(Rule(row["B"], row["cells"], ps), row["h"], row["gamma"])))
    else:
        lines = [json.dumps("%d %s" % (h, B)) + ": " + json.dumps(slopes(h, B), separators=(",", ":")) for h in (2, 3, 4, 5, 7, 9, 13) for B in (0.043, 0.09)]
        (HERE / "_capped_joint_slopes.json").write_text("{\n" + ",\n".join(lines) + "\n}\n")
