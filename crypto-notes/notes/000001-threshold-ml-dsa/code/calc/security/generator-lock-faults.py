#!/usr/bin/env python3
"""Toy of Graupel's lock at the level of phases: one honest party, all others and the coordinator corrupt.
The attacker knows the fault, the true statistic v (l below) and all public values. It sees the honest message less what it knows,
V = Lambda + code(string) + noise on a wire of 2^11, on the honest party's coordinates and on the others' (no string there).
A lock opens if the attacker reads the string of an attempt whose true verdict is reject.
Forms: built (5 secrets, rows alone), offset (5 secrets, rows and shares), pairs (10 secrets, rows and shares, opposite signs, v' = 0 refused).
Secrets are ternary, with 24 values for the 960 of specs/graupel.md, matrices have no ring structure, and window and noise are those of that file.
The string has 22 symbols of 3 bits, and the others' coordinates number 200. The attacker runs no attack on LWE: it clears terms by a false v', or solves unwrapped linear equations.
Run: python3 code/calc/security/generator-lock-faults.py   (numpy; three minutes). Expected: one table, and PASS in the last line."""
import sys, math, itertools
import numpy as np
p, W, n = 769, 2048, 24
TT, P3 = p**4, p**3; OWN, OTH = 22, 200
rng = np.random.default_rng(7)
rg = lambda l: 32*(l//P3)//p
rej = lambda l, top: 0 if 5 <= (rg(l)-top) % 32 <= 25 else 1
SYM = np.arange(8)*256
def secrets_of(form):          # (position, offset): positions 0..3 are digits of delta from the lowest, 4 is the verdict
    if form == "built":    return [(j, 0) for j in range(5)]
    if form == "offset": return [(j, 2) for j in range(5)]
    return [(j, k) for j in range(5) for k in (2, 5)]
class Fault:
    def __init__(s, m, **kw):
        s.rows=[1]*m; s.share=[1]*m; s.offs=[1]*m; s.B=[1]*m; s.leak=set(); s.empty=set(); s.hot=1; s.ctl=1; s.lp=1; s.fails=1; s.refuse=False; s.add=[0]*m; s.sgn=[1]*m; s.wrongtop=False; s.cut=TT; s.shift=0
        s.__dict__.update(kw)
def mult(L, ft, i, d, r):    # numerator over p^4 of secret i's multiplier, centred; d may be an array
    j, k = L[i]
    v = ((ft.sgn[i]*d) % p**(j+1))*p**(3-j) + (k*ft.offs[i]+ft.add[i])*P3 if j < 4 else 0*d + ft.hot*(k*ft.offs[i] + ft.add[i] + ft.sgn[i]*ft.fails*r)*P3   # the verdict's offset rides in the window's vector
    return (ft.rows[i]*v - k*ft.share[i]*P3 + TT//2) % TT - TT//2
class Attempt:
    def __init__(s, L, ft, D, l, top): s.L, s.ft, s.D, s.l, s.top = L, ft, D, l, top
    def send(s, lp):         # one reply an attempt; matrices are drawn after v' (they hash its digit)
        s.B = [rng.integers(-384, 385, (OWN+OTH, n))*s.ft.B[i] for i in range(len(s.L))]
        d = (s.ft.ctl*s.l + s.ft.shift - s.ft.lp*(lp % s.ft.cut)) % TT; s.d = d; r = rej(lp, int(rng.integers(0,32)) if s.ft.wrongtop else s.top); tot = np.zeros(OWN+OTH, np.int64)
        for i in range(len(s.L)): tot = (tot + int(mult(s.L, s.ft, i, d, r))*(s.B[i] @ s.D[i])) % TT
        s.s = rng.integers(0, 8, OWN); code = np.concatenate([SYM[s.s], np.zeros(OTH, int)])
        return np.rint(tot/TT*W + code + rng.normal(0, 4.250945, OWN+OTH)) % W
    def strip(s, V, known, r):
        for i, g in known.items(): V = V - (int(mult(s.L, s.ft, i, s.d, r))*(s.B[i] @ g) % TT)/TT*W
        return (V + W/2) % W - W/2
    def read(s, V): return bool((np.abs(((V[:OWN, None] - SYM[None, :]) + W/2) % W - W/2).argmin(1) == s.s).all())
def deltas(L, ft, dead):     # values of delta worth trying, digit by digit
    sets = []
    for j in range(4):
        live = [i for i in range(len(L)) if L[i][0] == j and not dead(i)]; x = np.arange(-384, 385)
        okx = np.ones(len(x), bool)
        for i in live: okx &= mult(L, ft, i, (x*p**j) % TT, 0) == 0
        sets.append([0, 1, -1, 4, 384] if okx.all() else sorted(set([0] + [int(v) for v in x[okx]])))
    return np.array([sum(v*p**j for j, v in enumerate(c)) % TT for c in itertools.product(*sets)], np.int64)
def play(form, ft, rejected=600):
    L = secrets_of(form); m = len(L); D = [rng.integers(-1, 2, n) for _ in range(m)]
    for i in ft.empty: D[i] = np.zeros(n, int)
    known = {i: D[i] for i in ft.leak | ft.empty}; dead = lambda i: ft.B[i] == 0 or i in known
    lp_of = lambda l, d: (ft.ctl*l + ft.shift - d) % TT
    eqs = {}
    for att in range(60):    # step 1: learn secrets whose multipliers can be made small and not 0; equations add up over attempts
        ds = deltas(L, ft, dead) if ft.lp else np.array([], np.int64); best = None
        for r in (0, 1):
            if not len(ds): break
            M = np.abs(np.array([mult(L, ft, i, ds, r)*(not dead(i)) for i in range(m)], float))/TT
            good = (M.sum(0)*4*222*math.sqrt(n) < .5) & (M.max(0) > .5/p**2)
            if good.any(): a = int(np.where(good, M.max(0), 0).argmax()); best = best or (int(ds[a]), r, tuple(np.flatnonzero(M[:, a] > M[:, a].max()/8)))
        if not best: break
        d, r, ix = best; t = Attempt(L, ft, D, int(rng.integers(0, TT)), int(rng.integers(0, 32))); lp = lp_of(t.l, d)
        if ft.refuse and lp == 0: continue
        y = t.strip(t.send(lp), known, r)[OWN:]; A = np.hstack([t.B[i][OWN:]*(int(mult(L, ft, i, t.d, r))/TT*W) for i in ix])
        if np.std(y) > 300: continue                     # the verdict was guessed wrongly, and the sum looks uniform
        e = eqs.setdefault(ix, []); e.append((A, y)); sol = np.linalg.lstsq(np.vstack([u for u, _ in e]), np.concatenate([v for _, v in e]), rcond=None)[0]
        if np.abs(sol - np.rint(sol)).max() < .25:       # judged on the fit alone
            for c, i in enumerate(ix): known[i] = np.rint(sol[c*n:(c+1)*n]).astype(int)
    good = 0
    for att in range(20):    # step 2: honest replies on accepted attempts
        l = int(rng.integers(0, TT)); t = Attempt(L, ft, D, l, (rg(l) - int(rng.integers(5, 26))) % 32); good += t.read(t.send(l))
    ds = deltas(L, ft, dead); clear = {r: [int(d) for d in ds if all(dead(i) or mult(L, ft, i, int(d), r) == 0 for i in range(m))] for r in (0, 1)}
    bad = 0
    for att in range(rejected):   # step 3: reads of rejected attempts
        l = int(rng.integers(0, TT)); t = Attempt(L, ft, D, l, (rg(l) - int(rng.integers(26, 37))) % 32)
        opts = [(sum(rej(lp_of(l, d), (rg(l) - g) % 32) == r or (ft.fails == 0 or ft.hot == 0 or all(dead(i) or ft.rows[i] == 0 for i in range(m) if L[i][0] == 4)) for g in range(26, 37)), d, r) for r in (0, 1) for d in clear[r] if not (ft.refuse and lp_of(l, d) == 0)] if ft.lp else []
        w, d, r = max(opts, default=(0, None, 1))
        if not w and (ft.lp == 0 or ft.cut < TT or ft.wrongtop):
            lp = l if ft.wrongtop else (l + 384*P3) % TT
            if ft.cut < TT:
                l = l % P3 if att % 2 else l; t = Attempt(L, ft, D, l, (rg(l) - int(rng.integers(26, 37))) % 32); lp = l % P3 + 384*P3   # half the attempts are the 1 in 769 with top digit 0
            V = t.send(lp); bad += t.read(t.strip(V, known, 0)); continue
        if att >= 30 and not w: continue         # no reply clears the unknown secrets; 30 plain attempts stand for the rest
        V = t.send(lp_of(l, d) if w else l); bad += t.read(t.strip(V, known, r))
    return good, bad, sum(bool((known[i] == D[i]).all()) for i in known if i not in ft.leak | ft.empty)
def faults(form):            # (name, fault, expected outcome for built, offset, pairs): O open, S shut and signs, N no signature
    L = secrets_of(form); m = len(L); al = list(range(m)); F = lambda **k: Fault(m, **dict(dict(sgn=[1, -1]*5, refuse=True) if form == "pairs" else {}, **k))
    on = lambda j, both=False: [i for i in al if L[i][0] == j][:2 if both else 1]
    sv = lambda ix, v, z=1: [v if i in ix else z for i in al]
    out = [("no fault", F(), "SSS")]
    for nm, j in (("digit 0", 0), ("digit 2", 2), ("top digit", 3), ("verdict", 4)):
        d = "N" if j == 4 else "O"
        out += [(f"rows empty or product zero, one secret, {nm}", F(rows=sv(on(j), 0)), "ONN"), (f"rows empty, each secret of {nm}", F(rows=sv(on(j, True), 0)), "ONN"),
                (f"one secret leaked, {nm}", F(leak=set(on(j))), "OOS"), (f"one secret empty on both routes, {nm}", F(empty=set(on(j))), "OOS"),
                (f"one matrix zero, {nm}", F(B=sv(on(j), 0)), "OOS"), (f"rows doubled, one secret, {nm}", F(rows=sv(on(j), 2)), "S" + d + "N"),
                (f"share dropped, each secret of {nm}", F(share=sv(on(j, True), 0)), "-" + d + "N"), (f"offset dropped, each secret of {nm}", F(offs=sv(on(j, True), 0)), "-" + d + "N"),
                (f"offsets one too low, each secret of {nm}", F(add=sv(on(j, True), -1, 0)), "-ON"),
                (f"share dropped, one secret of {nm}", F(share=sv(on(j), 0)), "--N"), (f"offset dropped, one secret of {nm}", F(offs=sv(on(j), 0)), "--N"),
                (f"rows doubled, each secret of {nm}", F(rows=sv(on(j, True), 2)), "--N"), (f"offset one too low, one secret of {nm}", F(add=sv(on(j), -1, 0)), "--N")]
    dig = [i for i in al if L[i][0] < 4]
    out += [("rows empty or product zero, all secrets", F(rows=[0]*m), "ONN"), ("rows doubled, all secrets", F(rows=[2]*m), "SNN"), ("one-hot ciphertext zero", F(hot=0), "ONN"),
            ("share dropped, all secrets", F(share=[0]*m), "-NN"), ("offset dropped, all secrets", F(offs=[0]*m), "-NN"),
            ("public constant (v' and offsets) dropped", F(lp=0, offs=sv(dig, 0)), "NNN"), ("ciphertext of v zero in the lock", F(ctl=0), "OON"),
            ("ciphertext of v doubled in the lock", F(ctl=2), "OOO"), ("constant in v wrong by 100 p^3 in the lock", F(shift=100*P3), "OOO"),
            ("top digit of v' dropped (half the attempts have top digit 0)", F(cut=P3), "OOO"),
            ("one-hot vector of another attempt", F(wrongtop=True), "OOO"), ("window function says accept", F(fails=0), "OOO"),
            ("all matrices zero", F(B=[0]*m), "OOO"), ("all secrets empty on both routes", F(empty=set(al)), "OOO"),
            ("each secret of the verdict leaked", F(leak=set(on(4, True))), "OOO"), ("each secret of digit 2 leaked", F(leak=set(on(2, True))), "OOO")]
    return out
res, ok = {}, True
for c, form in enumerate(("built", "offset", "pairs")):
    for nm, ft, want in faults(form):
        if want[c] == "-": continue
        r = play(form, ft); got = "O" if r[1] else "S" if r[0] == 20 else "N" if r[0] == 0 else "?"; ok &= got == want[c]
        res.setdefault(nm, {})[form] = "%s %d; %d; %d%s" % ({"O": "OPEN", "S": "shut", "N": "no signature", "?": "?"}[got], *r, "" if got == want[c] else " (UNEXPECTED)")
print("cells: releases of 20 accepted attempts; reads of 600 rejected attempts; secrets learned\n| fault | built | offset alone | paired |")
for nm, r in res.items(): print("| " + nm + " | " + " | ".join(r.get(f, "-") for f in ("built", "offset", "pairs")) + " |")
print("each cell as the analysis predicts:", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
