"""Repair, refresh and moves of a key of Rime with earned responses: bytes, wrong approvals, what read seeds give, and prices of wider rests.

Run: python3 earned_keys_costs.py   (about a minute)
Rows of part 5 are stored in _earned_keys_rows.json (python3 _earned_keys_search.py searches the rows that the file lacks, so all of them once it is removed, in about five minutes on two cores). Each run reads them by the formulas of the theorems and fits one again on its stored shape.
Variances are in units of rho^2, and g = N - T + 1. Prices of instances are those that proofs/rime-earned.md prints.
"""
import json
import sys
from itertools import combinations
from math import comb, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtri

import _earned_keys_search as KS
import _rime_earned as RE
from _group_keys import KEYS, windows

HERE, checks, RHO, TAU = Path(__file__).resolve().parent, [], (.7, .45), 59
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
OLD, NEW = (json.loads((HERE/x).read_text()) for x in ("_rime_earned_rows.json", "_earned_keys_rows.json"))
M0 = {(7, 10, 2): 2.378, (7, 10, 3): 1.972, (13, 19, 2): 3.870, (13, 19, 3): 2.940, (17, 25, 3): 3.599, (17, 25, 4): 3.035, (17, 25, 5): 2.737}

print("1. bytes: store; deposit; what each helper keeps of one deposit and of all, under a code with any T parts; a repair receives, after a deal and after a run")
store = lambda T, N, h: 32*(N - 1) + 32 + 32*comb(N - 1, h - 1) + 4480 + 64 + 32 + 16
deposit, HELP = (lambda s, N: s + 64*(N - 1) + 32), 1568 + 32
for T, N, h in M0:
    d = deposit(store(T, N, h), N); print("   groups, %d of %d, h = %d: %d; %d; %d, %d; %d, %d" % (T, N, h, store(T, N, h), d, -(-d//T), (N - 1)*-(-d//T), d + T*HELP + 6182 + 4160*N + 2592, d + T*HELP + 6182 + 8787*N))
for T, N in ((7, 10), (13, 19)):
    s = 32*comb(N - 1, T - 1) + 64; d = deposit(s, N); print("   pieces, %d of %d, %d seeds: %d; %d; %d, %d; deposit and boxes %d, public data about %d; Rime's repair: a helper sends %d, T of them %d" % (T, N, comb(N - 1, T - 1), s, d, -(-d//T), (N - 1)*-(-d//T), d + T*HELP, 69 + 4160*N + 6117 + 64*N + 4627*N, 1570 + 32*comb(N - 2, T - 1), T*(1570 + 32*comb(N - 2, T - 1))))
print("   a helper sends", HELP)
print("   all parts at a helper, each with a path of digests, over its own store:", ", ".join("%.1f" % ((N - 1)*(-(-deposit(s, N)//T) + 32*(N - 2).bit_length())/s) for s, T, N in [(32*comb(N - 1, T - 1) + 64, T, N) for T, N in ((7, 10), (13, 19))] + [(store(*x), *x[:2]) for x in ((13, 19, 3), (17, 25, 3), (17, 25, 5))]))
check("control: the stores at 17 of 25 are those of the specification, and a party holds 84 and 18,564 seeds", [store(17, 25, h) for h in (3, 4, 5)] == [14224, 70160, 345424] and (comb(9, 6), comb(18, 12)) == (84, 18564))

def falls(T, N, f, wrong, lost=()):
    """Seats below f are corrupt. A pair (j, p) gives the cover of j for p. A seat opens on T covers, and an open seat gives its covers for all others."""
    got = set(range(f)) | set(lost)
    while new := {p for p in range(N) if p not in got and len(got | {j for j, x in wrong if x == p}) >= T}: got |= new
    return len(got) >= T
def least(T, N, f, test, pairs): return next(n for n in range(len(pairs) + 1) if any(test(T, N, f, w) for w in combinations(pairs, n)))
rime = lambda T, N, f, wrong: all(any(not {a, b} & set(U) for a, b in wrong) for U in combinations(range(f, N), T - 1 - f))
def cliques(n, k): return sum(comb(n//k + (i < n % k), 2) for i in range(k))
print("2. wrong approvals that give the key, for f = 0, 1, ..: deposits | Rime's repair by pieces")
same = True
for T, N in ((2, 3), (3, 5), (4, 5)):
    a = [least(T, N, f, falls, [(j, p) for p in range(f, N) for j in range(f, N) if j != p]) for f in range(T)]; b = [least(T, N, f, rime, list(combinations(range(f, N), 2))) for f in range(T)]
    print("   %d of %d, by brute force:" % (T, N), a, "|", b); same &= a == [(T - f)*(T - f + 1)//2 for f in range(T)] and b == [cliques(N - f, N - T) for f in range(T)]
    own = [least(T, N, f, lambda T, N, f, w: falls(T, N, f, [x for x in w if x[0] != x[1]], {p for j, p in w if j == p}), [(j, p) for p in range(f, N) for j in range(f, N)]) for f in range(T)]
    print("      with hand-overs by the seat itself:", own); same &= own == [T - f for f in range(T)]
    if N == 5: check("control: Rime's counts at %d of 5 are the printed ones" % T, b == {3: [4, 2, 1], 4: [10, 6, 3, 1]}[T])
check("the counts equal (T - f)(T - f + 1)/2, T - f with hand-overs, and those of N - T cliques for Rime's", same)
for T, N in ((7, 10), (13, 19), (17, 25)):
    fs = (0, (N - 1)//3, T - 2, T - 1); print("   %d of %d, by these formulas, f = %s:" % (T, N, fs), [(T - f)*(T - f + 1)//2 for f in fs], "|", [cliques(N - f, N - T) for f in fs])

print("3. log2 of responses of one seat whose seeds were read, beside T - 1 cheaters: to the precision 1/rho^2 on the first part, on the scored rows; to round the first part, the scored rows (1,792 values, chance 1/2)")
print("   | a reader of T stores, from signatures of their set: to this precision, to round | responses of a seat and signatures of a set in 2^44 attempts")
need = lambda n: (2*ndtri(1 - log(2)/(2*n)))**2      # the precision at which n values all round right with chance 1/2
under = True
for key in ("narrower|two|13|19|groups 3", "narrower|two|17|25|groups 5", "narrower|two|17|25|groups 3", "narrower|level|17|25|groups 5"):
    r = OLD[key]; T = r["T"]; p1, p2 = TAU*T/r["s1"]**2, TAU*T*((256 - r["m"])/r["sa"]**2 + r["m"]/r["sb"]**2)/256; q1, q0 = TAU/r["s1"]**2, TAU/(r["s1"]**2 + 41400**2)
    fig = [log2(x) for x in (1/(RHO[0]**2*p1), 1/(RHO[1]**2*p2), need(1792)/p1, need(1792)/p2, 1/(RHO[0]**2*q1), need(1792)/q0, 2.0**44/r["D"], 2.0**44/r["attempts"])]
    print("   %s (%.0f kB): %.1f, %.1f; %.1f, %.1f | %.1f, at most %.1f | %.1f, %.1f; to round the scored rows takes 2^%.1f attempts, %.0f days at 1,000 a second" % (key, r["kB"], *fig, fig[3] + log2(r["D"]), 2**fig[3]*r["D"]/864e5)); under &= max(fig[:4]) < fig[6] and max(fig[4:6]) < fig[7]
check("each of these counts lies under what 2^44 attempts give", under)
TW = np.exp(1j*np.pi*np.arange(256)/256)
to, back = (lambda a: np.fft.fft(a*TW, axis=-1)), (lambda a: (np.fft.ifft(a, axis=-1)/TW).real)
def released(rng, s, x, sig, lm, n):
    """Least squares for s - x from n responses y + c s that passed the test on the rest x."""
    num, den, S, X = 0, 0, to(s), to(x)
    while n > 0:
        c = np.zeros((4096, 256)); np.put_along_axis(c, np.argpartition(rng.random((4096, 256)), TAU, axis=1)[:, :TAU], rng.choice([-1., 1.], (4096, TAU)), axis=1)
        C, y = to(c), rng.normal(0, sig, (4096, 256)); v = back(C*X); keep = np.flatnonzero(np.log(rng.random(4096)) <= -(y*v).sum(1)/sig**2 - (v*v).sum(1)/(2*sig**2) - lm)[:n]
        num, den, n = num + (C[keep].conj()*(to(y[keep]) + C[keep]*S)).sum(0), den + (abs(C[keep])**2).sum(0), n - len(keep)
    return back(num/den)
rng = np.random.default_rng(1); s, x = np.round(rng.normal(0, 14, 256)), rng.normal(0, 1, 256); e = released(rng, s, x, 1000, .74, 60000); want = 1e6/(TAU*60000)
check("control: 60,000 tested responses at the deviation 1,000 give s with an error of variance %.2f if the rest is known (formula %.2f), and %.2f if it is not (%.2f)" % (((e + x - s)**2).mean(), want, ((e - s)**2).mean(), want + (x*x).mean()),
      abs(((e + x - s)**2).mean()/want - 1) < .25 and abs(((e - s)**2).mean()/(want + (x*x).mean()) - 1) < .2)
n = round(need(256)*40**2/TAU); won = [[(np.round(released(rng, s, 0*x, 40, 0, k)) == s).all() for _ in range(40)] for k in (n//2, n, 2*n)]
check("control: rounding finds one polynomial in %d, %d and %d of 40 runs at half, once and twice the count of the formula" % tuple(map(sum, won)), sum(won[0]) < 6 and 10 <= sum(won[1]) <= 30 and sum(won[2]) > 34)

def views(k):
    """Inner copies among g holders with their windows and variances, and for each set of signers among them the weights of their summed rests on these copies."""
    g, w = k.m, {p: float(v) for p, v in k.weights(k.t).items()}; mask = lambda z: sum(1 << i for i in z)
    cp = [(mask(Z), mask(H), z) for z in range(1, g + 1) for Z in combinations(range(g), z) for H in windows(Z, k.h)]; W = np.zeros((2**g, len(cp)))
    for S in range(1, 2**g):
        for a, (Z, H, z) in enumerate(cp):
            j = (Z & S).bit_count()
            if j and (z <= k.g0 or j == 1): W[S, a] = (H & S).bit_count()*w.get((z, j), 0)
    return cp, np.array([float(k.alpha[z]) for *_, z in cp]), W
def left(a, rows):
    """The variance of <a, X> given the values <row, X>, for independent standard normals X."""
    G, b = rows @ rows.T, rows @ a; d = np.sqrt(np.diag(G)); lam, U = np.linalg.eigh(G/np.outer(d, d)); u = U.T @ (b/d); on = lam > 1e-11*lam[-1]
    return float(a @ a - (u[on]**2/lam[on]).sum())
def after(k, V, read, rho, alone, w=1.0):
    """The key as a form in hidden copies and the noise of the parts, and the views of all signer sets that miss the read seats (or of single signers)."""
    cp, var, W = V; hid = np.array([not H & read for _, H, _ in cp]); own = np.array([z == 1 for *_, z in cp])/k.m; sd = np.sqrt(np.append(w*var[hid], 8*k.m/rho**2))
    sets = [S for S in range(1, 2**k.m) if not S & read and (S.bit_count() == 1 or not alone)]; a = np.append(own[hid], 1)
    return a*sd, (a - np.hstack([W[sets][:, hid], np.zeros((len(sets), 1))]))*sd
print("4. variance left of the hidden key after r more seats were read and never sign again, least and mean over seats and parts: from single holders beside T - 1 cheaters | from all sets, with other copies handed out")
VV, zero, ones = {}, [], True
for c in ((7, 10, 3), (13, 19, 3), (17, 25, 3), (17, 25, 5)):
    k = KEYS[c]; V = VV[c] = views(k); ones &= abs(V[2][1:].sum(1) - 1).max() < 1e-9; out = []
    for alone in (True, False):
        for r in range(4):
            x = [left(*after(k, V, sum(1 << i for i in R), rho, alone)) for R in combinations(range(k.m), r) for rho in RHO]; out.append("%.2f, %.2f" % (min(x), np.mean(x)))
            if r == 0: zero.append(min(x))
    print("   %d of %d, h = %d: r = 0 to 3: %s | %s" % (*c, "; ".join(out[:4]), "; ".join(out[4:])), flush=True)
check("control: weights on inner copies sum to 1 for each set, and with no seat read at least 1 is left (%.3f to %.3f from all sets)" % (min(zero[1::2]), max(zero[1::2])), ones and min(zero) >= 1 and max(zero[1::2]) < 1.1)

print("5. generations on seeds of their own. The term rho^2/8g of a key that no generation ties, in both parts:", "; ".join("%d of %d %.4f, %.4f" % (T, N, *[x*x/(8*(N - T + 1)) for x in RHO]) for T, N in ((7, 10), (13, 19), (17, 25))))
def two(c, w1, w2, rho):
    """The key is tied to the first generation. The second has copies of its own, and all its sets show the key less their rests."""
    k, V = KEYS[c], VV[c]; a, rows = after(k, V, 0, rho, False, w1); W = V[2][1:]*np.sqrt(w2*V[1])
    return left(np.append(a, 0*V[1]), np.vstack([np.hstack([rows, np.zeros((len(rows), len(V[1])))]), np.hstack([np.repeat(a[None], len(W), 0), -W])]))
got = {w: min(two(c, *w, rho) for c in VV for rho in RHO) for w in ((1, 1), (2, 2), (1.5, 3), (1.25, 5))}
check("two generations leave %.2f at the factors 1 and 1, and %.3f, %.3f and %.3f at 2 and 2, 1.5 and 3, 1.25 and 5" % tuple(got.values()), got[1, 1] < .55 and min(list(got.values())[1:]) >= 1)
print("   kB sent and attempts at the factor w on the variance of rests, narrower key, no check: two bits lost; all but 1.5 bits of the room given to the proof")
worst = 0
for T, N, h in KS.SIZES:
    rows = [[NEW.get(KS.name((T, N, h, w, lv))) for lv in ("two", "level")] for w in KS.WS]; worst = max([worst] + [RE.exact(r)["mlwe"] - r["L"] for x in rows for r in x if r])
    print("   %d of %d, h = %d:" % (T, N, h), " | ".join("w = %g: %s" % (w, "; ".join("%.0f, %.0f" % (r["kB"], r["attempts"]) if r else "none" for r in x)) for w, x in zip(KS.WS, rows)), flush=True)
check("by the formulas each row loses at most %.2f bit more than it aims at" % worst, worst < .1)
more = {lv: max(RE.exact(dict(r, lu=r["lu"] + 1, at=tuple(r["at"][:-1]) + (r["lu"] + 1,)))["mlwe"] - RE.exact(r)["mlwe"] for k_, r in NEW.items() if k_.endswith(lv)) for lv in ("two", "level")}
check("a union over the rests of two generations costs at most %.2f and %.2f bit more" % (more["two"], more["level"]), more["two"] < .1 and more["level"] < .45)
check("control: at w = 1 the search returns the printed rows", all(abs(NEW[KS.name((T, N, h, 1, lv))]["kB"]/x - 1) < .01 for (T, N, h), y in (((17, 25, 5), (511, 379)), ((13, 19, 3), (129, 101))) for lv, x in zip(("two", "level"), y)))
j = (13, 19, 3, 2, "two"); x = KS.find(j, NEW[KS.name(j)])[1]["kB"]; check("a stored row is found again on its shape (%.0f kB)" % x, abs(x/NEW[KS.name(j)]["kB"] - 1) < .001)

print("6. the bound m >= E f (T - 1)/((T - f) T^2): the factor on E and the largest E at each m_0, for f = T - 1 and for a third")
coef = lambda T, f: f*(T - 1)/((T - f)*T*T)
for (T, N, h), m in M0.items(): print("   %d of %d, h = %d, m_0 = %.3f:" % (T, N, h, m), "; ".join("f = %d: %.3f, %.1f" % (f, coef(T, f), m/coef(T, f)) for f in (T - 1, (N - 1)//3)))
check("control: the factor at 17 of 25 with eight read is 0.049", round(coef(17, 8), 3) == .049)
r = OLD["narrower|two|17|25|groups 5"]; b2 = r["nu"]**2/(17*r["m0"])
print("   part (a) on the row of 511 kB: b = %.4f; epochs at ln(J/p) for p = 1/%.0f and J = 1, 20, 5 * 2^16:" % (sqrt(b2), r["attempts"]), "; ".join("f = %d: %s" % (f, ", ".join("%.0f" % (2*(17 - f)*log(J*r["attempts"])/(f*16*b2)) for J in (1, 20, 5*2**16))) for f in (16, 8)))
check("control: part (a) gives 341 epochs for each unit at b = 0.0203 and eight read", abs(2*9/(8*16*.0203**2) - 341) < 1)
print("7. several lists: bits on the term for ML-KEM-1024 at 17 of 25 for 2^10 seeds and for one list: %.1f, %.1f; these seeds fill 41 lists, %.1f bits" % (log2(1024*24), log2(72), log2(41)))
print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
