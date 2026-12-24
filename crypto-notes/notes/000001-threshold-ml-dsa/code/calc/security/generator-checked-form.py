#!/usr/bin/env python3
"""Toy of Graupel's checked form (one-time keys, commit and open), at the level of opened sums, with few keys so that
false passes can be counted. The attacker holds the coordinator and all parties but one, and knows the true statistic v.
Run: python3 code/calc/security/generator-checked-form.py   (numpy; five seconds). Expected: rates near the bounds, each plant broken, PASS."""
import numpy as np, sys
p = 769; TT = p**4; rng = np.random.default_rng(5)
TA = zip([36,28,26,27,38,17,35,26,26,21,19,17,19,17,16], [14,7,4,7,10,16,22,24,26,31,27,32,32,40,137])
TB = zip([40,36,32,32,28,28,24,24,20,20,20,16,16,16,16], [27,21,25,41,49,68,77,63,75,99,112,134,137,202,140])
def table(T):
    t = [0]*33
    for L, v in T: t += [v]*L + [-v]*L
    return np.array(t)
A, B = table(TA), table(TB)
def keys(n): r = rng.integers(0, p, (4, n)); return A[r[0]] + B[r[1]] + 32*(A[r[2]] + B[r[3]])      # a key: two units, weights 1 and 32
n = 4_000_000; al = keys(n); mode = int(np.bincount(al % p, minlength=p).argmax()); ok = True
F = lambda T, u: np.fft.fft(np.bincount(T*u % p, minlength=p)/p)
bound = float(np.fft.ifft(F(A, 1)*F(B, 1)*F(A, 32)*F(B, 32)).real.max()); print("largest chance of a residue, exact: 2^%.3f; 21 keys: 2^%.1f" % (np.log2(bound), 21*np.log2(bound))); ok &= -9.50 < np.log2(bound) < -9.49
print("one key, best guess fixed before the opening; bound %.6f" % bound)
for j in range(4):           # delta = p^j: the check alpha v' = alpha v + e passes if e = -alpha delta mod p^4
    al = keys(n); guess = mode if j == 3 else int(np.bincount(keys(n) + 20000).argmax()) - 20000
    rate = float(((al - guess)*p**j % TT == 0).mean()); print(f"  delta = p^{j}: {rate:.6f}"); ok &= rate < bound*1.05
rate = float(((keys(n) - mode) % p == 0).mean()); print(f"  rejected attempt, error -beta guessed: {rate:.6f}"); ok &= bound*.9 < rate < bound*1.05
def play(form, runs=2000, L=3):      # the check on v' with L keys; the attacker moves the top digit and adds errors to both sums
    passed, last = 0, None; lasting = keys(L)
    for _ in range(runs):
        a = [int(x) for x in (lasting if form == "keys used again" else keys(L))]; v = int(rng.integers(0, TT)); vp = (v - 385*p**3) % TT
        sums = ([x % TT for x in a], [x*v % TT for x in a])                     # what the honest opening shows
        known = sums[0] if form == "no commitment" else last if form == "keys used again" and last else [mode]*L
        e = [(-x*385*p**3) % TT for x in known]                                 # added to the sum of alpha v
        passed += all(s*vp % TT == (t + d) % TT for s, t, d in zip(*sums, e)); last = sums[0]
    return passed/runs
for form in ("sound", "no commitment", "keys used again"):
    r = play(form); print(f"false v' passes, {form}: {r:.4f}"); ok &= (r == 0) if form == "sound" else (r > .99)
rg = lambda v: 32*(v//p**3)//p
rej = lambda v, top: 0 if 5 <= (rg(v) - top) % 32 <= 25 else 1
def faulty(guard, fa=1, fp=1, fb=1, fq=1, empty=0, fails=1, skip=0, off=0, runs=300, L=3, kap=2):
    """Factors on the ciphertexts of alpha, alpha v, beta and beta times the window. guard: v' = 0 is refused, and two windows hold (2, 3) and (5, 4); off shifts both.
    The coordinator alone, with the best reply for the known fault. Returns (accepted attempts signed on honest replies, rejected ones released)."""
    out = [0, 0]
    for r in range(2*runs):
        a, b = [[0]*L if empty else [int(x) for x in keys(L)] for _ in range(2)]; v = int(rng.integers(0, TT)); bad = r % 2
        top = (rg(v) - int(rng.integers(26, 37) if bad else rng.integers(5, 26))) % 32
        vp = v if not bad else (v + 385*p**3) % TT if empty or skip == 4 else fp*v*pow(fa, -1, TT) % TT if fa else v
        if guard and vp == 0: continue
        k = kap*guard; one = skip == 4 or all(fa*x*vp % TT == fp*x*v % TT for x in a)
        f = fails*rej(vp, top); two = skip == 5 or all(fq*x*(k + off + f) % p == k*fb*x % p and (not guard or fq*x*(5 + off - f) % p == 5*fb*x % p) for x in b)
        out[bad] += one and two
    return tuple(out)
print("faults: (signed of 300 accepted, released of 300 rejected) with no guard; with the guards")
for nm, kw, want in (("none", {}, "SS"), ("one-hot ciphertext or product by beta zero", dict(fq=0), "ON"), ("products by alpha zero", dict(fp=0), "ON"), ("ciphertext of alpha zero", dict(fa=0), "NN"),
                     ("ciphertext of beta zero", dict(fb=0), "SN"), ("product by beta doubled", dict(fq=2), "SN"), ("products by alpha doubled", dict(fp=2), "OO"), ("keys empty", dict(empty=1), "OO"), ("windows one too low", dict(off=-1), "ON"), ("windows one too high", dict(off=1), "NN"),
                     ("window says accept", dict(fails=0), "OO"), ("test of round 4 skipped", dict(skip=4), "OO"), ("test of round 5 skipped", dict(skip=5), "OO")):
    r = [faulty(g, **kw) for g in (0, 1)]; got = "".join("O" if x[1] else "S" if x[0] == 300 else "N" if x[0] == 0 else "?" for x in r); print(f"  {nm}: {r[0]}; {r[1]}", "" if got == want else "UNEXPECTED"); ok &= got == want
# plant: the verdict's tags open before the check on v'. The bit at a false v' then depends on |c s|, which the true bit does not.
def rate_of(b, lo, hi, m=40_000_000):
    th = rng.normal(-b*b/2, b, m); e = rng.exponential(1, m); return float(((th + e >= lo) & (th + e < hi)).mean())
import math
ex = lambda b, lo, hi: (lambda F: F(lo) - F(hi))(lambda t: 0.5*math.erfc((t + b*b/2)/(b*math.sqrt(2))) + math.exp(-t)*0.5*math.erfc((-(t + b*b/2) + b*b)/(b*math.sqrt(2))))
for name, lo, hi in (("true window [0.57, 4.4)", .57, 4.4), ("false window [0, 3.8)", 0., 3.8)):
    d = abs(ex(.061, lo, hi) - ex(.055, lo, hi)); print(f"{name}: chance moves by {d:.1e} between |c s| = 0.055 and 0.061"); ok &= (d < 1e-12) if lo else (d > 1e-3)
s = rate_of(.061, 0., 3.8, 4_000_000); print("control: closed form %.4f, sampled %.4f" % (ex(.061, 0., 3.8), s)); ok &= abs(s - ex(.061, 0., 3.8)) < 5e-4
print("PASS" if ok else "FAIL"); sys.exit(not ok)
