"""Numeric conditions and sums of proofs/moulin-signing.md and proofs/moulin-unaided.md.

Run: python3 proof_bounds.py
It prints each condition with pass or FAIL. Then it alters one constant at a time, and
names the checks that fail. Logarithms are to base 2.
"""
import sys
from decimal import Decimal as D, getcontext
from math import lgamma, log, log2, pi, sqrt, e, exp, log1p
getcontext().prec = 90

q = 8380417
P = 240 * q * 2**13 + 1
VAR = 472433829120            # sigma_x^2
U = 6 * VAR
J, OMEGA, CELL = 2**31, 3 * 2**42, 2**37
TH = [35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929,
      34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152,
      22182373592940, 14379542418763, 2514429550063]
BASE = dict(
    cap0=181888, cap1=3184000000, capc=1250,
    small=dict(g=(5, 20), lo=1341888974713, hi=10705314658420,
               d1=(20, 715 * 2**44), d2=(19, 925 * 2**41)),
    large=dict(g=(6, 24), lo=1608560234020, hi=10207528307714,
               d1=(20, 658 * 2**44), d2=(19, 754 * 2**41)),
    s=13.2, th=TH, wide=13)
LOPSIDED = [((4, 20), 205062, 2441406250, 1101273326709, 11154463868027, (20, 715 * 2**44), (19, 925 * 2**41)),
            ((5, 30), 250040, 3600000000, 1516013002906, 10380283139127, (20, 508 * 2**44), (19, 830 * 2**41))]

def weights(m):
    a = [1, 6]
    while len(a) < m:
        a.append(7 * a[-1] - a[-2])
    return a[:m]

def chain(ws, s):
    """Nominal width, and ln of the factor by which the sums exceed a Gaussian density."""
    tot, ln, tau_min = ws[0] ** 2, 0.0, 1e9
    for w in ws[1:]:
        tau = s / sqrt(1 + w * w / tot)
        tau_min = min(tau_min, tau)
        ln += 2.0001 * exp(-2 * pi * pi * tau * tau)
        tot += w * w
    return s * sqrt(tot), ln, tau_min

def table_excess(s):
    """ln of the largest ratio of a table draw's mass to the mass of D_s."""
    s2 = 2 * D(str(s)) ** 2
    r = [(-D(k * k) / s2).exp() for k in range(0, 400)]
    cut = r[0] + 2 * sum(r[1:156])
    full = r[0] + 2 * sum(r[1:])
    M = [int(2**128 * r[k] / cut) for k in range(156)]
    worst = max(D(M[k]) / 2**128 / (r[k] / full) for k in range(1, 156))
    zero = (1 - D(2 * sum(M[1:])) / 2**128) / (r[0] / full)
    return float(max(worst, zero) - 1)

def lse(xs):
    m = max(xs)
    return m + log2(sum(2 ** (x - m) for x in xs))

def dual_mean(sr1, sr2):
    """log2 of the bound on the mean of dual(A), by the sum over ideals."""
    n, lq = 256, log2(q)
    def logT(sr):
        t = q / (2 * pi * sr)
        s = t * sqrt(2 * pi)
        L, small = [0.0] * (n + 1), [None] * (n + 1)
        for j in range(n, -1, -1):
            best = (n - j) * log2(s) + 1e-9
            C = q ** (j / n) / (s * 16) * (1 - 1e-12)
            if C > 1 / sqrt(2 * pi):
                k = n * (log2(C * sqrt(2 * pi * e)) - pi * C * C * log2(e))
                if k < -1:
                    small[j] = k + 1
                    best = min(best, log2(1 + 2 ** max(small[j], -1000)))
            if j < n:
                best = min(best, lq + L[j + 1])
            L[j] = best
        return L, small
    (L1, _), (L2, s2) = logT(sr1), logT(sr2)
    terms = []
    for j in range(n):
        two = 6 * L2[j]
        if s2[j] is not None and s2[j] < -10:
            two = min(two, s2[j] + log2(6.1))
        lc = (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2)
        terms.append(lc + two + 5 * (L1[j] - (n - j) * lq))
    terms.append(log2(2 * 2816) - 2 * pi * pi * min(sr1, sr2) ** 2 * log2(e) + 1)
    return lse(terms)

def noise(th):
    """Relative error of the masses of (E - sum V)/J, the smoothing error, and c_E."""
    u = D(U)
    up = dn = D(1)
    norm = D(1)
    for i in range(11):
        w = (-D(2**i * J) / u).exp()
        p1, p0 = w / (1 + w), 1 / (1 + w)
        r1, r0 = D(th[i]) / 2**46 / p1, (1 - D(th[i]) / 2**46) / p0
        up *= max(r1, r0); dn *= min(r1, r0); norm *= 1 + w
    w = (-D(2**42) / u).exp()
    z = 1 + w + w * w
    rs = [(1 - D(th[11]) / 2**46) * z, D(th[11] - th[12]) / 2**46 * z / w, D(th[12]) / 2**46 * z / (w * w)]
    up *= max(rs); dn *= min(rs); norm *= z
    h4 = (((D(J) / u).exp() - 1) / 2) ** 4
    gbar = ((D(J) / u).exp() - 1) / (((1 / u).exp() - 1) * J)      # mean of exp(a/U) on [0, J)
    cE = gbar ** 4 / J / norm
    return float(max(up - 1, 1 - dn)), float(h4), cE

def run(c, out=print):
    ok = True
    def chk(name, cond, val):
        nonlocal ok
        ok &= bool(cond)
        out(("pass " if cond else "FAIL ") + name + ": " + val)
    th = 1 - 1 / P
    tab = table_excess(c['s'])
    err, h4, cE = noise(c['th'])
    scale = 1.07 / P
    chk("noise error", err + h4 + scale < 2 ** -41, f"{err:.3g} + {h4:.3g} + {scale:.3g} against {2**-41:.3g}")
    gmax = 16 * 1280 + 16 * 16 * 1536
    chk("key test never wraps", 63.5 * gmax**2 < P, f"{63.5*gmax**2/P:.3f} P")
    chk("public vector never wraps", (2**20 + 2561) * q < P and P - 2561 * q > 2**20 * q, f"P/q = {P//q}")
    res = {}
    for name in ("small", "large"):
        r = c[name]; g1, g2 = r['g']
        tmax, tcap = (r['lo'] - 4 * J) / U, (OMEGA - r['hi']) / U
        B = min(tmax / 9, tcap / 16.8)
        chk(name + " lifts", (P - 1) % (2 * g1 * q) == 0 and (P - 1) % (2 * g2 * q) == 0 and g2 == 4 * g1, str(r['g']))
        shift = 4 * g1 * g1 * (49 * c['cap0'] + 2 * sqrt(c['capc'] * c['cap1']))
        chk(name + " shift", shift <= th * th * B * B * VAR, f"needs {sqrt(shift/VAR)/th:.8f}, B = {B:.8f}")
        chk(name + " rejection theorem", B <= 0.06273, f"B = {B:.7f}")
        chk(name + " scale of theta", tcap + B * B < 1.07 and B * B < tmax, f"theta_cap = {tcap:.5f}, theta_max = {tmax:.5f}")
        geo = 1 / (1 - (-1 / D(U)).exp())
        f = lambda j: (-D(j) / U).exp()
        pinf = float(cE * f(r['lo']) * geo); pmax = float(cE * (f(r['lo']) - f(r['hi'])) * geo)
        chk(name + " public chance", pmax <= 0.738 and pmax * exp(9 * B) <= 0.989 and pinf + 2**-41 <= 0.738,
            f"p0 <= {pmax:.4f}, p0 e^9B <= {pmax*exp(9*B):.4f}, late game {-log2(1-pmax):.3f} bits, p_inf = {pinf:.4f}")
        chk(name + " window", r['lo'] - tcap * U + P > OMEGA + 4 * J and r['hi'] - r['lo'] >= 3 * CELL, f"{(r['hi']-r['lo'])/CELL:.1f} cells")
        sr, lnmax, taumin = [], 0, 1e9
        for (m, last), g in ((r['d1'], g1), (r['d2'], g2)):
            w, ln, tau = chain(weights(m) + [last], c['s'])
            se = w / P
            rest = se * se - th * th * VAR / (640 * g * g)
            sr.append(sqrt(rest) if rest > 0 else 1e-9)
            lnmax = max(lnmax, ln + (m + 1) * tab)
            taumin = min(taumin, tau)
        chk(name + " dither sampler", lnmax < 2 ** -98.9 and taumin > 1.9258 and tab < 2 ** -104.04,
            f"2^{log2(lnmax):.2f}, inner width {taumin:.5f}, table 2^{log2(tab):.3f}")
        dm = dual_mean(*sr)
        chk(name + " smoothing", dm < -441, f"sigma_r = {sr[0]:.1f}, {sr[1]:.1f}; mean of dual 2^{dm:.1f}")
        res[name] = dm
    chk("offsets differ", 25 + 1536 * log2((2 * 1025 * q / 2**14 + 1) / q) < -4500, f"2^{25 + 1536*log2((2*1025*q/2**14+1)/q):.0f}")
    ps = 13 + 768 * (1 + 20 + 2 * log2(512 / q))
    ps2 = 13 + 1536 * log2(2**19 / q)
    chk("fresh points", ps < -5360 and ps2 < -6100, f"2^{ps:.1f}; second form of Open 2^{ps2:.0f}")
    sW, lnW, _ = chain(weights(c['wide']), c['s'])
    lnW += c['wide'] * tab
    chk("wide sampler", lnW < 2 ** -98.9, f"sigma_W = 2^{log2(sW):.3f}, excess 2^{log2(lnW):.2f}")
    cap, vg = 16 * 1280, (256**2 - 1) / 12
    def lnF(a):      # ln F_cv for one conversion, at order a
        phi = a * (a - 1) / (2 * sW * sW)
        b = phi * cap * (vg + 320) / (1 - 2 * phi * vg * cap)
        return (phi * cap + 21 * b + 2**-100) / a
    worst = max(lnF(a) / (a - 1) for a in (2, 2**8, 2**12, 2**14, 2**16))
    chk("conversion rate", worst < 2 ** -43.5, f"2^{log2(worst):.3f} (alpha - 1)")
    top = (2**16) ** 2 / (2 * sW * sW) * 21 * (128 * 4 * 1280) ** 2
    lh = 1 + 12 * log2(P) - 200 - 2 * top * log2(e)
    chk("weights concentrate", lh > 301 and 512 + 1280 * log2(9) < 2**13, f"range e^{top:.2f}, exponent 2^{lh:.0f}")
    chk("seed of rho", 256 - 10 * log2(P) < -183, f"2^{256 - 10*log2(P):.2f}")
    pre = 2816 * log2(9) - 1536 * log2(q)
    chk("no preimage of a uniform t", pre < -26000, f"2^{pre:.0f}")
    chk("a preimage signs with the nonce 0", 49 * 4 < 2**19 - 196 and 49 * (4096 + 4) < (q - 1) // 32, f"{49 * (4096 + 4)} against {(q - 1) // 32}")
    qc = 1048573
    hid = -1 + (1792 * log2(qc) - 36352) / 2
    chk("hiding", hid < -257, f"2^{hid:.4f}")
    m = [exp(-k * k / (2 * 3.2 * 3.2)) for k in range(200)]
    z = m[0] + 2 * sum(m[1:])
    l1 = min(-t * 131070 + 36352 * log((m[0] + 2 * sum(m[k] * exp(t * k) for k in range(1, 200))) / z)
             for t in (i / 1000 for i in range(1, 600))) * log2(e)
    n = 127 * 12 * 1024
    eps = 4050**2 / (n * 3.2 * 3.2) - 1
    l2 = 5 - n * (eps - log1p(eps)) / 2 * log2(e)
    chk("trapdoors are short", 7 + l1 < -295 and l2 < -295 and 2 * 131070 < min(2**18, qc - 3 * 2**18), f"2^{7 + l1:.0f}, 2^{l2:.0f}")
    keep = min(P / 2**44, q / 2**23, 1 - 591 / 2**50, 1 - 207 / 2**34, 1 - 1103 / 2**46)
    capw = max(-2 * (keep * (2 * k + 1024) - k) ** 2 / (2 * k + 1024) for k in range(0, 200000, 7)) * log2(e)
    chk("caps on draws", capw < -1000, f"2^{capw:.0f}")
    tail = lambda k, p: -(2 * k + 1024) * (lambda x: x * log2(x / p) + (1 - x) * log2((1 - x) / (1 - p)))(k / (2 * k + 1024))
    chk("caps on draws of interval masks", max(tail(24, 9 / 16), tail(16384, 3 / 4)) < -1000, f"2^{tail(24, 9 / 16):.0f}, 2^{tail(16384, 3 / 4):.0f}")
    ch = 2 * 2.0**(128 - 513) + 2 * 2.0**(76 - 257) + 255 * 2.0**(64 + 38 - 256) + 255 * 2.0**(64 - 256) + 2.0**-900
    chk("channels", ch < 2.0**-146.001 and 2.0**-146.001 + 2.0**(180 - 512) < 2.0**-146, f"2^{log2(ch):.4f}")
    # sums at the caps
    Qs, Qrun, Qrs, Qh = 2.0**60, 2.0**64, 2.0**22, 2.0**180
    ns = 1 + Qrs
    fin = ((3 * 2816 + 2) * Qs + (1280 + 21 + 12) * 2.0**50) * 2.0**-400
    void = lambda lq: min(2.0**(lq - 43.5) * (a - 1) * log2(e) - 139 * (1 - 1 / a) for a in range(2, 2**16 + 1))  # Theorem A with 2^-139 alone for Pi_2
    chk("finite draws", fin < 2.0**-325 and void(50) > 0 > void(49), f"2^{log2(fin):.1f} up to 2^50 conversions, where the bound of Theorem A is 2^{void(50):.0f} or more; control, at 2^49: 2^{void(49):.0f}")
    chk("dither factor", 2816 * 2**-98.9 + 2**-240 < 2**-87.4, f"2^{log2(2816*2**-98.9):.2f}")
    mac = (Qs + 2 * Qrun + 2 + 3 * Qrs) / P**3
    hidc = (2 + Qrun + 2 * Qrs) * 128 * (ns + 1) * 2**hid
    chk("false values (hiding: lattice commitment)", hidc < 2.0**-163.9, f"MAC 2^{log2(mac):.2f}, hiding 2^{log2(hidc):.2f}, P^-3 = 2^{-3*log2(P):.2f}")
    seed = ns * Qh * 2.0**-512 + (ns + 1) * 2.0**-294
    seedl = seed + ns * ns * 128 * (ns + 1) * 2**hid
    chk("reseeding", seed < 2.0**-271 and seedl < 2.0**-182.9, f"2^{log2(seed):.2f}; lattice commitment 2^{log2(seedl):.2f}")
    chk("q_c is a prime, 5 mod 8", qc % 8 == 5 and all(qc % k for k in range(2, 1025)), str(qc))
    small = 2.0**40 * 2**-130.7 + 2.0**-271 + (3 * 2.0**40 + 2 + 3 * Qrs) / P**3 + 2.0**-138.9
    chk("floor at 2^40 runs and attempts", small < 2.0**-89, f"2^{log2(small):.2f}")
    lc = (lgamma(257) - lgamma(50) - lgamma(208)) / log(2) + 49
    out(f"      challenges 2^{lc:.2f}; quantum search meets 2^-65.6 at 2^{(lc - 65.6 - 2)/2:.1f} queries; 120 Q^3 2^-512 at 2^{(512 - 65.6 - log2(120))/3:.1f}")
    chk("factor of the rejection theorem", exp((2**-3 + 1) / 512) < 1.0022 and exp((2 + 16) / 512) < 1.036, f"{exp(1.125/512):.7f}, {exp(18/512):.5f}")
    for a in (2**12, 2**14):
        x = 1.0022 * (2.0**(2 * 180 - 513) + (1 + 2**-178) * 2.0**-254) ** (511 / 512) + 2.0**-139
        x = 2.0**-200 + exp(Qs * 2**-87.4) * x
        k = exp(Qs * 2**-87.4) * 1.0022
        F = exp(ns * (a - 1) * 2**-43.5 + ns * 2**-88.5)
        floorA, facA, power = F * x ** (1 - 1 / a), F * k ** (1 - 1 / a), (511 / 512) * (1 - 1 / a)
        Fe = exp(Qrun * 2**-75.78)
        tot = Qrun * 2**-130.7 + 2.0**-271 + Fe * (mac + floorA + Qrun * 2.0**-300)
        out(f"      alpha 2^{int(log2(a))}: power {power:.6f}, factor {facA:.4f} ({facA*Fe:.4f} with the engine), "
            f"2^-128 becomes 2^{log2(facA) - 128*power:.2f}, floor of Theorem A 2^{log2(floorA):.2f}, floor of one key 2^{log2(tot):.2f}")
    out(f"      a run pays 2^{log2(2**-130.7 + 2 / P**3):.2f}; ciphertexts for 2^22 resharings: 2^{22+log2(25*74):.1f} at N = 25, 2^{22+log2(128*383):.1f} at N = 128; factors in bits: MLWE_6 {12+log2(ns+1):.1f}, "
        f"MLWE_38 {8+log2(ns)+64:.1f}, RLWE {log2(5)+64:.1f}, MLWE_com {log2(127*(ns+1)):.1f}")
    rate = 250040 * (1 + 21 * (vg + 320) / (1 - 2.0**32 / (sW * sW) * vg * 250040)) / (2 * sW * sW)
    out(f"      lopsided key: conversion rate 2^{log2(rate):.2f}, preimage 2^{1280*log2(31) + 1536*log2(7/q):.0f}, key test {63.5*250040**2/P:.2f} P")
    lb = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
    chk("six values in C9 bear a choice of survivors", lb(128, 64) - 6 * log2(P) < -139,
        f"at most 2^{lb(128, 64) - 6*log2(P):.1f}; with three values 2^{lb(25, 17) - 3*log2(P):.1f}, 2^{lb(100, 67) - 3*log2(P):.1f} and 2^{lb(128, 65) - 3*log2(P):.1f} at 17 of 25, 67 of 100 and 65 of 128")
    for g, cap0, cap1, lo, hi, d1, d2 in LOPSIDED:
        B = min(D(lo - 4 * J) / U / 9, D(OMEGA - hi) / U / D("16.8"))
        shift = 4 * g[0] ** 2 * (49 * cap0 + 2 * (D(c['capc']) * cap1).sqrt())
        geo, f = 1 / (1 - (-1 / D(U)).exp()), lambda j: (-D(j) / U).exp()
        pinf, pmax = float(cE * f(lo) * geo), float(cE * (f(lo) - f(hi)) * geo)
        sr = [sqrt((chain(weights(m) + [w], c['s'])[0] / P) ** 2 - th * th * VAR / (640 * x * x)) for (m, w), x in zip((d1, d2), g)]
        chk(f"lopsided row {g}", shift <= (1 - D(1) / P) ** 2 * B * B * VAR and B <= D("0.06273") and pmax * exp(9 * float(B)) < 0.98 and pinf < 0.69 and dual_mean(*sr) < -441,
            f"B = {B:.8f}, p0 <= {pmax:.4f}, p0 e^9B <= {pmax*exp(9*float(B)):.4f}, late game {-log2(1-pmax):.3f} bits, p_inf = {pinf:.4f}, mean of dual 2^{dual_mean(*sr):.0f}")
    top = (2**16) ** 2 / (2 * sW * sW) * 21 * (128 * sqrt(1280 * 250040)) ** 2
    lh = 1 + 12 * log2(P) - 180 - 2 * top * log2(e)
    chk("lopsided weights concentrate", lh > 301, f"range e^{top:.2f}, exponent 2^{lh:.1f} at the deviation 2^-90; factor {exp(ns * (2**14 - 1) * rate) * 1.0022:.3f} at alpha 2^14")
    return ok

def plants():
    import copy
    edits = [("cap0", lambda c: c.update(cap0=190000)), ("capc", lambda c: c.update(capc=1500)),
             ("window low", lambda c: c['small'].update(lo=c['small']['lo'] - 10**10)),
             ("window high", lambda c: c['large'].update(hi=c['large']['hi'] + 10**10)),
             ("window moved up", lambda c: c['large'].update(lo=c['large']['lo'] + 10**10, hi=c['large']['hi'] - 2 * 10**10)),
             ("dither narrow", lambda c: c['large'].update(d2=(19, 700 * 2**41))),
             ("dither weight", lambda c: c['small'].update(d1=(19, 715 * 2**44))),
             ("threshold", lambda c: c['th'].__setitem__(12, c['th'][12] + 3)),
             ("wide masks", lambda c: c.update(wide=12)), ("table width", lambda c: c.update(s=12.5))]
    seen = 0
    for name, f in edits:
        c = copy.deepcopy(BASE); f(c); lines = []
        ok = run(c, lines.append)
        seen += not ok
        print(("seen   " if not ok else "MISSED ") + name + ": " + "; ".join(l[5:].split(":")[0] for l in lines if l.startswith("FAIL")))
    return seen == len(edits)

if __name__ == "__main__":
    good = run(BASE)
    sys.exit(0 if plants() and good else 1)
