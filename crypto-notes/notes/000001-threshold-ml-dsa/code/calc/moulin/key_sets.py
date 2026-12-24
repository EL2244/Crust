#!/usr/bin/env python3
"""Conditions and sums of proofs/moulin-key-sets.md: key sets 0 to 3 of unaided Moulin.

Run: python3 key_sets.py
It prints each condition with pass or FAIL, and the figures of Tables 1 and 2. Then it alters one constant at a time
and names the checks that fail. Formulas come from proof_bounds.py. Logarithms are to base 2, and no value is secret.
"""
import copy
import sys
from decimal import Decimal as D
from math import ceil, exp, log2, pi, sqrt

from engine_layouts import EXPECTED
from proof_bounds import CELL, J, OMEGA, P, TH, U, VAR, chain, dual_mean, lse, noise, q, table_excess, weights

STD = dict(cap0=181888, cap1=3184000000)
SMALL, LARGE = dict(g=(5, 20), lo=1341888974713, hi=10705314658420), dict(g=(6, 24), lo=1608560234020, hi=10207528307714)
BASE = dict(
    sets={
        "0 small": dict(STD, **SMALL, d=[(20, 715 * 2**44), (19, 925 * 2**41)]),
        "0 large": dict(STD, **LARGE, d=[(20, 658 * 2**44), (19, 754 * 2**41)]),
        "3 small": dict(STD, **SMALL, d=[(20, 661 * 2**43), (19, 651 * 2**41)]),
        "3 large": dict(STD, **LARGE, d=[(20, 527 * 2**44), (19, 509 * 2**41)]),
        "1": dict(g=(4, 20), cap0=205062, cap1=2441406250, lo=1101273326709, hi=11154463868027, d=[(20, 715 * 2**44), (19, 925 * 2**41)]),
        "2": dict(g=(5, 30), cap0=250040, cap1=3600000000, lo=1516013002906, hi=10380283139127, d=[(20, 508 * 2**44), (19, 830 * 2**41)]),
    },
    # range of s1 and s2, bound on |s1|^2 for a key that passes, rate of a conversion, deviation, p_max, vectors s1
    family={
        "standard": dict(sets=["0 small", "0 large", "3 small", "3 large"], top=(4, 4), norm=16 * 1280, rate=-43.5, dev=100, pmax=0.607, pre=-26000),
        "lopsided": dict(sets=["1", "2"], top=(15, 3), norm=250040, rate=-39.9, dev=90, pmax=0.666, pre=-24000),
    },
    capc=1250, s=13.2, wide=13, queries=300, offsets=13, rows=21)


def lopsided_openings():
    """Values that key generation opens on the lopsided key, by Table 6 of the engine's specification."""
    squares = 30984 + 12544
    return squares + 6 + 22497 + 8960 + 4096 + 2816 + 132 + 2946 + 127 + 234 + 6 + 2 + 156 + 5895 + 2


def batch_openings(na):
    return 62716 * na + 8835 + 3315 * na + 3 * 2946 + 2816 * min(na, 12) + na * (5632 + 128 + 426 + 320 + 2816 + 2816 + 256 + 611 + 234 + 2 + 121)


def run(c, out=print):
    ok = True

    def chk(name, cond, val):
        nonlocal ok
        ok &= bool(cond)
        out(("pass " if cond else "FAIL ") + name + ": " + val)

    th, tab = 1 - D(1) / P, table_excess(c["s"])
    cE = noise(TH)[2]
    geo, f = 1 / (1 - (-1 / D(U)).exp()), lambda j: (-D(j) / U).exp()
    bad, top_p = {}, {}
    for name, r in c["sets"].items():
        g1, g2 = r["g"]
        tmax, tcap = D(r["lo"] - 4 * J) / U, D(OMEGA - r["hi"]) / U
        B = min(tmax / 9, tcap / D("16.8"))
        shift = 4 * g1 * g1 * (49 * r["cap0"] + 2 * (D(c["capc"]) * r["cap1"]).sqrt())
        pinf, pmax = float(cE * f(r["lo"]) * geo), float(cE * (f(r["lo"]) - f(r["hi"])) * geo)
        top_p[name] = pmax
        chk(f"set {name}, lifts and shift", (P - 1) % (2 * g1 * q) == 0 and (P - 1) % (2 * g2 * q) == 0 and g2 % g1 == 0 and shift <= th * th * B * B * VAR and B <= D("0.06273"), f"B = {B:.7f}")
        chk(f"set {name}, test", tcap + B * B < D("1.07") and B * B < tmax and pmax * exp(9 * float(B)) <= 0.989 and pinf + 2**-41 <= 0.738
            and r["lo"] - tcap * U + P > OMEGA + 4 * J and r["hi"] - r["lo"] >= 60 * CELL,
            f"p0 <= {pmax:.4f}, p0 e^9B <= {pmax * exp(9 * float(B)):.4f}, p_inf = {pinf:.4f}, {(r['hi'] - r['lo']) / CELL:.1f} cells")
        se, sr, ln_top, tau_min, size = [], [], 0, 99, 0
        for (m, last), g in zip(r["d"], r["g"]):
            ws = weights(m) + [last]
            w, ln, tau = chain(ws, c["s"])
            se.append(w / P)
            sr.append(sqrt(max(1e-9, (w / P) ** 2 - float(th * th) * VAR / (640 * g * g))))
            ln_top, tau_min, size = max(ln_top, ln + len(ws) * tab), min(tau_min, tau), max(size, 155 * sum(ws))
        chk(f"set {name}, dithers", ln_top < 2**-98.9 and tau_min > 1.9258 and size < 2**18 * P and min(sr) >= 100 and max(m for m, _ in r["d"]) <= 20,
            f"excess 2^{log2(ln_top):.2f}, inner width {tau_min:.5f}, sigma_e = {se[0]:.0f}, {se[1]:.0f}, sigma_r = {sr[0]:.0f}, {sr[1]:.0f}")
        bad[name] = min(dual_mean(*se), dual_mean(*sr)) + 240
    two = 25 + 1536 * log2((2 * 1025 * q / 2**14 + 1) / q)
    sW, lnW, _ = chain(weights(c["wide"]), c["s"])
    vg, figures = (256**2 - 1) / 12, {}
    for fam, k in c["family"].items():
        miss = lse([bad[x] for x in k["sets"]] + [two])
        chk(f"{fam}, matrices that are not good at sigma_e", miss < -200, f"2^{miss:.1f}; by set " + ", ".join(f"2^{bad[x]:.0f}" for x in k["sets"]))
        chk(f"{fam}, p_max", max(top_p[x] for x in k["sets"]) < k["pmax"], f"below {k['pmax']}, {ceil(-100 * log2(1 - k['pmax'])) / 100:.2f} bits")
        t1, t2 = k["top"]
        gam = max(t1 * t1 * 1280 + (c["sets"][x]["g"][1] // c["sets"][x]["g"][0]) ** 2 * t2 * t2 * 1536 for x in k["sets"])
        cap0 = max(c["sets"][x]["cap0"] for x in k["sets"])
        m = 1280 * t1 // 2 + 1
        chk(f"{fam}, no wrap in key generation", 36 * gam < P and 63.5 * cap0**2 < P and 1280 * t1 * (q - 1) // 2 + t2 < m * q and (2**20 + m) * q < P and min(cap0, t1 * t1 * 1280) <= k["norm"],
            f"Gamma'_0 <= {gam:,}, second sum {63.5 * cap0**2 / P:.2f} P, |A s| < {m:,} q")
        worst = 0
        for a in (2, 2**8, 2**12, 2**14, 2**16):
            phi = a * (a - 1) / (2 * sW * sW)
            b = phi * k["norm"] * (vg + 320) / (1 - 2 * phi * vg * k["norm"])
            worst = max(worst, (phi * k["norm"] + c["rows"] * b + 2.0 ** -k["dev"]) / (a * (a - 1)))
        reach = 128 * min(t1 * 1280, sqrt(1280 * k["norm"]))
        top = (2**16) ** 2 / (2 * sW * sW) * c["rows"] * reach**2
        lh = 1 + 12 * log2(P) - 2 * k["dev"] - 2 * top * log2(exp(1))
        chk(f"{fam}, conversion", worst < 2 ** k["rate"] and lh > 301 and 512 + 1280 * log2(2 * t1 + 1) < 2**13, f"rate 2^{log2(worst):.2f}, range e^{top:.2f}, exponent 2^{lh:.1f}")
        pre = 1280 * log2(2 * t1 + 1) + 1536 * log2((2 * t2 + 1) / q)
        chk(f"{fam}, no preimage of a uniform t", pre < k["pre"], f"2^{pre:.0f}")
        reach = 128 * t1 * 1280
        near = log2((2 * reach + 1) / (sqrt(2 * pi) * sW)) + lnW
        c11 = c["rows"] * (log2(1 + 2**near) - 8)
        chk(f"{fam}, C11", c11 < -167.9 and 2 * 155 * sum(weights(c["wide"])) + 2 * reach < P, f"sums within {reach:,}, chance 2^{near:.2f}, 21 rows 2^{c11:.4f}")
        figures[fam] = k
    point = c["offsets"] + 768 * (1 + 20 + 2 * log2(512 / q))
    sw = c["queries"] + 60 + point
    chk("a write of 16 streams", point + 2**-238 < -5360 and lse([sw / 2, sw - 1]) < -2400, f"mass 2^{point:.1f}; Reprogram lists 2^{sw / 2:.0f} at s = 2^{c['queries']}")
    chk("small terms of Col", lse([-512, 4 + 120 + point, sw / 2 + 1]) < -511, f"2^{lse([-512, 4 + 120 + point, sw / 2 + 1]):.2f}")
    chk("small terms of Pi_3", lse([-325, 60 - 384, -2400, -24000]) < -254, f"2^{lse([-325, 60 - 384, -2400]):.2f}")
    chk("ratios", 60 - 239 + 1e-9 < -178 and lse([-178, -238]) < -177, "Q_s 2^-239 under 2^-178; with 2^-238 under 2^-177")
    ct, pairs, row = EXPECTED["lopsided key"][:3]
    chk("lopsided layout", ct <= 176 and pairs <= 192 and row <= 24 and lopsided_openings() < batch_openings(4),
        f"{ct} ciphertexts, {pairs} pairs, row sum {row}; {lopsided_openings():,} opened values, {batch_openings(4):,} in a batch of 4")
    chk("lopsided layout on modules", 64 * ct <= 11264 and 64 * pairs <= 12288, f"{64 * ct} samples, {64 * pairs} pairs")
    draws = 191935688 + 32 * (1280 * 21 + 1536 * 20)
    chk("table draws of a run", log2(draws) < 27.6, f"2^{log2(draws):.2f}")
    Qs, Qrun, Qc, a = 2.0**60, 2.0**64, 2.0**22 + 1, 2**14
    power = (511 / 512) * (1 - 1 / a)
    out(f"      power {power:.5f} at alpha = 2^14")
    for fam, k in figures.items():
        F = exp(Qc * (a - 1) * 2 ** k["rate"] + Qc * 2**-88.5)
        E = exp(Qs * 2**-87.4)
        for form, fac, more in (("signed", 1.0, 0.0), ("late", 1 / (1 - k["pmax"]), 0.0), ("strong", 1 / (1 - k["pmax"]), 2.0 ** (120 - 377))):
            lead = F * (E * 1.0022 * fac ** (511 / 512)) ** (1 - 1 / a)
            floor = lambda col: F * (2.0**-200 + E * (col + more + 1.0022 * (fac * 2.0**-254) ** (511 / 512) + 2.0**-139)) ** (1 - 1 / a)
            low = floor(2.0 ** (360 - 513))
            static = Qrun * 2**-130.7 + exp(Qrun * 2**-75.78) * ((Qs + 2 * Qrun + 3 * Qc) / P**3 + low)
            adaptive = exp(Qrun * 2**-75.3) * (Qrun * 2**-130.6 + (Qs + 3 * Qrun) / P**3 + low)
            chk(f"{fam}, {form}, at the caps", low < 2**-138.8 and static < 2**-65.6 and adaptive < 2**-65.3,
                f"factor {lead:.3f}, 2^-128 becomes 2^{log2(lead) - 128 * power:.2f}, added term 2^{log2(low):.2f}; one key 2^{log2(static):.2f} static, 2^{log2(adaptive):.2f} adaptive")
    for d in (30, 54, 64):
        col = 2 + 2 * log2(2 * sqrt(2.0 ** (1 + d + 128)) + 2.0**45) + log2(2.0**128 + 2.0**90) - 512
        out(f"      quantum Col at Q = 2^128, n = 2^90, D = 2^{d}: 2^{col:.1f}")
    return ok


def plants():
    edits = [("narrow dither too narrow", lambda c: c["sets"]["3 small"]["d"].__setitem__(1, (19, 560 * 2**41))),
             ("last weight too large", lambda c: c["sets"]["3 large"]["d"].__setitem__(0, (19, 527 * 2**44))),
             ("cap of set 1", lambda c: c["sets"]["1"].update(cap0=206000)),
             ("window of set 2", lambda c: c["sets"]["2"].update(hi=c["sets"]["2"]["hi"] + 10**10)),
             ("window of set 1 moved down", lambda c: c["sets"]["1"].update(lo=c["sets"]["1"]["lo"] - 10**11)),
             ("rate of the standard key for the lopsided one", lambda c: c["family"]["lopsided"].update(rate=-43.5)),
             ("deviation 2^-100 for the lopsided key", lambda c: c["family"]["lopsided"].update(dev=100)),
             ("p_max of the standard key", lambda c: c["family"]["lopsided"].update(pmax=0.607)),
             ("wide masks", lambda c: c.update(wide=11)),
             ("20 rows in C11", lambda c: c.update(rows=20)),
             ("queries", lambda c: c.update(queries=600)),
             ("range of s1", lambda c: c["family"]["lopsided"].update(top=(31, 3), norm=961 * 1280))]
    seen = 0
    for name, edit in edits:
        c, lines = copy.deepcopy(BASE), []
        edit(c)
        ok = run(c, lines.append)
        seen += not ok
        print(("seen   " if not ok else "MISSED ") + name + ": " + "; ".join(x[5:].split(":")[0] for x in lines if x.startswith("FAIL")))
    return seen == len(edits)


if __name__ == "__main__":
    good = run(BASE)
    sys.exit(0 if plants() and good else 1)
