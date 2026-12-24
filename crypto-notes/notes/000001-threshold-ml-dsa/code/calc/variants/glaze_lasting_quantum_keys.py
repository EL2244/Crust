#!/usr/bin/env python3
"""Terms, bytes and margins of proofs/glaze-lasting-quantum-keys.md: Glaze on a lasting engine key, with generated keys, against quantum queries.
Run: python3 glaze_lasting_quantum_keys.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)
     python3 glaze_lasting_quantum_keys.py entry   prints the bound as an entry for ../margins/_data

1. Errors of the blocks and counts of marks.   2. The terms in queries of Lemma 1, Theorem 2 and the corollaries, nested as in the text, with all
advantages and all terms that read no query at zero.   3. The terms that read no query.   4. Bytes.   5. Margins, by the programs of ../margins
on the stored prices. No lattice instance is priced here. Logarithms are base 2.
Controls: the terms of key generation return those of glaze_menu_quantum_keys.py, the terms of transfers those of Table 1 on transfers, a dealt key
returns the margins that the note on margins prints for the wide level on rows, and each narrow constant alone takes the wide sum over the search among challenges.
"""
import importlib
import json
import os
import sys
from math import ceil, comb, floor

import mpmath as mp

mp.mp.prec = 220
two, rt = (lambda e: mp.mpf(2) ** e), mp.sqrt
lg = lambda x: float(mp.log(x, 2))
up, down = (lambda x: ceil(10 * x - 1e-6) / 10), (lambda x: floor(10 * x + 1e-6) / 10)
P, Q0, D0 = mp.mpf(240 * 8380417 * 8192 + 1), mp.mpf(2**132 - 10239), two(-512)
failed = []
need = lambda ok, what: failed.extend([] if ok else [what])

# row: T, N, signers, h (0: replicated pieces, version 2), K_b, Q_a(Z - 1), Q_a(Z' - Z), Lambda'_s, format, instance
ROWS = {142: (17, 25, 17, 4, 10, 0.259, 0.0028, 0.021, 87, "mlwe-glaze87-late"), 141: (17, 25, 17, 3, 12, 0.257, 0.0028, 0.021, 87, "mlwe-glaze87-late"),
        147: (13, 19, 13, 3, 6, 0.252, 0.0028, 0.017, 87, "mlwe-glaze87-late"), 211: (7, 10, 7, 0, 10, 0.273, 0.0016, 0.010, 65, "mlwe-glaze")}
binom = lambda a, b: mp.binomial(a, b)
points = lambda degree, k: two(-8) * binom(degree, k) / binom(P - 2**20, k)
SHORT = {False: two(-196.4), True: two(-230.1)}
TOSSED_WIDE = dict(degree=93, size=24531)


def errors(wide, toss):
    """Degree test, shortness, combinations, points, positions (with work), and the entries of a witness of the degree test."""
    k = 6 if wide else 5
    if toss:
        return 0, SHORT[wide], P**-k, points(TOSSED_WIDE["degree"] if wide else 85, k), 0, 0
    d0, q, tests, degree = (62, 26, 19, 84) if wide else (55, 21, 17, 82)
    return binom(2**14, d0 + 2) * P**-tests, SHORT[wide], P**-k, points(degree, k), two(-14) * binom(d0, q) / binom(2**14, q), 1 + 15 * (d0 + 2)


def marks(row):
    t, n, s, _, kb, *_ = ROWS[row]
    h = min(s, n - t + 1)
    return (t - 1) * (two(72) / kb * (2**15 + 4 * kb + 2) + two(79)) + h * two(72) / kb * (4 * kb + 2)


def rules(q, d, n):
    s, dq = q + n, d * q
    sr = lambda e: (rt(n * e) + 2 * rt(dq * e)) ** 2
    col = lambda e: 4 * (2 * rt(2 * dq) + rt(n)) ** 2 * s * e
    bind = lambda ell, e: (mp.pi * rt(2 * dq) + 2 * rt(2) * n) ** 2 * (s + ell) * e
    small = lambda k: 2 * mp.pi * rt(6 * k * s * D0) * (2 * k * rt(dq) + k * n)

    def ch(e):
        a = 2 * (rt(e) + rt(4 * s * D0)) * rt(dq) + n * rt(2 * s * D0)
        return (a + rt(n * e + 2 * a * rt(n * e))) ** 2

    def beside(e, w, delta):
        a = mp.pi * (rt(e) + rt((2 * w + 2) * s * delta)) * rt(dq) + 2 * rt(2) * n * rt(3 * s * delta)
        return (a + rt(3 * n * e + 2 * a * rt(2 * n * e))) ** 2
    return s, dq, sr, col, bind, small, ch, beside


def key(q, d, n, t, parties, h, r0, pad):
    """epsilon_0, e_K, x_K and the terms under R of Lemma 1."""
    s, dq, sr, col, bind, small, _, _ = rules(q, d, n)
    m, k = parties - t + 1, t - 1
    seed = 2 * (2 * rt(dq * m * r0 * D0) + rt((n + m * r0) * m * r0 * D0)) ** 2
    if h:
        op = m * r0 * D0 if pad else two(-256)
        hidden = m + comb(m - 2, h - 2)
        e0 = seed + col(D0) + (1 + hidden * r0) * sr(two(-256)) + sr(m * r0 * D0) + r0**2 * two(-245)
        ek, xk = n * op + sr(r0 * D0) + r0**2 * two(-255), 2 * rt(dq * op) + small(k)
    else:
        e0 = seed + 3 * m * r0 * D0 + (r0 * m * (m - 1)) ** 2 * two(-256) + col(D0)
        ek = (n + 2 * m * parties + r0) * r0 * two(-256) + r0 * (rt(n) + 2 * rt(dq)) ** 2 * D0 + n * n * two(-510)
        xk = 2 * rt(r0 * dq * two(-256)) + 2 * rt(dq * m * r0 * D0) + small(k)
    under = dict(c1=parties**3 * two(-256) + parties**2 * D0, rho=rt(s * two(-256)), g=rt(s * two(-567 if h else -511)), com=0 if pad else 8 * s * rt(k * D0), bind=0 if pad else bind(k, D0))
    return e0, ek, xk, under


def transfers(q, d, n, t, parties, starts, base, omega, rows=True):
    s, dq, _, col, _, _, _, _ = rules(q, d, n)
    m = parties - t + 1
    nr, nc = 2 * starts * m, starts * m * parties
    lam, lam2 = (23 + rt(starts), 23 + starts) if rows else (22, 22)
    x = rt(s * nr * two(-256)) + rt(s * nr / omega) + 2 * rt(2 * dq / omega) + rt(s * nr * two(-base)) + 2 * rt(dq * nr * two(-base)) + 2 * lam * rt(dq * two(-256))
    return x, col(D0) + n * (2 / omega + nr * two(-base) + lam2 * two(-256)) + nc * (64 / omega + two(-248) + starts * two(-241))


families = lambda t, parties, starts: (parties - t + 1) * (1 + starts * ((1 + two(-11)) ** (31 * (t - 1)) - 1))


def terms(q, d, row=142, wide=True, toss=False, pad=False, r0=1, starts=two(10), n=two(104), runs=two(64), guess=1, change=None):
    t, parties, _, h, *_ = ROWS[row]
    c = dict(delta=D0 if wide else two(-384), lanes=6 if wide else 5, base=256 if wide else 216, omega=P ** (6 if wide else 5), long=wide, errors=errors(wide, toss))
    c.update(change or {})
    s, dq, sr, col, bind, small, ch, beside = rules(q, d, n)
    m, u, ell, o = parties - t + 1, dq * two(-256), two(90), {}
    b2, delta, e = comb(m, 2), c["delta"], c["errors"]
    short_ones = 0 if c["long"] else 3
    o["x32"] = 2 * rt(u) * (4 + short_ones + rt(b2) + (rt(32 * m) if toss else 0))
    leaf = P ** (-15 if toss else -17)
    o["x64"] = 12 * rt(dq * n * D0) + rt(s * n * D0) + rt(s * n * leaf) + 2 * rt(dq * leaf) + 3 * rt(d * s * n * two(-1000))
    o["sr"] = small(31)
    o["new"] = rt(40 * s * runs * D0) + (0 if c["long"] else rt((2 if toss else 1) * s * runs * two(-256)))
    o["col"] = col(delta)
    e1 = (11 + b2 + toss * 33 * m) * n * two(-256) + n * n * (two(-505) + delta) + sr(n * D0) + sr(delta) + o["new"] ** 2 + 2 * s * n * D0 + parties**4 * two(-256)
    o["tr"], etr = transfers(q, d, n, t, parties, starts, c["base"], c["omega"])
    phi = families(t, parties, starts)
    if toss:
        o["wt"] = phi * sr(Q0**-2)
        dig = (rt(bind(ell, delta) + o["wt"] + 2 * s * n * D0 + n * n * two(-511)) + 8 * s * rt(ell * delta) + 2 * rt(s * n * D0)) ** 2
    else:
        o["wt"] = phi * (sr(P ** -c["lanes"]) + sr(Q0**-2))
        dig = (rt(bind(2**13 * runs, D0) + o["wt"]) + 8 * s * rt(2**13 * runs * D0)) ** 2
    o["ext"], o["bind"] = 8 * s * rt(ell * delta), bind(ell, delta)
    o["deg"] = beside(e[0], e[5], delta) if e[0] else mp.mpf(0)
    o["luck"] = sr(e[1]) + sr(e[2]) + ch(e[3]) + (ch(e[4]) if e[4] else 0)
    o["coin"] = sr((2 / (P - 1)) ** c["lanes"])
    o["pf"] = o["bind"] + o["deg"] + o["luck"] + o["coin"]
    y3 = o["pf"] + two(0.54) * o["ext"] ** ((2 - 2 / mp.mpf(5975)) * (1 - two(-14)))
    y1 = mp.mpf("1.001") * (rt(etr + dig + two(0.25) * (rt(y3) + o["ext"]) ** 2) + o["tr"]) ** 2
    star = o["col"] + (rt(e1 + y1) + o["x32"] + o["x64"] + o["sr"] + o["new"]) ** 2
    e0, ek, xk, z = key(q, d, n, t, parties, h, r0, pad)
    o["key"] = e0 + (rt(ek) + xk) ** 2
    y = (rt(star + z["c1"] + z["rho"] ** 2 + z["bind"]) + z["rho"] + z["g"] + z["com"]) ** 2
    o["all"] = guess * (sr(two(-255)) + n * two(-256) + e0 + (rt(ek + r0 * y) + xk) ** 2)
    return o


def void(d, **k):
    lo, hi = d, 256.0 - d
    if terms(two(lo), two(d), **k)["all"] >= 1:
        return None
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if terms(two(mid), two(d), **k)["all"] < 1 else (lo, mid)
    return lo


def entry():
    """The bound as data, in the form of ../margins/README.md. All roots stand outside one square, which is at least the nested bound."""
    all_, keyed = {"guess": "gs"}, {"keygen": "R", "guess": "gs"}
    eng, ses = dict(keyed, constant="FE"), dict(keyed, constant="Fe")
    core = dict(ses, renyi="ren", end="end")
    src = "proofs/glaze-lasting-quantum-keys.md, "
    term = lambda i, role, loss, why, **k: dict(instance=i, role=role, loss=loss, why=why, src=src + "Theorem 2", **k)
    item = lambda x, short, under, root=False: dict(log2=x, short=short, under=under, src=src + "Lemma 1 and Theorem 2", **({"root": True} if root else {}))
    stat = lambda x, why, under, root=False: dict(log2=x, why=why, under=under, src=src + "Theorem 2", **({"root": True} if root else {}))
    col, bind = "2 + 2*log2(2*sqrt(2)*dq + rn) + s - %s", "2*log2(3.1416*sqrt(2)*dq + 2*sqrt(2)*2**Hn) + log2(2**s + 2**(%s)) - %s"
    cells = [dict(T=t, N=n, f=t - 1, Ta=s, h=h, Kb=kb, z=z, zt=zt, ls=ls, set=f, inst=i, row=r, a=5975, tau=3, Le={141: -89.2, 142: -89.5, 147: -91.6}.get(r, -999), Lg=1.94e-7 if r == 211 else 0)
             for r, (t, n, s, h, kb, z, zt, ls, f, i) in ROWS.items()]
    err = {(w, x): [lg(v) if v and j < 5 else (v or -999) for j, v in enumerate(errors(w, x))] for w in (0, 1) for x in (0, 1)}
    pick = lambda j: "(%.2f if toss else %.2f) if wd else (%.2f if toss else %.2f)" % tuple(ceil(100 * err[w, x][j]) / 100 for w, x in ((1, 1), (1, 0), (0, 1), (0, 0)))
    let = {"m": "N - T + 1", "k": "T - 1", "hm": "min(Ta, m)", "R": "0.03 if dealt else G", "gs": "log2(binom(N, T - 1 - gf)/binom(T - 1, T - 1 - gf)) if fall else 0", "lp": "log2(16476570255361)", "lq": "132",
           "dl": "512 if wd else 384", "la": "6 if wd else 5", "kb": "256 if wd else 216", "FE": "log2(1.001)", "Fe": "log2(1.001) + (2**(Qe - 77.9) + 2**(ns - 13.0) + 2**(Rs - 82))/ln(2)",
           "th": "(1 + 2**-11)**31", "phi": "min(1 + m*2**Rs*(th**(T - 1) - 1), (m*2**Rs)**(1/11)*(1 + th**11)**((T - 1)/11))", "fq": "m*(1 + 2**Rs*(th**(T - 1) - 1))",
           "tie": "4*th**(T - 1)*2**-lq + 2*2**(-3*lp) + 2**-132.2 + 24*exp(-98)", "ps": "1 - 2**-14", "Lz": "(z + toss*zt)*2**(Qa - 72) + (2*Ta + 2)*2**(Qa - 109)",
           "Lr": "2**Qs*(0.51*a*2**-81 + tau*hm*2**-77)", "Ls": "ls*2**(Qa - 72) + hm*2**(Qa - 98)", "pw": "(1 - 1/a)*ps", "ren": "((Lz + Lr)*ps + Ls)/ln(2)", "end": "ps*(log2(1 + 2**-14) + 2**Le/ln(2)) if h else Lg*ps/ln(2)",
           "b2": "binom(m, 2)", "op": "hm*2**Qa/Kb", "ell": "log2(k*(2**Qa/Kb*(2**15 + 4*Kb + 2)) + op*(4*Kb + 2))", "el2": "ell if toss else Qe + 13", "d2": "dl if toss else 512",
           "own": "1 + log2(2**Qe*(2**28*(1 + 1/Kb) + 2**21 + 2**30 + 2**30.7) + 2**(Rs + 41) + (1 - dealt)*2**(G + log2(N) + 35))", "Hn": "log2(2**own + 2**ell + 2**(Qe + 13))", "s": "log2(2**Qh + 2**Hn)",
           "u": "D + Qh - 256", "dq": "2**((D + Qh)/2)", "rn": "2**(Hn/2)", "sr": "log2(4*dq*(dq + rn))", "nr": "2*2**Rs*m", "nc": "2**Rs*m*N", "om": "la*lp",
           "lv": "(124 if dealt else 4) + (0 if wd else 3) + sqrt(b2) + toss*sqrt(32*m)", "nw": "dealt*2**-128 + sqrt(40)*2**((Qe - 512)/2) + (1 - wd)*sqrt(1 + toss)*2**((Qe - 256)/2)",
           "tw": "sqrt(nr)*(2**-128 + 2**(-om/2) + 2**(-kb/2))", "hid": "1 + (m + binom(m - 2, max(h - 2, 0)))*2**G",
           "eL": "fq*((1 - toss)*2**(-la*lp) + 2**(-2*lq))", "eC": "2**(la*(1 - lp))", "e0": "0 if toss else 2**(%s)" % pick(0), "e1": "2**(%s)" % pick(1), "e2": "2**(%s)" % pick(2), "e3": "2**(%s)" % pick(3),
           "e4": "0 if toss else 2**(%s)" % pick(4), "wit": "961 if wd else 856", "c4": "2**((2 + s - 512)/2)*2*dq + 2**(Hn + (1 + s - 512)/2)", "A3": "2*sqrt(e3)*dq + c4", "A4": "0 if toss else 2*sqrt(e4)*dq + c4",
           "b3": "sqrt(e3)*rn", "b4": "sqrt(e4)*rn", "A0": "3.1416*(sqrt(e0) + sqrt(2*wit + 2)*2**((s - dl)/2))*dq + 2*sqrt(6)*2**(Hn + (s - dl)/2)", "b0": "sqrt(e0)*rn",
           "walks": "64*18 + op*(2 + ceil(log2(Kb)))", "dbr": "max(0, ((27.6 if wd else 27.37) if toss else 27.51) + log2(2**D + (walks if db == 2 else 0)) - 22.7) if db else 0", "dbk": "max(0, 26.9 + D - 22.7) if db and not pad and not dealt else 0"}
    return {"id": "glaze-lasting-quantum", "name": "Glaze on a lasting engine key, quantum queries", "strong": False, "model": "QROM",
            "notion": "a stock signature under the public key of a certified or dealt record, on a message that no honest party approved, under static corruption of up to T - 1 parties; at fall = 1 on a message whose approvers number at most T - 1 - gf together with the corrupt parties, who are corrupted at any time; all hash functions are independent random oracles that are called in superposition",
            "cells": cells, "counts": dict(Qs=64, Qa=72, Qe=64, G=0, Rs=0, ns=0, wd=1, toss=0, pad=0, dealt=0, fall=0, gf=0, rk=0, db=0, ng=1), "online": ["Qs", "Qa", "Qe"], "let": let,
            "count_text": "wd = 1 the wide form, 0 the named form; toss the tossed proof, with 2^ng groups in a run; pad rule K1; G log2 of the runs of key generation of a party; Rs, ns log2 of set-ups and stores; rk = 1 the engine key at rank 35; db = 1 charges each database as a circuit, db = 2 also the walks",
            "terms": [term("{inst}", "core", core, "The image of the hidden part of the key is made uniform.", power="pw", runs="dbr"),
                      term("stmsis-{set}", "core", core, "A forgery at a point that was not written.", power="pw", runs="dbr"),
                      term("mlwe-glaze-lasting-late", "machinery", dict(ses, stores="-999 if rk else ns"), "One hop for each store.", runs="dbk"),
                      term("mlwe-glaze-lasting-late-35", "machinery", dict(ses, stores="ns if rk else -999"), "The same at rank 35.", runs="dbk"),
                      term("moulin-engine-rlwe", "machinery", dict(eng, hybrid="log2(5)", sessions="Rs + log2(m)"), "Five hops for each run of a set-up.", runs="dbk"),
                      term("moulin-escrow-mlwe-38", "machinery", dict(eng, hybrid="log2(2*m)", sessions="Rs + log2(m)"), "Two hops for each run, each with a guess.", runs="dbk"),
                      term("moulin-escrow-mlwe-6", "machinery", dict(keyed, hybrid="log2(32*k)"), "The write of trapdoors.", runs="dbk"),
                      term("mldsa-87", "machinery", dict(all_, keys="-999 if dealt else log2(m)"), "A certificate is forged."),
                      term("mlkem-1024", "machinery", dict(all_, hybrid="-999 if dealt else G + log2(m*(m - 1))"), "The keys of boxes are made uniform.")],
            "hash": [item("sr - 255", "short streams", all_),
                     item("-999 if dealt else " + col % 512, "collisions on digests", all_),
                     item("-999 if dealt or not h else sr - 256 + log2(hid)", "search on seeds of groups", all_),
                     item("-999 if dealt else 2 + u + (G if not h else -256 + log2(m) + G if pad else 0)", "search on seeds or openings", all_, True),
                     item("-999 if dealt else log2(24*9.8697*k) + s - 512 + 2*log2(2*k*dq + k*2**Hn)", "pads from a table", all_, True),
                     item("-999 if dealt else Qh - 256", "points set afresh", keyed, True), item("-999 if dealt else Qh - 256", "points set afresh", keyed),
                     item("-999 if dealt or pad else 6 + 2*Qh + log2(k) - 512", "extraction from a database", keyed, True),
                     item("-999 if dealt or pad else " + bind % ("log2(k)", 512), "binding of extracted points", keyed),
                     item(col % "dl", "collisions on digests", {"keygen": "0 if dealt else R", "guess": "gs"}),
                     item("2 + u + 2*log2(lv)", "search on 32-byte strings", {"keygen": "0 if dealt else R", "guess": "gs"}, True),
                     item("2*log2(12*dq*rn*2**-256 + 2**((s + Hn - 512)/2) + 2**((s + Hn - 15*lp)/2) + 2*dq*2**(-7.5*lp) + 3*2**((D + s + Hn - 1000)/2))", "search on 64-byte strings", keyed, True),
                     item("log2(24*9.8697*31) + s - 512 + 2*log2(62*dq + 31*2**Hn)", "pads from a table", keyed, True),
                     item("Qh + 2*log2(nw)", "points set afresh", keyed, True), item("Qh + 2*log2(nw)", "points set afresh", keyed),
                     item("2*log2(rn + 2*dq) + log2(2**(Hn - 512) + 2**-dl)", "second preimages", keyed), item("1 + s + Hn - 512", "points set afresh", keyed),
                     item("3 + D + Qh - om", "search on base transfers", eng, True), item("2 + D + Qh + log2(nr) - kb", "search on keys of runs", eng, True),
                     item("2 + u + 2*log2(23 + sqrt(2**Rs))", "search on hidden leaves", eng, True), item("Qh + 2*log2(tw)", "points set afresh", eng, True), item(col % 512, "collisions on digests", eng),
                     item(bind % ("el2", "d2"), "binding of extracted points", eng), item("6 + 2*Qh + el2 - d2", "extraction from a database", eng, True),
                     item("2 + s + Hn - 512 if toss else -999", "points set afresh", eng, True), item("sr + log2(eL)", "search on lanes of Check", eng),
                     item(bind % ("ell", "dl"), "binding of extracted points", ses), item("6 + 2*Qh + ell - dl", "extraction from a database", ses, True),
                     item("pw*(6 + 2*Qh + ell - dl)", "extraction from a database", core, True), item("sr + log2(eC)", "search for a false coin", ses),
                     item("-999 if toss else log2(A0) + log2(A0 + 2*sqrt(2)*b0 + 2*sqrt(3*b0*b0 + 2*sqrt(2)*A0*b0))", "search on the degree test", ses),
                     item("log2(4*(e1 + e2)*dq*(dq + rn) + A3*(A3 + 2*b3 + 2*sqrt(b3*b3 + 2*A3*b3)) + A4*(A4 + 2*b4 + 2*sqrt(b4*b4 + 2*A4*b4)))", "search for a false proof", ses)],
            "stat": [stat("Qe + log2(phi) - 131.2", "The early test passes in a run that is not good.", ses), stat("Qe + ng + log2(phi*2**(-3*lp) + m*2**(-3*lq)) if toss else -999", "A false claim meets tossed lanes.", ses),
                     stat("Rs + log2(m*k) - 99", "A corrupt prover guesses nine digits.", eng), stat("Rs + log2(m) - 130.7", "The check of the engine passes on a false value.", keyed),
                     stat("Rs + log2(m*tie + 3*exp(-98) + m*N*(2**-160 + 2**(1 - kb)))", "A false tie, a long tail, or an error of a run of transfers.", eng),
                     stat("-999 if dealt else G + log2(m*(m - 1)) - 174", "A ciphertext fails to open.", all_),
                     stat("Hn + log2((14 + b2 + toss*33*m + dealt*2**13)*2**-256 + 2**(Hn - dl + 1))", "An honest call meets a hidden string or a placed digest.", keyed),
                     stat("Hn + 2*log2(nw + tw + 2**-128)", "The part of honest calls in the points that are set afresh.", eng, True),
                     stat("Hn + log2(2**(1 - om) + nr*2**-kb + (23 + 2**Rs)*2**-256 + nw*nw + (hid if h else 2**G)*2**-256)", "The same, under the root.", eng),
                     stat("8 + 2*Hn + ell - dl", "The part of honest calls in the extractions.", ses, True), stat("pw*(6 + 2*Hn + ell - dl)", "The same in the last step.", core, True),
                     stat("log2(2**Hn*(eL + eC + 3*e0 + e1 + e2 + e3 + e4) + 80*2**(3*Hn - dl))", "The part of honest calls in weights, proofs and binding.", ses),
                     stat("Qa + log2(2**(-4*lp) + Ta*2**-169.9)", "A false total fits the link, or a rotation lies far from uniform.", ses),
                     stat("ps*(Qa + log2(hm*2**-165 + 2**-190 + toss*(k*2**-112.9 + 2**-84.5)*2**-90))", "An honest witness misses a range, or a total leaves its range.", dict(ses, samplers="Ls/ln(2)")),
                     stat("Qa + log2(hm) - 209", "A draw of an honest signer is not regular.", ses), stat("-165*pw", "The loops pass their budget.", core)],
            "fixed_work": [dict(instance="{inst}", loss=core, work="log2(2**(Qa + 21.4) + 2**58) - 3", why="The pick loops make 2^21.4 classical calls for each attempt, at 2^18 gates a call.", src=src + "Theorem 2")]}


if __name__ == "__main__" and sys.argv[1:] == ["entry"]:
    print(json.dumps(entry(), indent=1))
elif __name__ == "__main__":
    show = lambda x: "none" if not x else "%.1f" % lg(x)
    print("1. Errors: degree test, shortness, combinations, points, positions; entries of a witness")
    for wide in (False, True):
        for toss in (False, True):
            e = errors(wide, toss)
            print("   %s, %s: %s; %d" % ("wide" if wide else "named", "tossed" if toss else "plain", " ".join(show(x) for x in e[:5]), e[5]))
    need([round(lg(x), 1) for x in errors(True, False)[:5]] == [-234.4, -230.1, -263.4, -233.3, -232.0], "wide errors")
    need(lg(sum(errors(False, False)[:5]) + two(-255)) < -192.6 and lg(sum(errors(False, True)[:5]) + two(-255)) < -194.9, "errors of the narrow block")
    most = max(lg((t - 1) * (two(72) / kb * (2**15 + 4 * kb + 2) + two(79)) + 9 * two(72) / kb * (4 * kb + 2)) for t, kb in ((17, 3), (13, 5), (7, 2), (5, 1)))
    need(most <= 90, "marks")
    print("   marks at the caps: %s; at the least blocks of all rows (17: 3, 13: 5, 7: 2, 5: 1) 2^%.1f; masses of the three uses: %.1f, under 40" % (
        ", ".join("row %d 2^%.1f" % (r, lg(marks(r))) for r in ROWS), most, float((rt(10) + rt(mp.mpf("2.01")) + rt(mp.mpf("1.01"))) ** 2)))
    loops = mp.mpf("1.26") * 1024 * two(72) + two(47)
    print("   pick loops: 2^%.1f rounds, 2^%.1f calls of the solver for ST" % (up(lg(loops + two(72))), up(lg(2048 * (loops + two(72))))))
    e0, ek, xk, z = key(two(128), two(64), two(104), 17, 25, 5, 1, False)
    a = e0 + (rt(ek + (rt(z["c1"] + z["rho"] ** 2 + z["bind"]) + z["rho"] + z["g"] + z["com"]) ** 2) + xk) ** 2
    tr = [up(lg((rt(y) + x) ** 2)) for x, y in (transfers(two(128), two(64), two(104), 17, 25, r, b, P**w, False) for r, b, w in ((1, 256, 6), (1024, 256, 6), (1, 216, 5), (1024, 216, 5)))]
    need(up(lg(a)) == -56.4 and tr == [-52.5, -47.3, -17.5, -7.8], "controls on keys and transfers")
    print("   controls: key generation on groups of five %.1f (its file has -56.4); transfers on samples %s (its file has -52.5, -47.3, -17.5, -7.8)" % (up(lg(a)), tr))

    print("2. Terms in queries at n = 2^104, 2^64 runs, 2^10 set-ups (squares of the terms beside a root); sums rounded up, void points down")
    roots = ("x32", "x64", "sr", "new", "ext", "tr")
    cell = lambda q, d, **k: "%s; %s" % ((lambda v: "void" if v >= 1 else "%.1f" % up(lg(v)))(terms(two(q), two(d), **k)["all"]), (lambda v: "none" if v is None else "2^%.1f" % down(v))(void(d, **k)))
    for wide, q, depths in ((True, 128, (32, 64, 96)), (False, 96, (32, 64))):
        for toss in (False, True):
            for d in depths:
                o = terms(two(q), two(d), wide=wide, toss=toss)
                print("   %s, %s, row 142, Q = 2^%d, D = 2^%d: %s" % ("wide" if wide else "named", "tossed" if toss else "plain", q, d, ", ".join("%s %s" % (k, show(v**2 if k in roots else v)) for k, v in o.items() if k != "all")))
                print("      all; void from: one run %s | padded %s | one set-up %s | 2^10 runs %s | 2^20 runs %s | a guess %s" % (
                    cell(q, d, wide=wide, toss=toss), cell(q, d, wide=wide, toss=toss, pad=True), cell(q, d, wide=wide, toss=toss, starts=1), cell(q, d, wide=wide, toss=toss, r0=2**10),
                    cell(q, d, wide=wide, toss=toss, r0=2**20), cell(q, d, wide=wide, toss=toss, guess=comb(25, 16))))
                print("      rows 141, 147, 211: %s; row 211 with a guess %s; n = 2^112 %s" % (" | ".join(cell(q, d, row=r, wide=wide, toss=toss) for r in (141, 147, 211)),
                      cell(q, d, row=211, wide=wide, toss=toss, guess=comb(10, 6)), cell(q, d, wide=wide, toss=toss, n=two(112))))
    for toss in (False, True):
        at_n = lambda q, d, n: up(lg(terms(two(q), two(d), wide=False, toss=toss, n=two(n))["all"]))
        print("   named, %s: one query at n = 2^104 %.1f; Q = 2^96, D = 2^32 at n = 2^100, 2^104, 2^106, 2^108, 2^112: %s; D = 2^64 at n = 2^112: %.1f" % (
            "tossed" if toss else "plain", at_n(0, 0, 104), " ".join("%.1f" % at_n(96, 32, n) for n in (100, 104, 106, 108, 112)), at_n(96, 64, 112)))
    guess = lambda mass, polys, rows: lg(binom(256, 32) * mp.mpf(mass) ** (224 * polys) + (two(14) / 8380417) ** (33 * rows)) / 2
    top = lambda w: 1 / (1 + 2 * sum(mp.exp(-mp.mpf(x * x) / (2 * w * w)) for x in range(1, 40)))
    need(max(guess(mp.mpf(1) / 9, 5, 6), guess(top(mp.mpf("0.699")), 7, 8)) < -520, "the write under g")
    print("   the write under g, root of the chance of a collision: ML-DSA-65 at mass 1/9 %.1f; ML-DSA-87 at first widths 0.999 and 0.699 (masses %.3f, %.3f) %.1f, %.1f" % (
        up(guess(mp.mpf(1) / 9, 5, 6)), float(top(mp.mpf("0.999"))), float(top(mp.mpf("0.699"))), up(guess(top(mp.mpf("0.999")), 7, 8)), up(guess(top(mp.mpf("0.699")), 7, 8))))
    at = lambda toss, **k: lg(terms(two(128), two(64), toss=toss, **k)["all"])
    for toss in (False, True):
        most = max(r for r in range(1, 200) if at(toss, r0=r) < -33)
        print("   wide, %s: runs of key generation that keep the sum at D = 2^64 under 2^-33: %d; key generation alone in units of u: groups of four %.0f, of three %.0f, 13 of 19 %.0f, version 2 %.0f" % (
            "tossed" if toss else "plain", most, *[float(terms(two(128), two(64), row=r)["key"] / two(-64)) for r in ROWS]))
    narrow = errors(False, False)
    wide_ = errors(True, False)
    alone = {"five lanes": dict(lanes=5), "216 base transfers": dict(base=216), "D in five residues": dict(omega=P**5), "the narrow block on long digests": dict(errors=narrow), "digests of 48 bytes": dict(delta=two(-384)), "secrets of 32 bytes": dict(long=False)}
    got = {k: at(False, change=v) for k, v in alone.items()}
    need(all(v > -33 for k, v in got.items() if k not in ("secrets of 32 bytes", "digests of 48 bytes")) and at(False) < -33 and at(True) < -33, "controls on constants")
    print("   each narrow constant alone, wide, plain, D = 2^64: %s; digests of 48 bytes are void from 2^%.1f at D = 2^32" % ("; ".join("%s %s" % (k, "void" if v >= 0 else "%.1f" % up(v)) for k, v in got.items()), down(void(32, change=dict(delta=two(-384))))))

    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "margins"))
    margins = importlib.import_module("_margins")
    data = os.path.join(here, "..", "margins", "_data")
    instances, designs = margins.load([os.path.join(data, f) for f in ("yardstick.json", "hidden.json", "rime-gyre.json", "short-keys.json", "aggregates-seeds.json", "explored.json", "further.json")])
    mine = entry()
    fill = lambda items, c: [dict(t, instance=t["instance"].format(**c)) for t in items]
    ours = {c["row"]: dict(mine, setting=c, terms=fill(mine["terms"], c), fixed_work=fill(mine["fixed_work"], c)) for c in mine["cells"]}
    pricers = {name: margins.Pricer(instances, designs, m) for name, m in margins.models().items()}
    run = lambda r, **k: margins.row(ours[r], pricers, k, parts=False)
    pair = lambda x: "%+.1f; %+.1f" % (x["q40"]["margin"], x["q64"]["margin"])
    print("3. Terms that read no query (the online error): form, proof | one set-up | 2^10 set-ups and stores, on rows 142, 141, 147, 211")
    for wd in (1, 0):
        for toss in (0, 1):
            print("   %s, %s | %s | %s" % ("wide" if wd else "named", "tossed" if toss else "plain", *[" ".join("%.1f" % up(run(r, wd=wd, toss=toss, Rs=c, ns=c)["q64"]["online"]) for r in ROWS) for c in (0, 10)]))
    print("   wide, tossed, row 142, 64 groups in a run: %s" % " | ".join("%.1f" % up(run(142, toss=1, ng=6, Rs=c, ns=c)["q64"]["online"]) for c in (0, 10)))
    phi = lambda rs: min(1 + 9 * rs * ((1 + two(-11)) ** (31 * 16) - 1), (9 * rs) ** (mp.mpf(1) / 11) * (1 + (1 + two(-11)) ** (31 * 11)) ** (mp.mpf(16) / 11))
    for rs in (1, 1024):
        print("   row 142, %d set-ups: the early test %.1f, tossed lanes at two groups %.1f, at 64 groups %.1f" % (rs, up(lg(two(64) * phi(rs) * two(-131.2))),
              *[up(lg(two(64) * g * (phi(rs) * P**-3 + 9 * Q0**-3))) for g in (2, 64)]))
    print("   counts of sections 3 and 5: honest calls with those of the reduction, and marks: %s" % ", ".join("row %d 2^%.1f, 2^%.1f" % (r, up(lg(
        2 * (two(64) * (two(28) * (1 + mp.mpf(1) / ROWS[r][4]) + two(21) + two(30) + two(30.7)) + two(41) + ROWS[r][1] * two(35)) + marks(r) + two(77))), up(lg(marks(r)))) for r in ROWS))
    print("4. Bytes: kB sent; received (rounds) for a first signature, as specified | named | wide, names made ahead")
    prices = importlib.import_module("lasting_quantum_prices")
    for r in ROWS:
        line = []
        for toss in (False, True):
            old = prices.by_base(r, False, "late", True) if toss else prices.priced(r, False, samples=False)
            new = prices.by_base(r, True, "late", True, TOSSED_WIDE["size"]) if toss else prices.priced(r, True, samples=False)
            if toss:  # call secrets keep 32 bytes
                calls = prices.signing(r, True, True)[4]
                new = (prices.more(new[0], (-32 * calls, -32 * calls * ROWS[r][2])), *new[1:])
            named = (prices.more(old[0], (64, 64 * ROWS[r][2])), *old[1:])
            line.append(" | ".join(prices.cell(x) for x in (old, named, new)))
        t, n, _, h, *_ = ROWS[r]
        op = 736 * (8 if ROWS[r][8] == 87 else 6)
        print("   row %d: plain %s; tossed %s; rule K1 adds 32; %d bytes and keeps %.0f kB" % (r, *line, 32 * n, n * op / 1e3))
    print("5. Margins at depths 2^40; 2^64, one run of key generation, one set-up: databases free | as circuits, padded | as circuits, bare | 2^10 set-ups and stores | 2^10 runs | a guess | a guess at rank 35 (what binds when free)")
    c = ["+12.8; +4.5", "+1.0; -0.3"], [pair(run(r, dealt=1)) for r in (142, 211)]
    need(all(abs(float(x) - float(y)) <= 0.21 for p, q in zip(*c) for x, y in zip(p.split("; "), q.split("; "))), "control on margins")
    print("   control, a dealt key in the wide form on rows 142 and 211: %s, against %s as the margins print them for the wide level" % (c[1], c[0]))
    for wd in (1, 0):
        for toss in (0, 1):
            for r in ROWS:
                f = lambda **k: run(r, wd=wd, toss=toss, **k)
                x = f()
                print("   %s, %s, row %d: %s (%s; %s); plateau %.0f" % ("wide" if wd else "named", "tossed" if toss else "plain", r, " | ".join(pair(y) for y in (
                    x, f(db=2, pad=1), f(db=2), f(Rs=10, ns=10), f(G=10), f(fall=1), f(fall=1, rk=1))), x["q40"]["binds"], x["q64"]["binds"], x["q64"]["plateau"]))
    for r in (142, 211):
        keeps = [max([j for j in range(ROWS[r][0]) if min(v["margin"] for v in run(r, toss=toss, fall=1, gf=ROWS[r][0] - 1 - j).values()) >= 0] or [-1]) for toss in (0, 1)]
        print("   wide, row %d: the largest count of corrupt parties and approvers that keeps both margins at zero or above, plain and tossed: %s" % (r, keeps))
    x = [pair(run(142, db=1, pad=p, **k)) for p in (1, 0) for k in ({}, dict(toss=1))]
    print("   row 142, wide, circuits with no walks, padded (plain, tossed) and bare: %s; the engine key alone under a bare opening: %s" % (x, "; ".join(
        "%+.1f" % (pricers[n].level(dict(ours[142], terms=[ours[142]["terms"][2]], hash=[]), dict(db=1))[0] - margins.yardstick(pricers[n], False)) for n in ("q40", "q64"))))
    for r in (142, 211):
        t, n, s, _, kb, *_ = ROWS[r]
        h = min(s, n - t + 1)
        work = lg(h * two(72) / kb * (2**15 + 2**11 + 2 * (4 * kb + 2)) + two(26)) + 34
        cost = dict(ours[r], fixed_work=[dict(ours[r]["fixed_work"][0], work=work - 21)])
        print("   row %d: fixed work of the database of a solver for the signing key 2^%.0f gates, a plateau of 2^%.0f; the loops 2^%.0f gates, 2^%.0f" % (
            r, ceil(work), ceil(pricers["q64"].plateau(cost, {})), ceil(93.4 + 18), ceil(pricers["q64"].plateau(ours[r], {}))))
    print("FAIL " + ", ".join(failed) if failed else "all checks hold")
    sys.exit(1 if failed else 0)
