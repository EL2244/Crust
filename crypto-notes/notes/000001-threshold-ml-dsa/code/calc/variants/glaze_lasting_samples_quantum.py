#!/usr/bin/env python3
"""Terms, bytes and margins of proofs/glaze-lasting-samples-quantum.md: Glaze with commitments by one sample against quantum queries.
Run: python3 glaze_lasting_samples_quantum.py   (from code/calc/variants; needs numpy, scipy and mpmath; about five minutes)
     python3 glaze_lasting_samples_quantum.py entry   prints the bound as an entry for ../margins/_data

1. Counts that the proof reads.   2. The terms in queries of Theorems 1 and 2, nested as in the text, with all advantages and all terms that
read no query at zero.   3. Bytes.   4. Margins with tossed names, by the programs of ../margins on the stored prices.
5. Names from nonces: the load of the tables at the best length M for each work, with the sizes and shifts of form (b) in three_tables.out.
No lattice instance is priced here. Logarithms are base 2.
Controls: a dealt key at the wide constants returns the stored margins of the wide level on samples, each narrow constant alone takes the wide
sum over the search among challenges, digests of 32 bytes in the chains and a search with no fresh start are void, and too short tables miss.
"""
import importlib
import json
import os
import sys
from math import ceil, comb
from multiprocessing import get_context

import mpmath as mp

import glaze_lasting_quantum_keys as gk
from glaze_lasting_quantum_keys import D0, P, Q0, ROWS, down, key, lg, rt, rules, transfers, two, up

failed = []
need = lambda ok, what: failed.extend([] if ok else [what])
SHORT = {False: -195.9, True: -232.4}
LOAD, SHIFT = (21.9, 22.5), (1.6, 1.5)  # log2 of the bits of 3M samples over M, and the fall of the price with a quantum sieve: engine key, own secret


def chain(q, d, n, e, w, delta=D0):
    """Theorem 8 of the lift, for witnesses of w entries whose points name two heads at most."""
    s = q + n
    a = 2 * (rt(e) + rt((2 * w + 2) * s * delta)) * rt(d * q) + n * rt(3 * s * delta)
    return (a + rt(n * e + 2 * a * rt(n * e))) ** 2


tab = lambda q, d, cells, size: rt((q + cells) / size**3) * (mp.mpf("6.2") * rt(d * q) + mp.mpf("3.5") * cells)
miss = lambda runs, size: 9 * (two(24) + two(27)) * runs**3 / (2 * size**2)


def terms(q, d, row=142, wide=True, lev=False, dash=False, size=None, pad=False, r0=1, starts=two(10), n=two(104), runs=two(64), cells=two(80), guess=1, change=None):
    t, parties, _, h, *_ = ROWS[row]
    c = dict(delta=D0 if wide else two(-384), lanes=6 if wide else 5, field=6 if wide else 5, column=6 if wide else 5, base=256 if wide else 216,
             omega=P ** (6 if wide else 5), long=wide, short=SHORT[wide], link=D0, early=4 if wide else 3)
    c.update(change or {})
    s, dq, sr, col, bind, small, _, beside = rules(q, d, n)
    ch = lambda e, w: chain(q, d, n, e, w, c["link"])
    m, u, ell, side, o = parties - t + 1, dq * two(-256), two(80), 2**13 * runs, {}
    b2, delta = comb(m, 2), c["delta"]
    o["x32"] = 2 * rt(u) * ((4 if c["long"] else 7) + rt(b2))
    o["x64"] = 16 * rt(dq * n * D0) + 3 * rt(d * s * n * two(-1000))
    o["sr"] = small(31)
    o["new"] = rt(40 * s * runs * D0) + (0 if c["long"] else rt(s * runs * two(-256)))
    o["col"] = col(delta) + col(2**7 * Q0**-5) + (col(6 * Q0 ** -c["early"]) if lev else 0)
    e1 = (11 + b2) * n * two(-256) + n * n * (two(-505) + D0 + delta) + sr(n * D0) + sr(delta) + o["new"] ** 2 + 2 * s * n * D0 + parties**4 * two(-256)
    o["tr"], etr = transfers(q, d, n, t, parties, starts, c["base"], c["omega"], rows=False)
    o["wt"] = ch(two(c["short"]), 3) + ch(P ** -c["field"], 3) + ch(two(19.4) * P ** -c["column"], 4) + ch(m * P ** -c["lanes"], 5) + (ch(Q0 ** -c["early"], 3) if lev else 0)
    xv, xr, xs = (rt(s * runs * D0), rt(67 * s * runs * D0), 1400 * s * rt(s * D0)) if lev else (0, 0, 0)  # x_r is kept under a dash, as for a set of all classes
    o["dash"] = (rt((rt(beside(two(-194.2), 3, D0)) + xs) ** 2 + xv**2) + xv) ** 2 if dash else mp.mpf(0)
    dig = (2 * xr) ** 2 + o["dash"] + (rt((rt(bind(side, D0) + o["wt"]) + 8 * s * rt(side * D0)) ** 2 + xv**2) + xv) ** 2
    o["ext"], o["bind"] = 8 * s * rt(ell * delta), bind(ell, delta)
    o["coin"] = ch((2 / (P - 1)) ** c["lanes"], 2**16 if lev else 17)
    y3 = o["bind"] + o["coin"] + two(0.54) * o["ext"] ** ((2 - 2 / mp.mpf(5975)) * (1 - two(-14)))
    y2 = two(0.25) * (rt(y3) + o["ext"]) ** 2
    if size:
        o["tab"] = tab(q, d, cells, size)
        y2 = (rt(y2) + o["tab"]) ** 2 / (1 - miss(runs, size))
    y1 = mp.mpf("1.001") * (rt(etr + dig + y2) + o["tr"]) ** 2
    star = o["col"] + (rt(e1 + y1) + o["x32"] + o["x64"] + o["sr"] + o["new"]) ** 2
    e0, ek, xk, z = key(q, d, n, t, parties, h, r0, pad)
    o["key"] = e0 + (rt(ek) + xk) ** 2
    y = (rt(star + z["c1"] + z["rho"] ** 2 + z["bind"]) + z["rho"] + z["g"] + z["com"]) ** 2
    o["all"] = guess * (sr(two(-255)) + n * two(-256) + e0 + (rt(ek + r0 * y) + xk) ** 2)
    return o


long_enough = lambda q, least: max(two(least), 4 * (q + two(80)))


def void(d, tables=None, **k):
    at = lambda x: terms(two(x), two(d), size=long_enough(two(x), tables) if tables else None, **k)["all"]
    lo, hi = d, 256.0 - d
    if at(lo) >= 1:
        return None
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if at(mid) < 1 else (lo, mid)
    return lo


def entry():
    """The entry of glaze_lasting_quantum_keys.py, with the terms that change on samples."""
    e = gk.entry()
    src = "proofs/glaze-lasting-samples-quantum.md, "
    keyed = {"keygen": "R", "guess": "gs"}
    eng, ses = dict(keyed, constant="FE"), dict(keyed, constant="Fe")
    core = dict(ses, renyi="ren", end="end")
    item = lambda x, short, under, root=False: dict(log2=x, short=short, under=under, src=src + "Theorems 1 and 2", **({"root": True} if root else {}))
    stat = lambda x, why, under, root=False: dict(log2=x, why=why, under=under, src=src + "Theorems 1 and 2", **({"root": True} if root else {}))
    let = e["let"]
    for k in ("phi", "fq", "th", "eL", "e0", "e1", "e2", "e3", "e4", "wit", "c4", "A3", "A4", "b3", "b4", "A0", "b0", "el2", "d2", "walks", "dbr", "tie"):
        del let[k]
    order = list(let.items())
    let.clear()
    let.update({"cg": "Qe + 14", "sg": "max(20, log2(2**Qh + 2**cg))", "lM": "max(sg + log2(3), (3*Qe + log2(9*(2**24 + 2**27)))/2) + off",
                "ft": "-log2(1 - 4.5*(2**24 + 2**27)*2**(3*Qe - 2*lM)) if tb else 0", "xt": "(sg - 3*lM)/2 + log2(6.2*2**((D + Qh)/2) + 3.5*2**cg)"})
    for k, v in order:
        let[k] = {"ell": "log2((k*2**Qa/Kb + op)*(4*Kb + 2))",
                  "Fe": "log2(1.001) + (2**(Qe - 77.9) + 2**(ns - 13.0) + 2**(Rs - 82) + 0.005)/ln(2) + ft"}.get(k, v)
    link = lambda e_, w: "2*(sqrt(%s) + sqrt(2*%s + 2)*2**((s - 512)/2))*dq + sqrt(3)*2**(Hn + (s - 512)/2)" % (e_, w)
    grow = lambda a, e_: "%s*(%s + 2*sqrt(%s)*rn + 2*sqrt(%s*rn*rn + 2*%s*sqrt(%s)*rn))" % (a, a, e_, e_, a, e_)
    let.update({"le": "el if el else (4 if wd else 3)", "eS": "2**(-232.4 if wd else -195.9)", "eW": "2**(-la*lp)", "eK": "2**(19.4 - la*lp)", "eL": "m*2**(-la*lp)", "eE": "2**(-le*lq)", "eD": "2**-194.2", "wc": "65536 if lev else 17",
                "AS": link("eS", 3), "AW": link("eW", 3), "AK": link("eK", 4), "AL": link("eL", 5), "AE": link("eE", 3), "AC": link("eC", "wc"),
                "AD": "3.1416*(sqrt(eD) + sqrt(8)*2**((s - 512)/2))*dq + 2*sqrt(6)*2**(Hn + (s - 512)/2)",
                "walks": "32*k*(2 + ceil(log2(Kb))) + op*(2 + ceil(log2(Kb)))", "dbr": "max(0, 26.0 + log2(2**D + (walks if db == 2 else 0)) - 22.7) if db else 0",
                "l1": "%.1f + log2(2**dbk + 2**(lM + max(%.1f, cv) - Qh - 21)) if tb else dbk" % (SHIFT[0], LOAD[0]),
                "l2": "%.1f + log2(2**dbk + 2**(lM + %.1f - Qh - 21)) if tb else dbk" % (SHIFT[1], LOAD[1])})
    term = lambda i, loss, why, runs: dict(instance=i, role="machinery", loss=loss, why=why, src=src + "Theorems 1 and 2", runs=runs)
    e["terms"][2:4] = [term("mlwe-glaze-lasting-late", dict(ses, stores="-999 if rk else ns"), "One hop for each store.", "l1"),
                       term("mlwe-glaze-lasting-late-35", dict(ses, stores="ns if rk else -999"), "The same at rank 35.", "l1"),
                       term("mlwe-glaze-lasting-own", dict(ses, sessions="-999 if rk else Rs + log2(m)"), "One hop for each honest party and set-up.", "l2"),
                       term("mlwe-glaze-lasting-own-42", dict(ses, sessions="Rs + log2(m) if rk else -999"), "The same at rank 42.", "l2")]
    col, bind = "2 + 2*log2(2*sqrt(2)*dq + rn) + s - %s", "2*log2(3.1416*sqrt(2)*dq + 2*sqrt(2)*2**Hn) + log2(2**s + 2**(%s)) - %s"
    old = e["hash"]
    e["hash"] = old[:11] + [item("2*log2(16*dq*rn*2**-256 + 3*2**((D + s + Hn - 1000)/2))", "search on 64-byte strings", keyed, True)] + old[12:19] + [
        item("2 + u + 2*log2(22)", "search on hidden leaves", eng, True), old[20], old[21],
        item(col % "(le*lq - log2(6)) if lev else -999", "collisions on pads of the early test", {"keygen": "0 if dealt else R", "guess": "gs"}),
        item(bind % ("Qe + 13", 512), "binding of extracted points", eng), item("6 + 2*Qh + Qe + 13 - 512", "extraction from a database", eng, True),
        item("2*log2(2 + 2*sqrt(67)) + s + Qe - 512 if lev else -999", "points set afresh", eng, True),
        item("log2(%s + %s + %s)" % (grow("AS", "eS"), grow("AW", "eW"), grow("AK", "eK")), "search for a false proof", eng),
        item("log2(%s + lev*%s)" % (grow("AL", "eL"), grow("AE", "eE")), "search on lanes of Check and the early test", eng),
        item("2*log2(sqrt(AD*(AD + 2*sqrt(3*eD*rn*rn + 2*sqrt(2)*AD*sqrt(eD)*rn) + 2*sqrt(2*eD)*rn)) + 1400*2**(1.5*s - 256)) if dash else -999", "search on hashed projections", eng),
        item(bind % ("ell", "dl"), "binding of extracted points", ses), item("6 + 2*Qh + ell - dl", "extraction from a database", ses, True),
        item("pw*(6 + 2*Qh + ell - dl)", "extraction from a database", core, True), item("log2(%s)" % grow("AC", "eC"), "search for a false coin", ses),
        item("2*xt if tb else -999", "three tables", ses, True)]
    old = e["stat"]
    e["stat"] = [stat("Qe - (128.4 if lev and not dash else 131.2)", "The early test passes in a run that is not good.", ses), stat("Rs + log2(m*k) - 100", "A corrupt prover guesses digits.", eng), old[3],
                 stat("Rs + log2(m*(2**-128.9 + 2**-103) + m*N*(2**-160 + 2**(1 - kb)))", "A false tie, a long tag or tail, or an error of a run of transfers.", eng)] + old[5:11] + [
        stat("log2(2**Hn*(eS + eW + eK + eL + eC + 3*dash*eD) + 80*2**(3*Hn - dl))", "The part of honest calls in weights, proofs and binding.", ses)] + old[12:]
    e["counts"].update(lev=0, dash=0, tb=0, off=0, cv=0, el=0)
    e.update(id="glaze-lasting-samples-quantum", name="Glaze with commitments by one sample, quantum queries",
             count_text="wd = 1 the wide constants, 0 the narrow ones; tb = 1 names from nonces, on tables that off lengthens, in bits, beyond the premises of Theorem 2 (take the best off at each work); cv log2 of the gates over M for forming the listed vectors of the engine key, if above the load; lev the levers, dash a class with hashed projections; el the lanes of the hashed early test, if not those of the form; pad rule K1; G log2 of the runs of key generation of a party; Rs, ns log2 of set-ups and stores; rk = 1 ranks 35 and 42; db = 1 charges each database as a circuit, db = 2 also the walks; toss and ng stay at their values")
    return e


if __name__ == "__main__" and sys.argv[1:] == ["entry"]:
    print(json.dumps(entry(), indent=1))
elif __name__ == "__main__":
    show = lambda x: "none" if not x else "%.1f" % lg(x)
    blocks = 65536 // (4 + 6 + 1 + 4)
    links = 2 * blocks * (4 + 2 + 1) + 16
    labels = lambda m, per, masks, first: ceil((m + 31 * (per + 12 * 64)) / 256) + 64 * ceil((first + 31 * masks) / 256)
    opened = max(labels(48, 3, 24, 568), labels(99, 10, 24, 568))
    need(links <= 2**16 and opened <= 2**9 and 32 * opened + 256 < 2**14 and 32 * 33 < 2**14 and 31 + 62 * 64 < 2**13 and (31 + 9) * 6 <= 2**8 and 95 + 6 * blocks < 2**15, "counts")
    print("1. At most %d blocks in 65,536 slots, so %d links for a coin; %d labels opened for an own secret in a run, %d cells read; %d digit tests; marks for an attempt under 2^%.1f"
          % (blocks, links, opened, 32 * opened + 256, 31 + 62 * 64, up(lg((31 + 9) * 6))))
    need(3 * mp.pi * rt(2) * 99 < 1400 and 67 * 67 * D0 < two(-499) and two(-128.4) - two(-128.6) < two(-131.2) and 3 * mp.e**-98 + two(-380) + 2 * two(-104) < 2 * two(-103), "constants")
    print("   factor for 99 rows %.0f; equal seeds of rows 2^%.1f; 2^-128.4 less 2^-128.6 is 2^%.1f; eps_M at 2^64 runs: %s at M = 2^111, 2^113, 2^130; least M for 0.04 at 2^36, 2^46, 2^64 runs: %s"
          % (3 * mp.pi * rt(2) * 99, lg(67 * 67 * D0), lg(two(-128.4) - two(-128.6)), ["%.1f" % up(lg(miss(two(64), two(e)))) for e in (111, 113, 130)],
             [next(e for e in range(20, 200) if miss(two(r), two(e)) <= 0.04) for r in (36, 46, 64)]))
    print("2. Terms in queries on row 142 at n = 2^104, 2^64 runs, 2^10 set-ups, 2^80 cells (squares of the terms beside a root); sums rounded up, void points down")
    roots = ("x32", "x64", "sr", "new", "ext", "tr", "tab")
    num = lambda v: "void" if v >= 1 else "%.1f" % up(lg(v))
    def cell(q, d, tables=None, **k):
        v = void(d, tables, **k)
        return "%s; %s" % (num(terms(two(q), two(d), size=long_enough(two(q), tables) if tables else None, **k)["all"]), "none" if v is None else "2^%.1f" % down(v))
    for wide, q, depths in ((True, 128, (32, 64, 96)), (False, 96, (32, 64))):
        for name, k in (("samples", {}), ("levers", dict(lev=True)), ("a dash", dict(lev=True, dash=True)))[: 2 if wide else 3]:
            for d in depths:
                o = terms(two(q), two(d), wide=wide, size=long_enough(two(q), 113), **k)
                print("   %s, %s, Q = 2^%d, D = 2^%d: %s" % ("wide" if wide else "narrow", name, q, d, ", ".join("%s %s" % (a, show(v**2 if a in roots else v)) for a, v in o.items() if a != "all")))
                print("      all; void from: tossed name %s | nonces %s | 2^10 runs of key generation %s | a guess %s | a guess, nonces %s | rows 141, 147, 211 %s | n = 2^112 %s" % (
                    cell(q, d, wide=wide, **k), cell(q, d, 113, wide=wide, **k), cell(q, d, wide=wide, r0=2**10, **k), cell(q, d, wide=wide, guess=comb(25, 16), **k),
                    cell(q, d, 113, wide=wide, guess=comb(25, 16), **k), ", ".join(cell(q, d, row=r, wide=wide, **k) for r in (141, 147, 211)), cell(q, d, wide=wide, n=two(112), **k)))
    at = lambda **k: lg(terms(two(128), two(64), **k)["all"])
    print("   narrow, samples, one query: %s; Q = 2^96, D = 2^32 at n = 2^100, 2^106, 2^108: %s" % (num(terms(1, 1, wide=False)["all"]), [num(terms(two(96), two(32), wide=False, n=two(x))["all"]) for x in (100, 106, 108)]))
    print("   runs of key generation that keep the wide sum at D = 2^64 under 2^-33: %s" % [max(r for r in range(1, 400) if at(r0=r, lev=v) < -33) for v in (False, True)])
    alone = {"59 rows": dict(short=-195.9), "five lanes in the column test": dict(column=5), "five lanes in groups and Check": dict(lanes=5), "a field of degree 5": dict(field=5),
             "216 base transfers": dict(base=216), "D in five residues": dict(omega=P**5)}
    got = {k: at(change=v) for k, v in alone.items()}
    need(all(v > -33 for v in got.values()) and at() < -33 and at(lev=True) < -33, "controls on constants")
    print("   each narrow constant alone, wide, D = 2^64: %s; digests of 48 bytes: %.1f, void from 2^%.1f at D = 2^32" % (
        "; ".join("%s %s" % (k, "void" if v >= 0 else "%.1f" % up(v)) for k, v in got.items()), up(at(change=dict(delta=two(-384)))), down(void(32, change=dict(delta=two(-384))))))
    print("   wide, levers, three lanes in the early test: %s at D = 2^32, %s at D = 2^64" % (cell(128, 32, lev=True, change=dict(early=3)), cell(128, 64, lev=True, change=dict(early=3))))
    sr = rules(two(96), two(64), two(104))[2]
    short_links = terms(two(96), two(64), wide=False, change=dict(link=two(-256)))["all"]
    short_tables = terms(two(96), two(64), wide=False, size=two(112))["all"] / terms(two(96), two(64), wide=False)["all"]
    need(short_links > 1 and sr(two(-128.6)) > 1 and miss(two(64), two(110)) > 1, "controls on links, fresh starts and tables")
    print("   controls: digests of 32 bytes in the chains 2^%.1f; a search on a tossed matrix 2^%.1f; eps_M at M = 2^110 2^%.1f, and M = 2^112 costs %.1f bit" % (
        lg(short_links), lg(sr(two(-128.6))), lg(miss(two(64), two(110))), lg(short_tables)))
    for cells in (96, 104):
        print("   2^%d cells read classically, Q = 2^128, M = 2^130, D = 2^32 and 2^64: wide %s; narrow, Q = 2^96, M = 2^113: %s" % (cells, [num(terms(two(128), two(d), size=two(130), cells=two(cells))["all"]) for d in (32, 64)],
              [num(terms(two(96), two(d), wide=False, size=two(113), cells=two(cells))["all"]) for d in (32, 64)]))

    lev = importlib.import_module("lasting_samples_levers")
    most = max(sum(lev.coin(n, pts, tree, cross)[:2]) for n in range(4, 24) for pts in (64, 128) for tree in (False, True) for cross in (False, True))
    need(most < 2**7, "count of claims")
    print("   sources and masks of a coin: %d at most, so under 2^7 counts of claims" % most)
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "methods"))
    sys.path.insert(0, os.path.join(here, "..", "margins"))
    database, margins = importlib.import_module("_database_costs"), importlib.import_module("_margins")
    longest = 8 * (70 + 8 + 32 + 2950 + 64)
    rate = database.rate(30, longest, 512) + 1.7
    need(rate <= 26.0, "rate of the database")
    print("3. The longest entry of the database is a leaf of %d bits, C = %.2f. Bytes: kB sent; received (rounds) for a first signature, narrow | with a name | wide | wide with a name" % (longest, ceil(100 * rate) / 100))
    prices = importlib.import_module("lasting_quantum_prices")
    q0 = 2**132 - 10239
    eta = next(x for x in range(2, 99) if pow(x, (q0 - 1) // 2, q0) == q0 - 1)
    need(q0 % 4 == 1 and pow(eta - 1, (q0 - 1) // 2, q0) == 1, "field of degree four")
    lane = 2 * 18.5 + 2 * 20 * 1.06 / 8 + 16.5
    print("   X^4 - %d is irreducible modulo Q, since %d is no square and Q is 1 modulo 4 (control: %d is a square); a fourth lane of the early test adds %.0f bytes for each partner, each way" % (eta, eta, eta - 1, lane))
    every = dict(carries=True, cross=True, classes=True, sums=True, ahead=True)
    for r in ROWS:
        name, line = (64, 64 * ROWS[r][2]), []
        for k in ({}, dict(every, hashed=1)):
            old, new = prices.priced(r, False, **k), prices.priced(r, True, **k)
            if k:
                new = (prices.more(new[0], (lane * (ROWS[r][2] - 1),) * 2), *new[1:])
            line.append(" | ".join(prices.cell(x) for x in (old, (prices.more(old[0], name), *old[1:]), (prices.more(new[0], (-name[0], -name[1])), *new[1:]), new)))
        print("   row %d: samples %s; levers %s; a dash %s" % (r, *line, prices.cell(prices.priced(r, False, **dict(every, hashed=2)))))
    data = os.path.join(here, "..", "margins", "_data")
    instances, designs = margins.load([os.path.join(data, f) for f in ("yardstick.json", "hidden.json", "rime-gyre.json", "short-keys.json", "aggregates-seeds.json", "explored.json", "further.json")])
    mine = entry()
    fill = lambda items, c: [dict(t, instance=t["instance"].format(**c)) for t in items]
    ours = {c["row"]: dict(mine, setting=c, terms=fill(mine["terms"], c), fixed_work=fill(mine["fixed_work"], c)) for c in mine["cells"]}
    pricers = {name: margins.Pricer(instances, designs, m) for name, m in margins.models().items()}
    run = lambda r, **k: margins.row(ours[r], pricers, k, parts=False)
    pair = lambda x: "%+.1f; %+.1f" % (down(x["q40"]["margin"]), down(x["q64"]["margin"]))
    old = next(d for d in designs if d["model"] == "QROM" and d["setting"].get("row") == 142 and any(t["instance"] == "mlwe-glaze-lasting-own" for t in d["terms"]))
    a, b = margins.row(old, pricers, dict(dealt=1), parts=False), run(142, dealt=1)
    need(all(abs(a[x]["margin"] - b[x]["margin"]) <= 0.6 for x in a), "control on margins")
    print("4. Margins at depths 2^40; 2^64, rounded down. Control, a dealt key at the wide constants on row 142: %s, against %s by the stored entry" % (pair(b), pair(a)))
    print("   form, row: one set-up | 2^10 set-ups and stores | 2^10 runs of key generation | a guess | a guess at ranks 35 and 42 | databases as circuits, padded | bare (what binds); online error after one set-up, at the cap; plateau the same")
    for wd, tb in ((1, 0), (0, 0)):
        for name, k in (("samples", {}), ("levers", dict(lev=1)), ("a dash", dict(lev=1, dash=1)))[: 2 if wd else 3]:
            for r in ROWS:
                f = lambda **z: run(r, wd=wd, tb=tb, **k, **z)
                x, y = f(), f(Rs=10, ns=10)
                print("   %s, %s, %s, row %d: %s (%s; %s); %.1f, %.1f; %.0f, %.0f" % ("wide" if wd else "narrow", "nonces" if tb else "tossed name", name, r, " | ".join(pair(z) for z in (
                    x, y, f(G=10), f(fall=1), f(fall=1, rk=1), f(db=2, pad=1), f(db=2))), x["q40"]["binds"], x["q64"]["binds"], up(x["q64"]["online"]), up(y["q64"]["online"]), ceil(x["q64"]["plateau"]), ceil(y["q64"]["plateau"])))
    print("   wide, tossed name, levers, three lanes in the early test: row 142 %s" % pair(run(142, lev=1, el=3)))
    print("   databases as circuits with no walks, padded and bare, wide, row 142: %s" % [pair(run(142, db=1, pad=p)) for p in (1, 0)])
    keeps = [max([j for j in range(ROWS[r][0]) if min(v["margin"] for v in run(r, fall=1, gf=ROWS[r][0] - 1 - j).values()) >= 0] or [-1]) for r in (142, 147, 211)]
    print("   wide, rows 142, 147, 211: the largest count of corrupt parties and approvers that keeps both margins at zero or above %s" % keeps)

    p1, p2 = (pricers["q40"].price(x) for x in ("mlwe-glaze-lasting-late", "mlwe-glaze-lasting-own"))
    def alone(q, d, runs, stores, m=9, size=None):
        """The new terms alone: both kinds of hops with their load, and the root of the tables, at the best M or at a given one."""
        g = runs * 2**14
        f = lambda x: two(0.26) * (rt(stores * (q * two(21) + x * two(LOAD[0])) * two(SHIFT[0] - p1) + stores * m * (q * two(21) + x * two(LOAD[1])) * two(SHIFT[1] - p2))
                                   + rt(max(q + g, two(20)) / x**3) * (mp.mpf("6.2") * rt(d * q) + mp.mpf("3.5") * g)) ** 2 / (1 - miss(runs, x))
        start = max(3 * max(q + g, two(20)), rt(9 * (two(24) + two(27)) * runs**3))
        return (f(size), lg(size)) if size else min((f(start * two(j / 4)), lg(start) + j / 4) for j in range(200))
    print("5. Names from nonces on row 142, stored prices %.1f and %.1f. Runs, set-ups and stores | plateau of the new terms with free starts (log2 M) | log2 Q under which they lie over the line of a stock key, and their value there, at depths 2^40, 2^64" % (p1, p2))
    for r in (36, 46, 55, 64):
        for st in (0, 10):
            flat, cross = alone(1, 1, two(r), two(st)), []
            for depth, level in ((30, 191.8), (54, 189.9)):
                over = [x / 2 for x in range(0, 321) if lg(alone(two(x / 2), two(min(x / 2, depth)), two(r), two(st))[0]) > x / 2 + 21 - level]
                top = max(over) + 0.5
                cross.append("all" if top > 160 else "%.1f, %.1f" % (top, up(lg(alone(two(top), two(min(top, depth)), two(r), two(st))[0]))))
            print("   2^%d, 2^%d | %.1f (%.0f) | %s" % (r, st, up(lg(flat[0])), flat[1], "; ".join(cross)))
    print("   at M = 2^113 and 2^64 runs: plateau %.1f after one set-up, %.1f at 2^10" % tuple(up(lg(alone(1, 1, two(64), two(st), size=two(113))[0])) for st in (0, 10)))

    class Tuned(margins.Pricer):
        def bound(self, d, w, over, only=None):
            if not over.get("tb"):
                return super().bound(d, w, over, only)
            f = lambda x: self._bound(d, w, {**over, "off": x}, only)
            lo, hi, g = 0.0, 48.0, 0.618  # the bound has one minimum in log M
            a, b = hi - g * (hi - lo), lo + g * (hi - lo)
            fa, fb = f(a), f(b)
            for _ in range(16):
                if fa[0] < fb[0]:
                    hi, b, fb = b, a, fa
                    a = hi - g * (hi - lo)
                    fa = f(a)
                else:
                    lo, a, fa = a, b, fb
                    b = lo + g * (hi - lo)
                    fb = f(b)
            return min(f(0.0), fa, fb, key=lambda x: x[0])

    tuned = {k: Tuned(instances, designs, x) for k, x in margins.models().items() if k in ("q40", "q64")}
    def readings(job):
        """Margins over all work, where the bound reaches 1, and over the work at which it lies above each mark (None: the online error)."""
        r, model, over, marks = job
        p, d, seen = tuned[model], ours[r], {}
        at = lambda w: seen[w] if w in seen else seen.setdefault(w, p.bound(d, w, over)[0])
        ratio = lambda w: w - min(0.0, at(w))
        level, where, _, end = p.level(d, over)
        grid = [21 + (end - 21) * j / 40 for j in range(41)] + [where, 21.0 + (p.m.depth or 0)]
        base, online, out = margins.yardstick(p, False), p.online(d, dict(over, tb=0, cv=0)), []  # long tables leave the online error as it is
        for m in marks:
            lo, hi = 21.0, end
            for _ in range(20):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if at(mid) < (online if m is None else m) else (lo, mid)
            best = min([hi] + [w for w in grid if hi <= w <= end], key=ratio)
            for step in (2, 1, 0.5, 0.25, 0.1):
                best = min((w for w in (best - step, best, best + step) if hi <= w <= end), key=ratio)
            out.append(ratio(best) - base)
        return [min([level] + [ratio(w) for w in grid]) - base, end - base, online] + out

    lines = []
    for st in (0, 10):
        for name, k, rows in (("narrow", dict(wd=0), (142, 211)), ("narrow, A to C", dict(wd=0, lev=1), (142,)), ("narrow, a dash", dict(wd=0, lev=1, dash=1), (142,)),
                              ("wide", dict(wd=1), (142, 147, 211)), ("wide, levers", dict(wd=1, lev=1), (142,))):
            for r in rows:
                lines.append(("%s, 2^%d set-ups and stores" % (name, st), r, dict(k, Rs=st, ns=st), (None, -60, -66, -67.5) if (st, r, k.get("lev")) == (0, 142, None) else (None, -60)))
    lines += [("wide, 2^%d set-ups and stores" % st, 142, dict(wd=1, Rs=st, ns=st), (None, -60)) for st in (3, 5, 6)]
    lines += [("wide, 2^36 runs", 142, dict(wd=1, Qe=36, Qa=44, Qs=42), (None, -60)), ("wide, a guess", 142, dict(wd=1, fall=1), (None, -39)),
              ("wide, databases as circuits", 142, dict(wd=1, db=2), (None, -60))]
    lines += [("wide, 2^%d runs of key generation" % g, 142, dict(wd=1, G=g), (None, -60)) for g in (4, 7)]
    lines += [("wide, a load of 2^%.1f M gates for the engine key" % cv, 142, dict(wd=1, cv=cv), (None, -60)) for cv in (27.6, 30.6)]
    jobs = [(r, m, dict(o, tb=tb), marks if tb else marks[1:2]) for _, r, o, marks in lines for tb in (1, 0) for m in ("q40", "q64")]
    with get_context("fork").Pool(min(12, os.cpu_count())) as pool:
        done = pool.map(readings, jobs, 1)
    both = lambda x, y, j: "%+.1f; %+.1f" % (down(x[j]), down(y[j]))
    print("   margins at 2^64 runs, rounded down: form, row | over all work | where the bound reaches 1 | online error | above it | above each further mark | tossed name: over all work; above the first mark")
    for i, (name, r, o, marks) in enumerate(lines):
        x, y, u, v = done[4 * i:4 * i + 4]
        print("   %s, row %d | %s | %s | %.1f | %s | %s | %s | %s" % (name, r, both(x, y, 0), both(x, y, 1), up(x[2]), both(x, y, 3),
              ", ".join("2^%s: %s" % (m, both(x, y, 4 + j)) for j, m in enumerate(marks[1:])), both(u, v, 0), both(u, v, 3)))
    need(both(*done[2:4], 0) == "-22.4; -29.2", "control on the readings")
    print("   the bound at one call, narrow, row 142, one set-up: 2^%.1f" % up(tuned["q40"].bound(ours[142], 21, dict(wd=0, tb=1))[0]))
    print("FAIL " + ", ".join(failed) if failed else "all checks hold")
    sys.exit(1 if failed else 0)
