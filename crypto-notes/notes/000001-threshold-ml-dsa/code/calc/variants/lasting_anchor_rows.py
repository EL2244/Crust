#!/usr/bin/env python3
"""Conditions and prices of proofs/glaze-lasting-anchor.md.

Run: python3 lasting_anchor_rows.py   (from code/calc/variants; about two minutes)
It prints each condition beside its bound (three lines hold figures with no test, marked ok, and the last of them has a second figure in the place of the bound), changes one constant at a time, where each change must fail a condition, and prices set-up, join and move.
Logarithms are base 2. MB and kB are 10^6 and 10^3 bytes of one party, sent; received.
"""
import sys
from dataclasses import replace
from math import comb

import mpmath as mp

import _lasting_samples as smp
import _lasting_setup as su
from _lasting_pool import P, ROWS, fields, pack
from lasting_pool_rows import L2, long_noise, row_error, sm, two, width
from lasting_setup_costs import TOSSED

mp.mp.prec = 500
BASE = ROWS["late 256"]["X0"]  # the anchor run takes the constants of the lasting pool
RUNS, HASHES = 64, 180  # log2 of the caps on runs and on hash calls
ANCHOR = {"late 256": dict(rows=69, own=(1, 8), noise="4.2", eps="-131.1", run="-130.4")}


def image(deg, rank, rows, Q, B):
    """Lemma N1: log2 of the chance that a uniform matrix has a nonzero vector whose image is no longer than B."""
    lq, total = L2(Q), mp.mpf(0)
    for r in range(1, deg + 1):
        D = r * rows
        points = 0 if L2(B) < lq * (1 - mp.mpf(r) / deg) else D * L2(B + mp.sqrt(D) / 2) + D / 2 * L2(mp.pi) - mp.loggamma(mp.mpf(D) / 2 + 1) / mp.log(2)
        total += two(L2(mp.binomial(deg, r)) + rank * r * lq + min(points, D * lq) - D * lq)
    return L2(total)


def figures(name, r, a):
    out = []
    hold = lambda what, v, b: out.append((what, v, b, v < b))
    n, m, s, S, na, d = r["slots"], r["m"], r["s"], r["parties"], a["rows"] * r["deg"], r["dmax"]
    hold("log2 of a short image, times 2^180 names", HASHES + image(r["deg"], r["rank"], a["rows"], r["Q"], 6 * r["X0"] + d * (BASE + 18 * mp.sqrt(mp.mpf("1.2") * na) * mp.mpf(a["noise"]))), -4400)
    tail = mp.sqrt((1 + long_noise(n, 140)) * n) * width(r["nz"])
    worst = max(mp.sqrt((1 + long_noise(u * r["deg"], 140)) * u * r["deg"]) for u in range(1, n // r["deg"] + 1)) * width(r["nz"])
    hold("the bound on the own noise is largest at the cap", worst - tail, 1)
    x1 = r["X0"] - d * tail
    out.append(("X1 over X0", x1 / r["X0"], 0, True))
    own = mp.mpf(a["own"][0]) / a["own"][1]
    moved = dict(r, X0=x1, slots=n + na, b1=r["b1"] * (S - 1 + own) / (S - 1))
    eps = (1 - mp.mpf("6.3") * s * two(-32)) ** -(m * (n + na)) * max(row_error(moved)) ** m
    hold("log2 error of the anchored test", L2(eps), mp.mpf(a["eps"]))
    hold("log2 of a run's loss over phi", L2(two(mp.mpf(a["eps"])) + 1 / mp.mpf(r["Q"]) + two(-140)), mp.mpf(a["run"]))
    out.append(("the error with one more projection", L2(eps) * (m + 1) / m, 0, True))
    out.append(("a run at 17 of 25: one set-up, the cap", mp.mpf(a["run"]) + L2("3.5"), mp.mpf(a["run"]) + L2("7.2"), True))
    run = dict(r, slots=na)  # the anchor run: the test of the base on na entries
    hold("log2 error of the test in an anchor run", L2((1 - mp.mpf("6.3") * s * two(-32)) ** -(m * na) * max(row_error(run)) ** m), mp.mpf("-132.5"))
    hold("log2 chance that the noise of an anchor passes 1.2 squared widths a place", -na * (mp.mpf("0.2") - mp.log(mp.mpf("1.2"))) / 2 / mp.log(2), -200)
    V = two(RUNS) * (mp.mpf("1.2") * na * s * s) * (mp.mpf("1.2") * na * mp.mpf(a["noise"]) ** 2) / width(r["y"]) ** 2
    hold("nat for the shifts of 2^64 runs", 14 * mp.sqrt(V) + V / 2, mp.mpf(a.get("nat", "0.005")))
    flat = mp.sqrt(max(mp.mpf(a["noise"]) ** 2 - mp.mpf("10.24"), mp.mpf("1e-9")))
    split = na * (sm(mp.mpf("3.2")) + sm(flat) + 1.01 * sm(mp.mpf(a["noise"])) + 1.01 * sm(mp.mpf("3.2") * flat / mp.mpf(a["noise"])) + two(mp.mpf("-100.48")))
    hold("log2 nat for the draws of one anchor", L2(split), -80)
    hold("honest: (1 + root of 48 / n_a)^2 against the 6/5 of K2'", (1 + mp.sqrt(mp.mpf(m) / na)) ** 2, mp.mpf("1.16"))
    for k in a.get("sizes", (2, 17, S)):  # honest runs, for normal values
        var = lambda parties, res: parties * (width(r["y"]) ** 2 + s * s * n * width(r["nz"]) ** 2) + res * s * s * n * mp.mpf(4) ** r["t"] / 12
        row2 = var(k, k - 1) + s * s * na * 32 * mp.mpf(a["noise"]) ** 2
        hold("honest: chance that K3' fails, %d signers" % k, mp.gammainc(mp.mpf(m) / 2, (k - 1 + own) * r["b1"] / row2 / 2, mp.inf, regularized=True), mp.mpf("3e-4"))
    return out


PLANTS = [("rows", -3), ("own", (0, 1)), ("own", (4, 1)), ("noise", "3.3"), ("noise", "40"), ("eps", "-132.5"), ("run", "-131.2")]


def prices():
    import lasting_samples_prices as first
    small = dict(degree=256, rank=32, bits=132, **su.LATE)
    f, r, na = su.Form(**small), ROWS["late 256"], 69 * 256
    mb = lambda x: "%.1f; %.1f" % (x[0] / 1e6, x[1] / 1e6)
    kb = lambda x, y=(0, 0): "%.0f; %.0f" % ((x[0] + y[0]) / 1e3, (x[1] + y[1]) / 1e3)
    was = first.best(142, "late", merged=True, toss=True, rows=("late 256",))[0], first.least(142)[0]
    ok = mb(su.total(f)) == "37.4; 24.3" and mb(su.total(replace(f, parties=24))) != "37.4; 24.3" and kb(was[0]) == "217; 503" and kb(was[1]) == "149; 185"
    print("control: the set-up among all 25 takes %s MB (printed 37; 24), first signatures %s and %s kB (printed 217; 503 and 149; 185): %s" % (mb(su.total(f)), kb(was[0]), kb(was[1]), "hold" if ok else "MISSED"))
    more = pack(48, 132) - pack(48, r["zbits"]), pack(48, 132) - pack(48, r["zbits"] + 5)
    print("a session: z takes %d bytes more sent and %d more received; first signatures %.1f; %.1f and %.1f; %.1f kB, from %.1f; %.1f and %.1f; %.1f" % (*more, *[(x[i] + more[i]) / 1e3 for x in was for i in (0, 1)], *[x[i] / 1e3 for x in was for i in (0, 1)]))
    print("work of the anchor in a session: %d ring products for the weights and as many for the own image, %.1f MB of streams" % (69 * 32, (69 * 32 * 256 * f.res + 48 * na * 4) / 1e6))
    for T, N in ((17, 25), (13, 19)):
        g, h, j, share, anchor = replace(f, parties=T, signers=T), replace(f, parties=N, signers=T), N - T, f.dealt * f.res, na * f.res
        for name, mod, pair in (("columns", su, ("transfers", "trees", "rows")), ("samples", smp, ("transfers", "trees", "keys"))):
            x = {a: (u, v) for a, u, v in fields(T, 256, 0, 0, "late 256")}
            if mod is smp:
                x["corrections"], x["early test"] = smp.upload(T, 0, 5), smp.early(T)
            run = [anchor + sum(x[a][i] for a in ("nonces", "corrections", "tosses", "projections", "early test")) for i in (0, 1)]
            p, w = mod.parts(g), mod.parts(h)
            link = sum(w[a][0] for a in pair) / (N - 1) + (smp.sample("Q", f.tied + 2) + smp.counters("Q", f.tied + 2) if mod is smp else 0)
            slot = f.base // 4 * 5.5  # a side of a holder has 4 + 20 residues a slot, and one of a grower 5 + 20
            kept, held = (comb(N, 2) - comb(T, 2)) * slot * 49 - j * slot * 24.5, (j * T + 2 * comb(j, 2) + j) * slot * 24.5
            few = mod.total(g)[0], mod.total(g)[1] - p["deal"][1]  # among T the deal sends nothing
            print("%d of %d on %s: among all %s MB, among %d %s (%s); anchor run %.2f; %.2f; store %.1f with all links" % (T, N, name, mb(mod.total(h)), T, mb(few), ", ".join("%s %.1f" % (k, v[0] / 1e6) for k, v in p.items()), run[0] / 1e6, run[1] / 1e6, (mod.store(h) + anchor) / 1e6))
            print("  the anchor run adds %.1f%%; %.1f%% to the set-up among all; kept transfers send %.1f MB and store %.1f" % (100 * run[0] / mod.total(h)[0], 100 * run[1] / mod.total(h)[1], kept / 1e6, held / 1e6))
            for word, base, extra in (("fresh base transfers", TOSSED, 0), ("kept transfers", 0, kept)):
                one = link + base
                print("  %s: a link both ways %.2f MB in the mean of both ends; a joiner sends %.0f MB before its first signature and %.0f for all links; a first holder that serves all %d joins sends %.0f in all, and a party %.0f in the mean" % (
                    word, one / 1e6, (T - 1) * one / 1e6, (N - 1) * one / 1e6, j, (few[0] + run[0] + extra + j * (share + one)) / 1e6, (T * (few[0] + run[0] + extra + j * (share + one)) + j * (N - 1) * one) / N / 1e6))
            ok &= su.conditions(g)["holds"]
        w, new = su.parts(h), TOSSED * (N - 1) + sum(su.parts(h)[a][0] for a in ("transfers", "trees", "rows"))
        print("  a join: a holder sends %.2f MB, the joiner receives %.2f; new shares of the old key: among %d rows on old trees %.1f MB, among all deal and rows %.1f, or %.0f on new links" % (
            share / 1e6, (share + anchor) / 1e6, T, su.parts(g)["rows"][0] / 1e6, (w["deal"][0] + w["rows"][0]) / 1e6, (w["deal"][0] + new) / 1e6))
    big = replace(f, degree=1024, rank=8)
    print("at degree 1,024 among all 25: %s MB on columns, %s on samples" % (mb(su.total(big)), mb(smp.total(big))))
    from lasting_samples_levers import CLASSES, WIDE
    for name, x in list(zip("A B C A' B' C'".split(), CLASSES)) + [("W", WIDE)]:
        rows, listed = x["m"] + 2 * x.get("hashed", 0), 2 * x.get("hashed", 0) * smp.sample("Q", 1)
        print("class %s at 17 signers: %d bytes more sent, %d more received" % (name, pack(rows, 132) - pack(x["m"], x["zbits"]) + listed, pack(rows, 132) - pack(x["m"], x["zbits"] + 5) + 16 * listed))
    return ok


def main():
    good = True
    for name, a in ANCHOR.items():
        print("row", name, "with", a["rows"], "samples in the anchor")
        for what, v, b, ok in figures(name, ROWS[name], a):
            print("  %s %s: %s (bound %s)" % ("ok  " if ok else "FAIL", what, mp.nstr(v, 6), mp.nstr(b, 6)))
            good &= ok
        failed = sum(not all(x[3] for x in figures(name, ROWS[name], dict(a, **{k: a[k] + v if k == "rows" else v}))) for k, v in PLANTS)
        print("  control: changed constants that fail a condition: %d of %d" % (failed, len(PLANTS)))
        good &= failed == len(PLANTS)
    print("least count of samples for the constants of the lasting pool:", next(k for k in range(60, 80) if image(256, 32, k, ROWS["late 256"]["Q"], 12 * BASE + 10**5) < -500))
    print("classes of the levers: class, rows | short image | error of the test | nat | honest failure of K3' at 2 (but for W), 5 and 32 signers | conditions of the class that fail")
    import _lasting_fit as fitter
    from lasting_samples_levers import CLASSES, WIDE, bounds
    for name, r in list(zip("A B C A' B' C'".split(), CLASSES)) + [("W", WIDE)]:
        more = 2 * r.get("hashed", 0)
        r = dict(r, m=r["m"] + more, b1=-(-r["b1"] * (r["m"] + more) // r["m"]))
        eps = "-197.3" if more else "-131.0" if name == "W" else "-128.1"
        x = figures(name, r, dict(ANCHOR["late 256"], eps=eps, run="-131" if more else "-130.3" if name == "W" else "-128.0", nat="0.01", sizes=(5, 32) if name == "W" else (2, 5, 32)))
        left = [] if name == "W" else [w for w in fitter.failed(r, *bounds(r)) if "inside its bits" not in w]
        pick = lambda head: [v for what, v, _, _ in x if what.startswith(head)]
        print("  %s, %d | %s | %s | %s | %s | %d" % (name, r["m"], *[", ".join(mp.nstr(v, 5) for v in pick(h)) for h in ("log2 of a short", "log2 error of the anchored", "nat", "honest: chance")], len(left)))
        good &= not left and all(ok for what, _, _, ok in x if "in an anchor run" not in what)
    w = figures("W", WIDE, dict(ANCHOR["late 256"], sizes=(2,)))[-1][1]
    print("  W at two signers: %s" % mp.nstr(w, 3))
    return prices() and good


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
