"""What adaptive corruption costs Rime with earned responses: factors, rows, the class of keys at the widths (0.7, 0.5), the lower bound and waived releases.

Run: python3 earned_adaptive_costs.py [--all]   (about two minutes; --all searches the rows of _earned_adaptive_rows.json again, in five)
Prices of keys are those that security/margins.md and proofs/glaze-narrower-key.md print. This script prices no instance.
"""
import json
import sys
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, erfc, exp, lcm, log, log2, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

import _rime_earned as RE
import group_keys_key as GK
from _earned_adaptive_search import name, one, row
from _glaze_groups import key_of

STORE, LEVEL, Q, checks = Path(__file__).resolve().parent/"_earned_adaptive_rows.json", 203.8, 8380417, []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
def bits(T, N, f, out=0, start=0): return log2(comb(N - start, T - 1 - start)/comb(N - f - out, T - 1 - f))      # a uniform set of T - 1 that holds the first parties, and must hold f and miss out
NARROW, HALF, MID, WIDE = ([.7, .45], 222.1), ([.7, .5], 227.0), ([.89, .59], 236.6), ([1.0, .663], 242.8)
JOBS = [(*NARROW, 2.0, 17, 17, "sample"), (*NARROW, 12.7, 17, 17, "sample"), (*NARROW, 1.2, 13, 19, "none"), (*NARROW, 2.0, 13, 19, "groups 3"), (*NARROW, 1.2, 13, 19, "groups 3"), (*HALF, 6.1, 13, 19, "groups 3"),
        (*NARROW, 2.0, 17, 25, "groups 5"), (*NARROW, 9.5, 17, 25, "groups 5"), (*NARROW, 5.3, 17, 25, "groups 5"), *[(*HALF, L, 17, 25, "groups 5") for L in (2.0, .7)], (*HALF, 2.0, 17, 25, "groups 4"), (*HALF, 2.0, 17, 25, "groups 3"),
        (*MID, 10.3, 17, 25, "groups 5"), (*MID, 2.0, 17, 25, "groups 5"), (*WIDE, 16.5, 17, 25, "groups 5"),
        ([8.2, 1.68], 208.5, 1.5, 9, 9, "sample"), ([8.2, 1.68], 208.5, .95, 13, 13, "sample"), (*NARROW, 2.0, 13, 19, "none"), (*NARROW, 16.8, 17, 25, "groups 5")]      # (8.2, 1.68) is on ML-DSA-65


def kernel(l, k, b1, b2):
    """log2 of a union bound on the chance of a kernel vector in a box, as in security/rime-wider-adaptive.py."""
    t = [log2(comb(256, r)) + (256 - r)*(l*log2(2*b1 + 1) + (k*log2(2*b2 + 1) if Q**(r/256) <= 16*b2 else 0) - k*log2(Q)) for r in range(256) if Q**(r/256) <= 16*b1]
    return max(t) + log2(sum(2**(x - max(t)) for x in t))


if __name__ == "__main__":
    if "--all" in sys.argv:
        with Pool(2) as p: STORE.write_text(json.dumps(dict(p.map(one, JOBS, 1)), indent=0, separators=(",", ":")).replace(",\n", ",").replace("},", "},\n"))
        sys.exit(0)
    S = json.loads(STORE.read_text())
    print("1. bits of the guess: T of N | all T - 1 fall | f fall: no approval; released, the core (P_1); released, other terms (P_1 + P_2) | f corrupt from the start, released")
    for T, N, fs in ((9, 9, (3,)), (13, 13, (4,)), (17, 17, (5,)), (7, 10, (3,)), (13, 19, (6,)), (17, 25, (8, 12, 14, 15))):
        print("   %d of %d | %.1f | %s" % (T, N, bits(T, N, T - 1), " | ".join("f = %d: %.1f" % (f, bits(T, N, f)) + ("; %.1f; %.1f; from the start %.1f" % (bits(T, N, f, 1), log2(2**bits(T, N, f, 1) + 2**bits(T, N, f, 2)), bits(T, N, f, 1, f)) if N > T else "") for f in fs)))
    ok = True
    for T, N in ((3, 5), (4, 7), (5, 7)):
        for f in range(T):
            for out in (0, 1, 2):
                ok &= sum(set(range(f)) <= set(U) and not set(U) & set(range(f, f + out)) for U in combinations(range(N), T - 1)) == round(comb(N, T - 1)/2**bits(T, N, f, out))
            ok &= abs(bits(T, N, f) - log2(comb(N, f)/comb(T - 1, f))) < 1e-9
    check("a count over all sets returns the three factors at 3 of 5, 4 of 7 and 5 of 7, and the first is C(N, f) / C(T - 1, f)", ok)
    print("2. rows: widths, T of N, key | M; K; D | kB sent; received | attempts; rounds | bits lost: MLWE; ST with the flip | over ML-DSA-65's level: static; after T - 1 falls; ST after them | most falls at the level: no approval; released")
    worst = []
    for j in JOBS:
        r = S[name(j)]; T, N, P = r["T"], r["N"], j[1]; eps = RE.smooth(r); e = RE.exact(r, eps=(max(eps[0], -1500), max(eps[1], -60))); room = P - LEVEL - e["mlwe"]
        most = [max([-1] + [f for f in range(T) if bits(T, N, f, out) <= room]) for out in (0, 1)]
        worst.append((e["mlwe"] - r["L"], e["key"], e["clip"], eps[0], eps[1]))
        print("   %s, %d of %d, %s | %.3f; %d; %d | %.0f; %.0f | %.0f; %.1f | %.2f; %.1f | %+.1f; %+.1f; %+.1f | %d; %d" % (tuple(j[0]), T, N, j[5], exp(r["lm"]), r["K"], r["D"], r["kB"], r["down"], r["attempts"], r["rounds"], e["mlwe"], e["st"],
              room, room - bits(T, N, T - 1), RE.ST[r["fm"]] - e["st"] - LEVEL - bits(T, N, T - 1), *most), flush=True)
        if j[0] == HALF[0] and j[3:] == (17, 25, "groups 5"):
            print("      widths %.0f; %.0f; %.0f; %.0f, grids %d, %d, %d, %d; %d, filter %s, G %d, pick %d of %d, mean nu %.4f, nu_Z %.4f, chi nu^2 %d, Omega_0 %.1f, a %d, R %d, log2 Gamma_0/a %.1f, admitted %.3f"
                  % (*[r[x]/sqrt(T) for x in ("s1", "sr", "sa", "sb")], *r["grid"][:3], r["m"], r["grid"][3], r["filt"][1:], r["G"], *r["pick"], r["nu"], e["nuz"], r["chi"], r["om"], e["a"], e["R"], e["g0"], RE.admitted(r, 300)[0]))
    w = [max(x[a] for x in worst) for a in range(5)]
    check("each row loses at most %.2f bit more than it aims at; key terms under 2^%.1f; clipped mass %.1e; eps_1 under 2^%.0f, eps_n under 2^%.0f" % tuple(w), w[0] < .1 and w[1] < -123.9 and w[2] < 2**-16 and w[3] < -1000 and w[4] < -20)
    x = row(*JOBS[6])["kB"]; check("control: a search returns row 14 of the proof, %.1f kB (511)" % x, abs(x - 511) < 1)
    print("3. classes at the widths (0.7, 0.5) and (0.89, 0.59): widths, T of N, h | budget, worse part | m_0 | log2 of the price of exact draws; of a weighted sum")
    keys = {s: key_of(*s) for s in ((13, 19, 3), (17, 25, 3), (17, 25, 4), (17, 25, 5))}; own = lambda k: 8192*k.m**2
    want = sorted({own(k) for k in keys.values()} | {k.steps(z, r) for k in keys.values() for z in k.alpha for r in (.7, .5)} | {keys[17, 25, 5].steps(z, r) for z in range(1, 10) for r in (.89, .59)})
    with Pool(2) as p: d = dict(zip(want, p.map(GK.divergence, want, 1)))
    ok, vec = True, lambda a, b: 1792*2.0**d[a] + 2048*2.0**d[b] + 2.0**-118.1
    for (T, N, h), k, rho in [(*x, (.7, .5)) for x in keys.items()] + [((17, 25, 5), keys[17, 25, 5], (.89, .59))]:
        wt, unit = k.weights(T), 2**24*lcm(*range(1, k.m + 1))*lcm(*k.kappa.values())
        m0 = max(sum(c*wt[p]**2*Fraction(k.steps(p[0], r), 1024)/Fraction(str(r))**2 for p, c, _ in k.terms(T)[1]) for r in rho)
        cost = k.m*vec(own(k), own(k)) + sum(comb(k.m, z)*k.omega[z]*vec(k.steps(z, rho[0]), k.steps(z, rho[1])) for z in k.alpha)
        top = max(sum(c*abs(k.weights(n)[p])*unit*GK.most(k.steps(p[0], r)) for p, c, _ in k.terms(n)[1]) for r in rho for n in (T, N)); b = max(k.budget(r) for r in rho)
        ok &= b <= 1 and 20*rho[0]*sqrt(m0) < 40 and cost <= 2**-71.5 and top < 2**52 and m0 <= {(13, 19, 3): 2.940, (17, 25, 3): 3.599, (17, 25, 4): 3.035, (17, 25, 5): 2.737}[T, N, h]
        print("   %s, %d of %d, %d | %.5f | %.4f | %.1f; %.1f" % (rho, T, N, h, b, m0, log2(cost), log2(top)))
    check("budgets under 1, m_0 within Table 5 of the proof, entries in range under 40, draws under 2^-71.5 and sums under 2^52, for T and for N signers", ok)
    check("control seen to fail: at the width 0.1 the budget of fives is %.4f" % keys[17, 25, 5].budget(.1), keys[17, 25, 5].budget(.1) > 1)
    print("4. the lower bound, at 7.75 deviations: row | parties that stay honest among T: bound on the first part; on the second, in thousands | an honest value or the key check fails | log2 eps_u")
    E, ok, worst = json.loads((STORE.parent/"_rime_earned_rows.json").read_text()), True, 0
    for label, r, wide in (("5", E["rated||7|10|sample"], 210*5.06), ("6", E["rated||11|13|sample"], 286*3.81), ("12", E["narrower|two|13|19|none"], 50388*10.5), *[(name(j), S[name(j)], 0) for j in JOBS if j[5][0] == "g"]):
        T, N, F = r["T"], r["N"], RE.F[r["fm"]]; s1, s2, M, tau = r["s1"]/sqrt(T), r["sr"]/sqrt(T), exp(r["lm"]), F["tau"] - 1
        key = [sqrt(wide)*x for x in r["pair"]] if wide else [sqrt(N*(float(key_of(T, N, int(label[-1])).alpha[1])*x*x/(N - T + 1)**2 + 8 + 1/12)) for x in r["pair"]]
        size = lambda s, k, left: 7.75*(sqrt(left*s*s + tau*k*k) + left*s) + 4.5*tau*k
        lim, out = (2*(F["top"] - 1), 1047554), []
        for left in (1, 2, 3):
            f = T - left; others = sum(comb(T, a)*comb(N - T, f - a)*M**(T - a) for a in range(max(0, f - N + T), f + 1))/comb(N, f); n = 256*(F["k"] + F["l"])
            miss = comb(N, T)*n*(T*f/N*M + others)/r["c"]*2*exp(-7.75**2/2) + n*erfc(4.5/sqrt(2)) + 1 - r["pp"]; out.append((size(s1, key[0], left), size(s2, key[1], left) + 4*T, miss))
        rest = lambda f: sum(comb(T, a)*comb(N - T, f - a)*M**(T - a) for a in range(max(0, f - N + T), f + 1))/comb(N, f)
        worst = max([worst] + [comb(N, T)*n*(T*f/N*M + rest(f))/r["c"]*erfc(7.75/sqrt(2)) + n*erfc(4.5/sqrt(2)) + 1 - r["pp"] for f in range(1, T)])
        eu = kernel(F["l"], F["k"], 9*key[0], 9*key[1]); ok &= all(a < lim[0] and b < lim[1] and m < .1 for a, b, m in out[:1 if label in "56" else 2]) and (eu < -100) == (label != "12")
        print("   %s | %s | %.3f | %.0f" % (label, "; ".join("%d: %.0f, %.0f" % (a + 1, x/1e3, y/1e3) for a, (x, y, _) in enumerate(out)), max(x[2] for x in out[:2]), eu))
    check("with one party left, and with two but on rows 5 and 6, both bounds lie under those of the format's own MSIS, and honest values fail with chance under 0.1; eps_u is void on row 12 alone", ok)
    check("on normal tails honest values fail with chance under 0.07 on all these rows and for all f: %.3f" % worst, worst < .07)
    print("   the bound at f = 8 and f = 2 on row 14, in millions: %.2f, %.2f (q/2 = %.2f)" % (*[7.75*(sqrt(x) + x)*28619/1e6 for x in (9, 15)], Q/2e6))
    print("5. waived releases, by the count of security/rime-wider-adaptive.py, with no proof: row | mean of a refused response along its shift, in deviations | refused nonces in a session | bits if each of 16 falls meets one open session; two; three")
    for label, r, P in (("14", E["narrower|two|17|25|groups 5"], 222.1), ("900 kB", S[name(JOBS[10])], 227.0)):
        y = np.linspace(-14, 14, 28001); nu, M, dn = r["nu"], exp(r["lm"]), np.exp(-y*y/2)/sqrt(2*np.pi)*.001; no = dn*(1 - np.minimum(1, np.exp(-y*nu - nu*nu/2)/M)); mean = (no*(y + nu)).sum()/no.sum()
        G = [np.maximum(M*np.exp(y*nu/sqrt(h) - nu*nu/(2*h)) - 1, 0)/(M - 1) for h in range(2, 18)]      # the sum of h nonces, one of them refused, over the planted sum
        cost = lambda n: min((n*sum(log(dn @ g**b) for g in G) + P*log(2))/b/log(2) for b in 2**np.arange(1, 8.01, .125))
        print("   %s | %.3f | %.1f | %.1f; %.1f; %.1f" % (label, mean, r["K"]*(1 - 1/M), *[cost(x*r["K"]*(1 - 1/M)) for x in (1, 2, 3)]))
        check("control: this mean is nu / (1 - 1/M) = %.3f, and the chi-square at h = 2 is half its square (%.4f)" % (nu/(1 - 1/M), dn @ G[0]**2 - 1), abs(mean*(1 - 1/M)/nu - 1) < 1e-3 and abs((dn @ G[0]**2 - 1)/(mean**2/2) - 1) < .01)
    print("   a hidden part has many preimages from the width %.0f on; keys of ML-KEM-1024 for 16 pairs take %.0f kB" % (Q**(8/15)/sqrt(2*np.pi*np.e), 16*1.568))
    small = lambda deal: log2((0 if deal else 2**-127 + 72*2**-174) + (2**-118 + 2**-127 if deal else 2**-126 + 2**-200) + 1.01*(41*2**-130)**(1 - 2**-14) + 2**-125) + bits(17, 25, 16)
    print("6. all advantages zero, 17 of 25, Q_h = 2^128, after T - 1 falls: one run 2^%.1f, a deal 2^%.1f; a run with guesses of 72 + 45 keys of 32 bytes 2^%.1f" % (small(0), small(1), log2(2**small(0) + 117*2**(bits(17, 25, 16) - 128))))
    for j in (JOBS[9], JOBS[10]):
        r = S[name(j)]; print("   the row of %.0f kB keeps the level after T - 1 falls up to 2^%.1f attempts" % (r["kB"], int(10*brentq(lambda la: RE.exact(r, la, -68)["mlwe"] - j[1] + LEVEL + bits(17, 25, 16), 43, 50, xtol=.01))/10))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
