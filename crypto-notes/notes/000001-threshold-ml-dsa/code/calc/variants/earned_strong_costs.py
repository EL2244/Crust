"""Levels of the strong forms of Rime with earned responses, on the sixteen rows of proofs/rime-earned.md, for section 2 and Table 1 of proofs/rime-earned-properties.md.

Run: python3 earned_strong_costs.py   (under a minute)
The prices are those of security/margins.md, in gates: SelfTargetMSIS 211.5 and, on ML-DSA-87, 275.0 (the search among its challenges), MSIS 201.5 and 276.1, the pieces of widths (5.19, 1.721) 205.0, the keys on ML-DSA-87 as the rows name them, and 203.8 (201.2 for the strong form) for a stock key of ML-DSA-65. Nothing is priced here.
"""
import json
from itertools import combinations
from math import ceil, comb, e as E, exp, log2
from pathlib import Path

import _rime_earned as RE
from _rime_capped import session

S, ok = json.loads((Path(__file__).resolve().parent/"_rime_earned_rows.json").read_text()), []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
ROWS = ["rated||9|9|sample|44|1.25", "rated||13|13|sample|44|1.25", "rated||17|17|sample|44|1.25", "stock||13|13|sample", "rated||7|10|sample", "rated||11|13|sample", "stock 87|two|13|13|sample", "stock 87|level|17|17|sample",
        "wider|two|17|17|sample", "narrower|two|17|17|sample", "narrower|level|25|25|sample", "narrower|two|13|19|none", "narrower|two|13|19|groups 3", "narrower|two|17|25|groups 5", "narrower|level|17|25|groups 5", "wider|level|17|25|groups 5"]
PRINTED = [3.6, 2.7, 2.6, 2.2, 2.5, 2.4, 4.6, 66.0, 4.5, 5.1, 23.4, 6.4, 4.7, 4.2, 21.5, 42.4]      # bits lost on SelfTargetMSIS with the flip, Table 7 there
MSIS, STRONG = {65: 201.5, 87: 276.1}, 201.2
if __name__ == "__main__":
    print("row: format, T of N | log2 gQ | bits of the factor e (gQ + 1); least for the class | level of SelfTargetMSIS: flagged; answered | answered less 201.2 | log2 gQ up to which the answered form keeps 201.2 | flags of a lone honest signer in a session, at least")
    off, up, keep = 0, {}, {}
    for n, name in enumerate(ROWS, 1):
        r = S[name]; g = r["N"] - r["T"] + 1; eps = RE.smooth(r); x = RE.exact(r, eps=(max(eps[0], -1500), max(eps[1], -60)))
        P, inv = RE.ST[r["fm"]], 1/(x["a"]*(1 - 1/x["R"])) + 2**-14; lam = x["st"] - x["flip"] - P*inv; Q = g*(2**44//r["D"])
        level = lambda f, P=P, inv=inv, lam=lam: (P - f)*(1 - inv) - lam
        off = max(off, abs(x["st"] - PRINTED[n - 1])); up[n] = level(log2(E*(Q + 1))) - STRONG; keep[n] = r, level, (205.0 if name[0] == "r" else r["P"]) - x["mlwe"]
        print("  %d: %d, %d of %d | %.1f | %.1f; %.1f | %.1f; %.1f | %+.1f | %.1f | %.1f" % (n, r["fm"], r["T"], r["N"], log2(Q), log2(E*(Q + 1)), log2(Q + 1), P - x["st"], level(log2(E*(Q + 1))), up[n],
              P - (STRONG + lam)/(1 - inv) - log2(E), r["K"]*r["live"]*exp(-r["lm"])), flush=True)
    check("control: the bits lost with the flip come out as printed, within %.2f" % off, off < .06)
    check("the answered form keeps 201.2 on rows %s and on no other" % ", ".join(str(n) for n in up if up[n] >= 0), [n for n in up if up[n] >= 0] == [7, 9, 10, 11, 12, 13, 14, 15])
    lv = {n: (level(log2(E*((r["N"] - r["T"] + 1)*(2**44//r["D"]) + 1))), m) for n, (r, level, m) in keep.items()}
    check("with no change SelfTargetMSIS binds on rows %s, and MLWE on rows %s" % (", ".join("%d (%.1f against %.1f)" % (n, *lv[n]) for n in (7, 9)), ", ".join("%d (%.1f)" % (n, lv[n][1]) for n in range(10, 16))), all((lv[n][0] < lv[n][1]) == (n < 10) for n in (7, 9, 10, 11, 12, 13, 14, 15)))
    best = lambda Q: max((1 - 1/L)**Q/L for L in range(2, 40*Q))
    check("one chance of a blank for all attempts keeps between 1 / e (Q + 1) and 1 / (Q + 1), and is best at 1 / (Q + 1)", all(1/(E*(Q + 1)) <= (1 - 1/(Q + 1))**Q/(Q + 1) == best(Q) <= 1/(Q + 1) for Q in (1, 2, 5, 20, 300)))
    check("control seen to fail: a chance of one half keeps under 2^-300 at Q = 300", .5**301 < 2.**-300 < 1/(E*301))
    both = lambda *bits: -log2(sum(2.**-x for x in bits))
    check("control: the three terms of a stock key of ML-DSA-65 sum to %.1f" % both(203.8, 211.5, 201.5), abs(both(203.8, 211.5, 201.5) - STRONG) < .05)
    print("a void coin of chance 2^-b at Respond: row | b | level of SelfTargetMSIS; with MLWE; all three terms | kB sent; share more | rounds | attempts; requests for responses | earned over spent | share more within 8.05 rounds, with K chosen again")
    near = 0
    for n, bs in ((1, (99, 4, 6, 8, 9)), (2, (99, 4, 6, 8, 9)), (3, (99, 4, 6, 8, 9)), (5, (99, 4, 6, 8, 9)), (6, (99, 4, 8, 9)), (4, (99, 4, 8, 9)), (7, (99, 16)), (8, (99, 8, 12)), (9, (99, 16)), (10, (99, 16)), (14, (99, 16)), (16, (99, 16))):
        r, level, mlwe = keep[n]; g, T = r["N"] - r["T"] + 1, r["T"]; resp, fixed = 32*RE.F[r["fm"]]["l"]*(20 if g > 1 else 19), 224 + 32*(T - 1)*(g > 1)
        for b in bs:
            s = session(r["live"]*exp(-T*r["lm"]), r["c"]*(1 - 2.**-b)**T, r["K"], r["ask"], r["b"], resp + (g > 1 and b < 99), fixed, 1)
            free = min(x[0] for k in range(1, 2*r["K"] + 9) for a in (1, 2, 4) if a <= k for x in [session(r["live"]*exp(-T*r["lm"]), r["c"]*(1 - 2.**-b)**T, k, a, r["b"], resp + (g > 1 and b < 99), fixed, 1)] if x[1] <= 8.05) if b > 4 else 0
            if b == 99: base, low = s[0], free; near = max(near, abs(s[0]/1e3/r["kB"] - 1)); print("  %d | none | | %.1f | %.1f | %.1f; %.2f | %.2f" % (n, s[0]/1e3, s[1], s[2], s[3], s[2]/s[3]/r["D"]))
            else: print("  %d | %d | %.1f; %.1f; %.1f | %.1f; %.3f | %.1f | %.1f; %.2f | %.2f | %s" % (n, b, level(b), both(mlwe, level(b)), both(mlwe, level(b), MSIS[r["fm"]]), s[0]/1e3, s[0]/base - 1, s[1], s[2], s[3], s[2]/s[3]/r["D"], "%.3f" % (free/low - 1) if free else "-"))
    check("control: with no coin the model gives the bytes of the stored rows, within %.4f" % near, near < .002)
    from scipy.special import log_ndtr
    unfit = lambda r: log2(512*RE.F[r["fm"]]["l"]) + log_ndtr(-2**18*r["T"]**.5/r["s1"])/RE.LN2
    print("a fixed set: log2 of the chance that a response does not fit 19 bits, and the bits that are forced:", "; ".join("row %d: %.1f, %.1f" % (n, unfit(keep[n][0]), min(log2(2**44//keep[n][0]["D"]), -unfit(keep[n][0]) - 3)) for n in (1, 2, 3, 4, 10)))
    print("any set: 2^19 over the deviation of one signer's nonce:", "; ".join("row %d: %.1f" % (n, 2**19*keep[n][0]["T"]**.5/keep[n][0]["s1"]) for n in (5, 6, 12, 13, 14)))
    def cover(n, g):
        """Unions of two parts, of which one part may be longer by one."""
        if n <= g: return [set(range(n))]
        cut = [0] + list(range((g + 1)//2, n, g//2)) + [n]; part = [set(range(a, b)) for a, b in zip(cut, cut[1:])]
        return [a | b for a, b in combinations(part, 2)]
    good = True
    print("sets C* for f corrupt parties: T of N, f | sets that hold C; holder sets that cover the honest parties; that hold each honest pair | bits of the first two, and of the last two together")
    for T, N, fs in ((7, 10, (0, 3, 6)), (13, 19, (0, 6, 12)), (17, 25, (0, 8, 16))):
        for f in fs:
            a, b, c = comb(N - f, T - 1 - f), ceil((N - f)/(N - T + 1)), cover(N - f, N - T + 1); good &= all(len(x) <= N - T + 1 for x in c) and all(any({i, j} <= x for x in c) for i, j in combinations(range(N - f), 2))
            print("  %d of %d, %d | %d; %d; %d | %.1f; %.1f; %.1f" % (T, N, f, a, b, len(c), log2(a), log2(b), log2(b + len(c))))
    check("these unions have at most g members and hold each pair", good)
    sets = lambda r, f: log2(r["T"] - f if r["N"] == r["T"] else ceil((r["N"] - f)/(r["N"] - r["T"] + 1)))      # Lemma S4: bits of the sum over sets, on MLWE and SelfTargetMSIS
    def under(n, x, f):
        """Bits under a stock key of ML-DSA-65 at the factor 2^x and f corrupt parties: the strong form; the answered win alone."""
        r, level, mlwe = keep[n]; two = both(mlwe, level(x)) - sets(r, f)
        return both(203.8, 211.5, 201.5) - both(two, MSIS[r["fm"]]), 203.8 - two
    print("bits under a stock key of ML-DSA-65 at b = 4, 5, 6, 7, 8, 9: row | strong form, f = T - 1 | answered win alone, f = T - 1 | strong form, f = 0; bits of the sum over sets")
    for n in range(1, 7):
        T = keep[n][0]["T"]; print("  %d | %s | %s | %s; %.1f" % (n, *[" ".join("%.2f" % under(n, b, f)[i] for b in range(4, 10)) for f, i in ((T - 1, 0), (T - 1, 1), (0, 0))], sets(keep[n][0], 0)))
    span = lambda f, i: [g(under(n, b, f(keep[n][0]))[i] for n in range(1, 7) for b in range(6, 10)) for g in (min, max)]
    print("  over rows 1 to 6 and b = 6 to 9: %.2f to %.2f | %.2f to %.2f | %.2f to %.2f" % (*span(lambda r: r["T"] - 1, 0), *span(lambda r: r["T"] - 1, 1), *span(lambda r: 0, 0)))
    print("  row 8 at f = 0, b = 8 and 12: %.2f and %.2f; row 11 with no change at f = 6 to 10: %s" % (under(8, 8, 0)[0], under(8, 12, 0)[0], " ".join("%.2f" % under(11, log2(E*(2**44//keep[11][0]["D"] + 1)), f)[0] for f in range(6, 11))))
    def summed(n, x, f, more=0):
        """The strong form again, as a sum of chances over blocks of holders that are laid on the honest parties one by one."""
        r, level, mlwe = keep[n]; blocks = len(range(f, r["N"], r["N"] - r["T"] + 1)) + more
        return log2((blocks*(2.**-mlwe + 2.**-level(x)) + 2.**-MSIS[r["fm"]])/(2.**-203.8 + 2.**-211.5 + 2.**-201.5))
    cases = [(n, b, f) for n in (1, 2, 3, 4, 5, 6, 8, 11) for b in (4, 9, 12) for f in range(keep[n][0]["T"])]
    check("a sum of chances over blocks of holders gives the same bits in %d cases; control seen to fail: one block more" % len(cases), all(abs(under(*c)[0] - summed(*c)) < 1e-9 < abs(under(*c)[0] - summed(*c, 1)) for c in cases))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
