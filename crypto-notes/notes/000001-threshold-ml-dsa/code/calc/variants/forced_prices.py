"""The rows of Rime with forced draws: parameters of row A (proofs/rime-forced.md, Table 1), printed beside three further rows B to D and, for each row, the model's a, R, Gamma_0, bits lost and key terms, which the checks below also test.

Run: python3 forced_prices.py   (about a minute; _forced_search.py searches the rows of _forced_rows.json again)
A row covers 2^44 attempts of each party on ML-DSA-87's verifier and the narrower key.
"""
import json
import sys
from math import exp, log, log2, sqrt
from pathlib import Path

import numpy as np

import _forced_rime as FR
from _forced_rime import RE

S, checks = json.loads((Path(__file__).resolve().parent/"_forced_rows.json").read_text()), []
for r in S.values(): r.update(at=tuple(r["at"]), found=r["lm"], lm=log(np.ceil(1024*exp(r["lm"] + 2e-4))/1024))      # M is a multiple of 2^-10, with room for the rounded rest
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
nb = lambda r: 7*r["m"]
if __name__ == "__main__":
    ex = {n: FR.exact(S[n], orders=[(S[n]["a"], S[n]["R"])]) for n in "ABCD"}
    print("row | T of N, h | sqrt V_1; V_W; V_A; V_B | L, L', L'', m; L_0 | G | 1,024 M | K | mean nu; nu_1; nu_Z | chi nu^2, Omega_0 | l_c | a; R; log2 Gamma_0/a | bits lost: MLWE; ST | log2 key terms, eps_1, eps_n; clipped mass | e_L; log2 of the factor on eps_2 | bytes of an attempt | passes, live")
    for n, e in ex.items():
        r = S[n]; T = r["T"]; long2 = (1792 - nb(r))*log2(1 + r["grid"][0]/FR.CELL) + 256*log2(1 + r["grid"][3]/FR.CELL)
        print("  %s | %d of %d, %d | %.0f; %.0f; %.0f; %.0f | %d, %d, %d, %d; %d | %d | %d | %d | %.4f; %.4f; %.4f | %d, %.1f | %d | %d; %d; %.1f | %.2f; %.1f | %.1f, %.0f, %.0f; %.1e | %.4f; %.2f | %.0f | %.3f, %.3f" % (
            n, T, r["N"], r["h"], *[r[x]/sqrt(T) for x in ("s1", "sr", "sa", "sb")], *r["grid"][:3], r["m"], r["grid"][3], r["G"], round(1024*exp(r["lm"])), r["K"], r["nu"], FR.nu_one(r), e["nuz"], r["chi"], r["om"], r["lu"],
            e["a"], e["R"], e["g0"], e["mlwe"], e["st"], e["key"], *RE.smooth(r), e["clip"], FR.long_cell(r), long2, r["b"], r["c"], r["live"]), flush=True)
    over = max(e["mlwe"] - S[n]["L"] for n, e in ex.items())
    check("by the formulas each row loses at least %.2f bit less than it aims at, with key terms under 2^-124, an even L', V_W over V_A and a clipped mass under 2^-16" % -over, over < 0 and all(S[n]["sr"] > S[n]["sa"] for n in ex) and all(e["key"] < -124 and e["clip"] < 2**-16 and S[n]["grid"][1] % 2 == 0 for n, e in ex.items()))
    adm = {n: RE.admitted(dict(S[n]))[0] for n in "ABCD"}; check("fresh pairs are admitted within 0.02 of the aim: " + ", ".join("%.3f" % v for v in adm.values()), all(abs(v - S[n]["admit"]) < .02 for n, v in adm.items()))
    check("control seen to fail: with a response for each attempt row A loses %.1f bits" % FR.exact(S["A"], D=1)["mlwe"], FR.exact(S["A"], D=1)["mlwe"] > 3)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
