#!/usr/bin/env python3
"""Writes lean/Sylvanite/Spec/Lemmas/Math/Nizk/Numbers.lean from params/suites.json."""
from put import J, put
out = []
def thm(name, kind, args):
    out.append(f"theorem {name} : {kind} {' '.join(map(str, args))} := by\n"
               "  constructor\n  · constructor <;> decide +kernel\n  all_goals decide +kernel\n")
def core(s, c):
    return [s["q"], s["qb"], c["log_d"], s["psi"][str(2 ** c["log_d"])], c["k"], c["rows"], c["ell"],
            c["eta"], c["grind"], c["a"], s["lam"]]
suites = J["suites"]
for s in suites:
    c, p, q, e = s["client"], s["pk"], int(s["q"]), s["e"]
    zk = max(z for z in range(256)
             if 2 ** (z + 1) * 4 * c["mu"] <= q ** e and 2 ** (z + 1) * c["mu"] * e <= 2 ** 256)
    thm(f"numA_{s['name']}", "NumA", core(s, c) + [e, c["mu"], zk])
    k, d = p["k"], p["k"] + p["ell"]
    dq = 2 * d + k - 1
    thm(f"numB_{s['name']}", "NumB",
        core(s, p) + [k.bit_length() - 1, s["psi"][str(k)], p["rho"], (dq - d + k - 1) // k, dq])
put("\n".join(out), "Spec/Lemmas/Math/Nizk/Numbers")
