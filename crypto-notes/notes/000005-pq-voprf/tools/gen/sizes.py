#!/usr/bin/env python3
"""Writes lean/Sylvanite/{Spec,Proof}/Math/Numbers/Sizes.lean from params/suites.json."""
from put import J, put
spread = lambda h, l: sorted(int(format(i, "0%db" % h)[::-1], 2) for i in range(l))
o = """"""
for s in J["suites"]:
    x, z = s["name"], s["sizes"]
    v = [z[k] for k in "pk pi_pk_mean pi_pk_max ct proof_mean proof_max request_mean request_max response".split()] + [2 + z["pk"] + z["pi_pk_max"]]
    o += f"""
def size_{x} : SizeRow := ⟨{", ".join(map(str, v))}⟩

set_option maxRecDepth 4000 in
theorem {x}_sizes : HasSizes consts_{x} cl_{x} keyCfg_{x} size_{x} :=
  hasSizes {x}_fits {x}_proofFits {spread(s["client"]["log_d"], s["client"]["ell"])}
    {spread(s["pk"]["log_d"], s["pk"]["ell"])}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
o += "\n/-- The proved numbers, for tools/consts/check.py. -/\ndef sizesText : List (String × List (String × ℕ)) :=\n  [" + ", ".join(f'("{s["name"]}", size_{s["name"]}.text)' for s in J["suites"]) + "]\n"
put(o, ("Spec/Math/Numbers/Sizes", r"size_"), "Proof/Math/Numbers/Sizes")
