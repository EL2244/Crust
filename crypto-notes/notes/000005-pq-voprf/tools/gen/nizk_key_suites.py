#!/usr/bin/env python3
"""Writes lean/Sylvanite/{Spec,Spec/Lemmas}/Math/Nizk/KeySuites.lean from params/suites.json."""
from put import J, put
out = ["""theorem coeff_ofList {d : ℕ} [NeZero d] (a : List ℤ) (i : Fin d) :
    Neg.coeff (Neg.ofList d a) i = a.getD i 0 := congrFun (Neg.coeff_ofCoeff _) i
"""]
for s in J["suites"]:
    n, p, N = s["name"], s["pk"], s["deg"]
    k, d = p["k"], p["k"] + p["ell"]
    dq = 2 * d + k - 1
    pD, pk = s["psi"][str(2 ** p["log_d"])], s["psi"][str(k)]
    args = (f'{p["log_d"]} {k.bit_length() - 1} {p["ell"]} {p["eta"]} {p["rho"]} {(dq - d + k - 1) // k} '
            f'{dq} {p["grind"]} {s["qb"]}\n    ({pD} : ℕ) ({pk} : ℕ)')
    out.append(f"""noncomputable def keyLayout_{n} : KeyLayout {n} where
  C := Math.PkCert.Suites.{n.lower()}
  ψ := ({s["psi"][str(N)]} : ℕ)
  hψ := primitive_of_root {N.bit_length() - 1} (by decide +kernel) rfl (zmod_root (by decide +kernel))
  k := {k}
  k_pos := by decide +kernel
  J := {p["jg"]}
  T2 := {p["tg2"]}
  zb := {p["zbg"]}

noncomputable def keyCfg_{n} : KeyCfg {n} :=
  keyLayout_{n}.cfg {args}

set_option maxRecDepth 4000 in
theorem keyFits_{n} : Math.PkCert.Suites.{n.lower()}.Fits {n} :=
  Math.PkCert.Suites.{n.lower()}_fits _ rfl rfl rfl (coeff_ofList _)

theorem keyCfg_{n}_ok : keyCfg_{n}.Ok {s["lam"]} {p["a"]} :=
  keyLayout_{n}.cfg_ok keyFits_{n} (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) numB_{n} Math.Projection.sound_{n}_guard (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
""")
put("\n".join(out), ("Spec/Lemmas/Math/Nizk/KeySuites", r"\w+_ok"), "Spec/Math/Nizk/KeySuites")
