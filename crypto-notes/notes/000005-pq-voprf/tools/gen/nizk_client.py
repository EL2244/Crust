#!/usr/bin/env python3
"""Writes lean/Sylvanite/{Spec,Spec/Lemmas,Proof}/Math/Nizk/ClientSuites.lean from params/suites.json.
Run after suites.py, jl_cells.py and nizk_numbers.py."""
from put import J, put
out = []
for s in J["suites"]:
    n, c, q, e, b = s["name"], s["client"], int(s["q"]), s["e"], s["beta"]
    g, tau, j0, j1 = s["cts"], s["tau"], s["j1"], s["j2"]
    c0 = g * (2 * s["n"] + (3 * tau - 1) * s["m"]) * s["deg"]
    words = max(256 * (c["eta"] * (c["rows"] + 2 * e) + e * (j0 + j1) + e + c["ell"]) + 1,
                j0 // 4 * (c0 // 8), j1 // 4 * (g * s["m"] * s["deg"] // 8))
    zk = max(z for z in range(256)
             if 2 ** (z + 1) * 4 * c["mu"] <= q ** e and 2 ** (z + 1) * c["mu"] * e <= 2 ** 256)
    out.append(f"""instance irr_{n} : Fact (Irreducible (X ^ {e} - C ({b} : ZMod {n}.q))) :=
  ⟨@irreducible_of_pow {q} {e} {n}.primeq {b} (by norm_num) (by norm_num) (by decide)
    (by reduce_mod_char; decide)⟩

noncomputable instance fin_{n} : Fintype (Kx {e} ({b} : ZMod {n}.q)) :=
  Module.fintypeOfFintype (Kx.basis ..)

noncomputable def cl_{n} : ClientCfg {n} (Kx {e} ({b} : ZMod {n}.q)) where
  logN := {c['log_d']}
  μ := {c['mu']}
  k := {c['k']}
  nr := {c['rows']}
  l := {c['ell']}
  η := {c['eta']}
  g := {c['grind']}
  e := {e}
  J₀ := {j0}
  J₁ := {j1}
  T₀ := {s['t1_sq']}
  T₁ := {s['t2_sq']}
  zb₀ := {s['zb1']}
  zb₁ := {s['zb2']}
  bits := {s['qb']}
  B := {-(-words // 17)}
  basis := Kx.basis ..
  ψ := ({s['psi'][str(2 ** c['log_d'])]} : ℕ)
  fits := by decide +kernel

theorem cl_{n}_ok : cl_{n}.Ok :=
  .of_num numA_{n} rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cl_{n}_norms : cl_{n}.Norms {s['lam']} :=
  ⟨⟨_, sound_{n}_xi, by decide +kernel⟩, ⟨_, sound_{n}_w, by decide +kernel⟩⟩

theorem cl_{n}_extracts (H : Hashes {n}) :
    (cl_{n}.sys H).Extracts (fun st K w => w.Short K st.h st.ct) cl_{n}.extFirst
      fun T => T * ((2 : ℝ≥0∞) ^ {s['lam']})⁻¹ + 3 * T ^ 2 / 2 ^ {64 * J["digest_words"]} :=
  cl_{n}_ok.extracts_first_num cl_{n}_norms numA_{n}

theorem cl_{n}_zk (H : Hashes {n}) : (cl_{n}_ok.sim (H := H)).ZK (fun _ _ _ => True) cl_{n}.cp
    fun T => ((2 : ℝ≥0∞) ^ {zk})⁻¹ + (4 * T + 3 : ℕ) / 2 ^ {64 * J["digest_words"]} :=
  cl_{n}_ok.zk_num numA_{n}
""")
put("\n".join(out), ("Spec/Lemmas/Math/Nizk/ClientSuites", r"\w+_(ok|norms)"), ("Proof/Math/Nizk/ClientSuites", r"\w+_(extracts|zk)"), "Spec/Math/Nizk/ClientSuites")
