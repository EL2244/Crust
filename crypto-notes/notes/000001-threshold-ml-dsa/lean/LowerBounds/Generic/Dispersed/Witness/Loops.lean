import LowerBounds.Generic.Dispersed.Witness.Rows
import LowerBounds.Generic.Dispersed.Proof.Standard
import Fips204.Witness.Main
/-! # Witnesses for the premises on the signer's loops: they can end, and they can pass their bound -/
noncomputable section
namespace LowerBounds.Generic.Dispersed.Witness
open Classical Finset Function Common LowerBounds.Exact

/-- **Witness.** With no pass allowed the signer gives nothing, so the last premise of `FailsRefused` can be met. -/
theorem none_at_zero (X : Fips204.Xof) (b : Fips204.Bound) (hb : b.tries = 0) (sk c mu) : (standard X b).signMu sk c mu = none := by
  simp only [standard, Fips204.signMu, hb, Fips204.attempts]
  cases Fips204.expandA Fips204.ml65 X b (Fips204.skDecode Fips204.ml65 sk).rho <;> rfl

set_option maxRecDepth 8000 in
theorem keygen_law (X : Fips204.Xof) (b : Fips204.Bound) : LowerBounds.Exact.law (standard X b).Γ.keygen = (unif (Fin 32 → Fin 256)).map fun xi =>
      let p := (Fips204.keyGenInternal Fips204.ml65 X b (List.ofFn xi)).getD ([], [])
      (((p.1, Vector.replicate 6 (Vector.replicate 256 0)), p.2) : (Bytes × Vector Fips204.R 6) × Bytes) := law_draw _ _
/-- **Witness.** At the real hashes and the least bounds, with `rnd = 0` from the keyed function, some key within the bounds
signs some message in the format, so the premises of `SignsValid` on key and loops can be met. -/
theorem valid_met (named B' token stream noise hash) :
    let ρ := values Fips204.real .least named B' (fun _ _ => 0) token stream noise hash
    ∃ k ∈ (LowerBounds.Exact.law (standard Fips204.real .least).Γ.keygen).support, k.1.1 ≠ [] ∧ ∃ msg, ρ.formed msg ∧ ∀ key, ∃ σ,
      ρ.sigAt (k.2, key) ((standard Fips204.real .least).rep k.1 msg) = some σ := by
  intro ρ
  obtain ⟨pk, sk, s, hk, hs, -, hv⟩ := Fips204.Witness.signs_published.2.1
  let xi : Fin 32 → Fin 256 := fun _ => 42
  have hxi : List.ofFn xi = Fips204.Witness.sign65.seed := by decide +kernel
  have hk' : Fips204.keyGenInternal Fips204.ml65 Fips204.real .least (List.ofFn xi) = some (pk, sk) := by rw [hxi]; exact hk
  have hne : pk ≠ [] := by
    rintro rfl
    simp [Fips204.verify, Fips204.verifyInternal, empty_key] at hv
  have e := keygen_law Fips204.real .least
  have htr := keygen_tr Fips204.real .least (List.ofFn xi)
  simp only [hk', Option.getD_some, if_neg hne] at htr
  refine ⟨((pk, Vector.replicate 6 (Vector.replicate 256 0)), sk), ?_, hne,
    Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ([] : Bytes).length 1 ++ [] ++ Fips204.Witness.sign65.msg,
    ⟨[], _, by simp, rfl⟩, fun key => ⟨s, ?_⟩⟩
  · rw [e]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨xi, PMF.mem_support_uniformOfFintype _, congrArg (fun o : Option (Bytes × Bytes) => ((((o.getD ([], [])).1, Vector.replicate 6 (Vector.replicate 256 0)), (o.getD ([], [])).2) : (Bytes × Vector Fips204.R 6) × Bytes)) hk'⟩
  · have z : (List.ofFn fun _ : Fin 32 => naming 0) = List.replicate 32 0 := by rw [naming_zero]; rfl
    show Fips204.signMu Fips204.ml65 Fips204.real .least sk _ (List.ofFn fun _ : Fin 32 => naming 0) = some s
    rw [z]
    simp only [Fips204.sign, Fips204.signInternal, htr, List.length_nil, if_neg (by decide : ¬ 0 > 255)] at hs
    simp only [standard, if_neg hne, List.length_nil]
    generalize Fips204.signMu _ _ _ _ _ _ = r at hs ⊢
    cases r <;> simp_all

end LowerBounds.Generic.Dispersed.Witness
