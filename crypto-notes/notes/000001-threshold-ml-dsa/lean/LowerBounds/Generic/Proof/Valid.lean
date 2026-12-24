import LowerBounds.Generic.Proof.Decode
import LowerBounds.Generic.Proof.Signer
import Fips204.Main
/-! # The decoded output verifies -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact

theorem keys_from_seed (X : Fips204.Xof) (b : Fips204.Bound) (k) (hk : k ∈ (law (standard X b).Γ.keygen).support) :
    (k.1.1 = [] ∧ k.2 = []) ∨ ∃ xi, Fips204.keyGen Fips204.ml65 X b xi = some (k.1.1, k.2) := by
  have e : law (standard X b).Γ.keygen = (unif (Fin 32 → Fin 256)).map fun xi =>
      let p := (Fips204.keyGenInternal Fips204.ml65 X b (List.ofFn xi)).getD ([], [])
      (((p.1, Vector.replicate 6 (Vector.replicate 256 0)), p.2) : (Bytes × Vector Fips204.R 6) × Bytes) :=
    law_draw _ _
  rw [e] at hk
  obtain ⟨xi, -, hx⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
  subst hx
  cases h : Fips204.keyGenInternal Fips204.ml65 X b (List.ofFn xi) with
  | none => left; exact ⟨rfl, rfl⟩
  | some p => right; exact ⟨List.ofFn xi, h⟩

theorem signsValid_holds : SignsValid := by
  intro X b K ρ E B' decode hdec hp hN hT hM hc pub dk hE k hk hne key ct hct sh hsh A hA msg p hp' s hs
  rw [signs_holds _ K ρ E B' hp hN hT hM k.1 pub dk (k.2, key) ct (hc pub dk hE k hk key ct hct) sh hsh A hA msg p hp'] at hs
  rw [circuit, hdec] at hs
  rcases keys_from_seed X b k hk with ⟨h1, -⟩ | ⟨xi, h⟩
  · exact absurd h1 hne
  · have hC := Fips204.Main.correct Fips204.ml65 (Or.inr (Or.inl rfl)) X b k.1.1 k.2
    obtain ⟨-, hl, hP⟩ := hC.1 xi h
    have := (hC.2 hl hP ((standard X b).rep k.1 msg) (List.ofFn (ρ.prf key ((standard X b).rep k.1 msg))) [] [] s).1 hs
    simpa [Fips204.verifyInternal, standard, hne] using this

end LowerBounds.Generic
