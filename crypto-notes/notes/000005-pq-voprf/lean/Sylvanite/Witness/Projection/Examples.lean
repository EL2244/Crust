import Sylvanite.Spec.Lemmas.Math.Projection.Certs
import Sylvanite.Proof.Math.Projection.Main
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Projection.Check
/-! The hypotheses of the projection lemma can be met, and its event can happen. -/

namespace Sylvanite.Math.Projection

/-- One coordinate of size `B = q / 3`, zero mask, 320 rows. -/
example : prob (fun ρ : Fin 320 → Fin 1 → Bool × Bool => ∃ z : Fin 320 → ℤ,
    (∀ i, (z i : ZMod 3001) = project (fun b => (b.1.toNat : ℤ) - b.2.toNat) ρ (fun _ => 1000) 0 i) ∧
      ∑ i, z i ^ 2 ≤ (22560000 : ℕ)) ≤ ((2 : ℝ) ^ 202)⁻¹ :=
  masked_projection (B2 := 1000000) isBin1_bits (by simpa using valid_320_202_c3) (by norm_num)
    (by norm_num) (by norm_num) _ (by decide +kernel) 0

/-- The zero matrix lies in that event. -/
example : ∃ z : Fin 320 → ℤ, (∀ i, (z i : ZMod 3001) =
    project (fun b : Bool × Bool => (b.1.toNat : ℤ) - b.2.toNat) (fun _ (_ : Fin 1) => (false, false))
      (fun _ => 1000) 0 i) ∧ ∑ i, z i ^ 2 ≤ (22560000 : ℕ) :=
  ⟨0, fun i => by simp [project], by simp⟩

end Sylvanite.Math.Projection
