import Ml87.Glaze.Steps.Proof.KeyCheck
-- A copy of `Glaze.Witness.KeyCheck`, cut to what is used here, with no constant changed.
/-! # Glaze: constant polynomials, as tools for witnesses -/
noncomputable section
namespace Glaze.Witness
open Finset Real Glaze Glaze.Proof Matrix
open scoped ComplexConjugate

/-- The constant polynomial. -/
def const (t : ℝ) : Elt := fun k => if k = 0 then t else 0

lemma value_const (t : ℝ) (j : Fin 256) : value (const t) j = t := by
  unfold value const
  rw [Finset.sum_eq_single 0] <;> simp +contextual

lemma sd_const (t : ℝ) : sd (fun _ => t) = 0 := by
  simp [sd, avg]

lemma selfAdjoint_const (t : ℝ) : SelfAdjoint (const t) := fun m hm => by simp [const, hm]

end Glaze.Witness
