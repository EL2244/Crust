import Refine.Serac.Proof.Honest.Parts
/-! # Lagrange weights rebuild a polynomial of low degree -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Refine.SeedEngine Finset Polynomial

theorem weight_field {R : Type} [Field R] (x : ℕ → R) (z : R) (O j : ℕ) :
    weight x z O j = ∏ l ∈ (members O).erase j, (z - x l) * (x j - x l)⁻¹ := by
  simp only [weight, Ring.inverse_eq_inv']

theorem rebuilt_holds' : Rebuilt := by
  intro R _ x O F z inj deg
  have hd : F.degree < (members O).card :=
    (degree_le_natDegree).trans_lt (by exact_mod_cast deg)
  conv_rhs => rw [Lagrange.eq_interpolate inj hd]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun j hj => ?_
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod, weight_field, mul_comm]
  congr 1
  refine prod_congr rfl fun l hl => ?_
  simp [Lagrange.basisDivisor, mul_comm]

end Refine.Serac.Proof.Honest
