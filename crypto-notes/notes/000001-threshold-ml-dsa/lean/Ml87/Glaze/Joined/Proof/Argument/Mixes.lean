import Ml87.Glaze.Joined.Proof.Argument.Gaps
-- A copy of `Glaze.Joined.Proof.Argument.Mixes` at the constants of ML-DSA-87.
/-! # The random combinations of the laws -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal

theorem mixes : Mixes := by
  intro Γ κ s col bad
  obtain ⟨l, ne⟩ := not_forall.1 bad
  have imp (j γ q) (z : gap Γ s col γ j q = 0) :
      ∑ l, γ l * MvPolynomial.eval (held col + offset s) (laws Γ s l) = -overΩ (maskOf X (fun g => poly (col g)) j) := by
    have := congrArg overΩ z
    rw [gap, overΩ_sub, overΩ_sub, overΩ_whole, overΩ_zero, overΩ_spread (mixed_columnwise Γ s γ) (rows_eval col s), eval_mixed] at this
    linear_combination -this
  refine (mean_ind_mono _ fun γ _ h j => (h j).elim fun _ h => imp j (γ j) _ h).trans
    ((all_places (fun j (γ : Mix κ) => ∑ l, γ l * MvPolynomial.eval (held col + offset s) (laws Γ s l) = -overΩ (maskOf X (fun g => poly (col g)) j))
      fun j => one_equation (fun l => MvPolynomial.eval (held col + offset s) (laws Γ s l)) ne _).trans ?_)
  have := power_le (a := 1) (n := 5) (k := 219) (by decide +kernel)
  rwa [Nat.cast_one, one_div] at this

end Glaze.Game.Joined.Argument
