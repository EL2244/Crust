import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Proof.IdealKeygen.GammaCut
import Common.Tools.GaussTail
import Common.Tools.GaussVec
/-! # The ideal draw of Γ lies within 50 of its centre, but for a chance under 2 ^ (-144) -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Real
open Graupel.Keygen.Whole (Public Place ideal)
open Graupel.IdealKeygen.Cut (round28 off above)
open scoped ENNReal

theorem one_entry (a : ℝ) : mean (round28 a) (fun z => .ofReal (exp (3 / 32 * ((z : ℝ) - a) ^ 2))) ≤ .ofReal (exp 0.75) := by
  have := above (f := fun t => exp (3 / 32 * t ^ 2)) (m := 1 / 32) (c := 1) (G := 0) (t₀ := 0) a (by norm_num) (by norm_num) zero_le_one
    fun t _ => le_of_eq (by rw [Common.Gauss.rho, ← exp_add, one_mul]; congr 1; ring)
  refine le_trans (le_of_eq (mean_map (round28 a) (fun z : ℤ => (z : ℝ) - a) fun t => .ofReal (exp (3 / 32 * t ^ 2))).symm)
    (this.trans (ENNReal.ofReal_le_ofReal ?_))
  have d : Graupel.Proof.Gamma.dev (1 / 32) = 4 := by
    rw [Graupel.Proof.Gamma.dev, show (1 / (2 * (1 / 32)) : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have e := quadratic_le_exp_of_nonneg (x := 0.75) (by norm_num)
  rw [d]; norm_num at e ⊢; linarith
theorem all_entries (a : Fin 128 → ℝ) :
    mean (each 128 fun k => round28 (a k)) (fun z => ind (¬ ∑ k, ((z k : ℝ) - a k) ^ 2 ≤ 50 ^ 2)) ≤ .ofReal (2 ^ (-144 : ℝ)) := by
  refine (mean_ind_mono _ fun z _ e => (not_le.1 e).le).trans ((Common.Gauss.chernoff _ (fun z : Fin 128 → ℤ => ∑ k, ((z k : ℝ) - a k) ^ 2)
    (l := 3 / 32) (K := 128 * 0.75) (by norm_num) ?_).trans (ENNReal.ofReal_le_ofReal ?_))
  · have e (z : Fin 128 → ℤ) : ENNReal.ofReal (exp (3 / 32 * ∑ k, ((z k : ℝ) - a k) ^ 2)) =
        ∏ k, .ofReal (exp (3 / 32 * ((z k : ℝ) - a k) ^ 2)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, mul_sum]
    simp only [e]
    rw [Common.Gauss.mean_each_prod _ fun k (z : ℤ) => .ofReal (exp (3 / 32 * ((z : ℝ) - a k) ^ 2))]
    refine (prod_le_pow_card _ _ _ fun k _ => one_entry (a k)).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; rfl
  · rw [rpow_def_of_pos two_pos, exp_le_exp]
    have := log_two_lt_d9
    norm_num; linarith
theorem tight_rare (P : Public) (x : Place → ℤ) : mean (ideal P x) (fun I => ind (¬ Tight I x)) ≤ .ofReal (2 ^ (-144 : ℝ)) := by
  simp only [ideal, mean_bind', mean_pure', Tight, mean_const]
  exact mean_le _ fun p _ => all_entries _
end Graupel.Adaptive.Keygen
