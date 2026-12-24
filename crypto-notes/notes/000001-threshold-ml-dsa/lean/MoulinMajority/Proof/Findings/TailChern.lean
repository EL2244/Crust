import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
open Moulin
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof

abbrev cv (a : Fp) : ℝ := (a.valMinAbs : ℝ)

theorem pm_odd : ∀ a : Fp, 2 * a.val ≠ P := by
  intro a h
  have : P % 2 = 1 := by norm_num
  omega

theorem cv_neg (a : Fp) : cv (-a) = -cv a := by
  simp only [cv, ZMod.valMinAbs_neg_of_ne_half (pm_odd a), Int.cast_neg]

theorem abs_cv_le (a : Fp) : |cv a| ≤ P / 2 := by
  have h := ZMod.natAbs_valMinAbs_le a
  have h' : (a.valMinAbs.natAbs : ℝ) ≤ ((P / 2 : ℕ) : ℝ) := by exact_mod_cast h
  have h2 : ((P / 2 : ℕ) : ℝ) ≤ (P : ℝ) / 2 := Nat.cast_div_le
  have e : |cv a| = ((a.valMinAbs.natAbs : ℕ) : ℝ) := by rw [cv, Nat.cast_natAbs, Int.cast_abs]
  rw [e]
  linarith

theorem card_fp : Fintype.card Fp = P := ZMod.card P

theorem sum_exp_cosh (l : ℝ) : ∑ a : Fp, Real.exp (l * cv a) = ∑ a : Fp, Real.cosh (l * cv a) := by
  have hneg : ∑ a : Fp, Real.exp (l * cv a) = ∑ a : Fp, Real.exp (-(l * cv a)) := by
    rw [← Equiv.sum_comp (Equiv.neg Fp) (fun a => Real.exp (l * cv a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [cv_neg]
  have : ∑ a : Fp, Real.cosh (l * cv a) = (∑ a : Fp, Real.exp (l * cv a) + ∑ a : Fp, Real.exp (-(l * cv a))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.cosh_eq]
  rw [this, ← hneg]; ring

theorem mgf_weak (l : ℝ) : ∑ a : Fp, Real.exp (l * cv a) ≤ P * Real.exp ((1 / 8) * l ^ 2 * P ^ 2) := by
  rw [sum_exp_cosh]
  have each (a : Fp) : Real.cosh (l * cv a) ≤ Real.exp ((1 / 8) * l ^ 2 * P ^ 2) := by
    have hc : Real.cosh (l * cv a) ≤ Real.cosh (l * (P / 2)) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul]
      have : |(P : ℝ) / 2| = P / 2 := abs_of_nonneg (by positivity)
      rw [this]
      exact mul_le_mul_of_nonneg_left (abs_cv_le a) (abs_nonneg l)
    refine hc.trans ((Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_))
    congr 1; ring
  calc ∑ a : Fp, Real.cosh (l * cv a) ≤ ∑ _a : Fp, Real.exp ((1 / 8) * l ^ 2 * P ^ 2) := Finset.sum_le_sum fun a _ => each a
    _ = P * Real.exp ((1 / 8) * l ^ 2 * P ^ 2) := by rw [Finset.sum_const, Finset.card_univ, card_fp, nsmul_eq_mul]

end MoulinMajority.Find
