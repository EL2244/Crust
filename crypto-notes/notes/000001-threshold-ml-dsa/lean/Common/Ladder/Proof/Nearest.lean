import Common.Ladder.Proof.Deconvolve
import Common.Tools.Renyi
/-! # No sum with a uniform value is nearer than the quotient's -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal

theorem sum_classMass (m : ℕ) [NeZero m] (ν : PMF ℤ) (c : ℤ) : ∑ j : Fin m, classMass m ν (c - j.val) = 1 := by
  rw [← ν.tsum_coe, ← (Equiv.subLeft c).tsum_eq ν, tsum_class m]
  refine sum_congr rfl fun j _ => ?_
  rw [classMass, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun k => by congr 1; simp only [Equiv.neg_apply, Equiv.subLeft_apply]; ring
theorem classMass_conv (lo : ℤ) (w : ℕ) (ν : PMF ℤ) (x : ℤ) :
    classMass (w + 1) (conv (interval lo w) ν) x = 1 / (w + 1 : ℕ) := by
  simp only [classMass, conv_interval_apply, ENNReal.tsum_mul_left]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have := sum_classMass (w + 1) ν (x - lo)
  simp only [classMass] at this
  refine Eq.trans ?_ ((congrArg (((w + 1 : ℕ) : ℝ≥0∞)⁻¹ * ·) this).trans (by rw [mul_one, one_div]))
  congr 1
  exact sum_congr rfl fun j _ => tsum_congr fun k => by congr 1; ring
theorem map_class (m : ℕ) [NeZero m] (p : PMF ℤ) (r : Fin m) :
    p.map (fun x => (Int.divModEquiv m x).2) r = classMass m p r.val := by
  rw [PMF.map_apply, ← (Int.divModEquiv m).symm.tsum_eq, ENNReal.tsum_prod', classMass]
  refine tsum_congr fun k => ?_
  simp only [Equiv.apply_symm_apply]
  rw [tsum_eq_single r fun s hs => if_neg (Ne.symm hs), if_pos rfl, Int.divModEquiv_symm_apply]
  congr 1; ring
theorem nearest : Nearest := fun η p ν => by
  refine ⟨classMass_conv _ _ ν, fun α hα => le_trans (le_of_eq ?_) (renyi_map hα _ _ fun x => (Int.divModEquiv (2 * η + 1) x).2)⟩
  rw [renyi, tsum_fintype, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  have m0 : ((2 * η + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have mt := ENNReal.natCast_ne_top (2 * η + 1)
  rw [map_class, map_class, classMass_conv, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), one_div, ENNReal.inv_rpow,
    div_eq_mul_inv, inv_inv, ENNReal.rpow_sub _ _ m0 mt, ENNReal.rpow_one, div_eq_mul_inv]
  ring
end Common.Ladder
