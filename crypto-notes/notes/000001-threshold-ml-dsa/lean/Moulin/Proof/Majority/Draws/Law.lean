import Common.Laws
import Moulin.Proof.Engine.BaseEachLaw
import Moulin.Proof.Engine.EndCountBuilt
import Moulin.Proof.Majority.Claim
import MoulinMajority.Model.CheckField
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinMajority.Check
open Classical Finset
open scoped ENNReal

def factor : ℝ≥0∞ := .ofReal (Real.exp (2 ^ (-89.29 : ℝ)))
theorem one_le_factor : 1 ≤ factor := ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
theorem factor_pow (R : ℕ) : factor ^ R = .ofReal (ratio R) := by
  rw [factor, ratio, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]

theorem price_loose : 1301 * (13 * (2 : ℝ) ^ (-104.04 : ℝ) + 12 * 2 ^ (-104.61 : ℝ)) ≤ 2 ^ (-89.29 : ℝ) := by
  have e2 : (2 : ℝ) ^ (-104.04 : ℝ) = 2 ^ (-104 : ℝ) * 2 ^ (((-1 : ℤ) : ℝ) / (25 : ℕ)) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have e3 : (2 : ℝ) ^ (-104.61 : ℝ) = 2 ^ (-104 : ℝ) * 2 ^ (((-61 : ℤ) : ℝ) / (100 : ℕ)) := by
    rw [← Real.rpow_add two_pos]; norm_num
  have e4 : (2 : ℝ) ^ (-89.29 : ℝ) = 2 ^ (-104 : ℝ) * (2 ^ (14 : ℝ) * 2 ^ (((71 : ℤ) : ℝ) / (100 : ℕ))) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; norm_num
  have b2 : (2 : ℝ) ^ (((-1 : ℤ) : ℝ) / (25 : ℕ)) ≤ 0.97266 := End.two_rpow_le (by norm_num) (by norm_num) (by norm_num)
  have b3 : (2 : ℝ) ^ (((-61 : ℤ) : ℝ) / (100 : ℕ)) ≤ 0.6552 := End.two_rpow_le (by norm_num) (by norm_num) (by norm_num)
  have b4 : (1.63 : ℝ) ≤ 2 ^ (((71 : ℤ) : ℝ) / (100 : ℕ)) := End.le_two_rpow (by norm_num) (by norm_num) (by norm_num)
  have b5 : (2 : ℝ) ^ (14 : ℝ) = 16384 := by norm_num
  have hp : (0 : ℝ) < 2 ^ (-104 : ℝ) := by positivity
  rw [e2, e3, e4, b5]
  have : 1301 * (13 * (2 : ℝ) ^ (((-1 : ℤ) : ℝ) / (25 : ℕ)) + 12 * 2 ^ (((-61 : ℤ) : ℝ) / (100 : ℕ))) ≤
      16384 * 2 ^ (((71 : ℤ) : ℝ) / (100 : ℕ)) := by linarith
  nlinarith

theorem wide_near (z : ℤ) : Dist.pmf false (.wide 13 0) z ≤
    .ofReal (Real.exp (13 * (2 : ℝ) ^ (-104.04 : ℝ) + 12 * 2 ^ (-104.61 : ℝ))) * Dist.pmf true (.wide 13 0) z := by
  have e := End.price_wide (i := 13) (last := 0) ⟨by norm_num, Nat.zero_le _⟩
  have h := End.built_near (.wide 13 0) (by rw [e]; exact ENNReal.ofReal_ne_top) z
  rw [e, End.weights_length, ENNReal.toReal_ofReal (by norm_num; positivity)] at h
  norm_num at h ⊢
  exact h

theorem wides_near (z : Low → ℤ) : each 1301 (fun _ => Dist.pmf false (.wide 13 0)) z ≤
    factor * each 1301 (fun _ => Dist.pmf true (.wide 13 0)) z := by
  rw [Base.each_apply, Base.each_apply]
  refine (prod_le_prod' fun i _ => wide_near (z i)).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by exact_mod_cast price_loose))) le_rfl

theorem mean_near {β : Type} {p q : PMF β} {c : ℝ≥0∞} (h : ∀ b, p b ≤ c * q b) (g : β → ℝ≥0∞) :
    mean p g ≤ c * mean q g := by
  rw [mean, mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun b => (mul_le_mul' (h b) le_rfl).trans_eq (mul_assoc ..)

end MoulinMajority.Check
