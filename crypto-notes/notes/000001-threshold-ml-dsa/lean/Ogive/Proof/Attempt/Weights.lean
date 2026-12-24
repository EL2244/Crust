import Ogive.Proof.Attempt.Dither
import Common.Tools.GaussVec
/-! # The weight of an attempt, the mass of a miss, the rate, and sums of normal counts -/
noncomputable section
namespace Ogive
open Classical Common Real Finset
open scoped ENNReal

namespace Row
variable (ρ : Row) (h : ℕ)
theorem normalCount_eq : ρ.normalCount h = (∑ i, · i) <$> each h fun _ => ρ.single := rfl
theorem mean_single : mean ρ.single (fun n => .ofReal (ρ.ϱ ^ n)) = .ofReal (exp (-(ρ.Λ / 3))) := by
  have := ρ.u₁_pos.ne'
  rw [single, ditherMean, ϱ_rpow, ← exp_add]
  congr 2; field_simp; ring
theorem pass_pos (n' : ℤ) : 0 < ρ.pass h n' := mul_pos (zpow_pos ρ.ϱ_pos _) (exp_pos _)
theorem zpow_sum {ι : Type} (s : Finset ι) (n : ι → ℤ) : ρ.ϱ ^ ∑ i ∈ s, n i = ∏ i ∈ s, ρ.ϱ ^ n i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zpow_add₀ ρ.ϱ_pos.ne', ih]
theorem mean_pow (n' : ℤ) : mean (ρ.normalCount h) (fun n => .ofReal (ρ.ϱ ^ (n' + n))) = .ofReal (ρ.pass h n') := by
  have z (k : ℤ) : 0 ≤ ρ.ϱ ^ k := (zpow_pos ρ.ϱ_pos k).le
  simp only [normalCount_eq, mean_map', zpow_add₀ ρ.ϱ_pos.ne', zpow_sum, ENNReal.ofReal_mul (z _), mean_mul,
    ENNReal.ofReal_prod_of_nonneg fun i _ => z _]
  rw [Gauss.mean_each_prod (fun _ => ρ.single) fun _ n => .ofReal (ρ.ϱ ^ n)]
  simp only [mean_single, prod_const, card_univ, Fintype.card_fin]
  rw [pass, ENNReal.ofReal_mul (z _), ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  congr 3; ring
theorem ofReal_max (x : ℝ) : ENNReal.ofReal (max x 0) = .ofReal x := by simp [ENNReal.ofReal_max]
theorem miss_eq (n' : ℤ) : ρ.miss h n' = (mean (ρ.normalCount h) fun n => .ofReal (1 - ρ.ϱ ^ (n' + n))).toReal := by
  simp only [miss, tsum_toReal _ fun _ => le_max_right _ _, ofReal_max]
theorem weight_eq (n' : ℤ) : ρ.weight h n' = 1 + (mean (ρ.normalCount h) fun n => .ofReal (ρ.ϱ ^ (n' + n) - 1)).toReal := by
  simp only [weight, tsum_toReal _ fun _ => le_max_right _ _, ofReal_max]
theorem miss_ne_top (n' : ℤ) : (mean (ρ.normalCount h) fun n => .ofReal (1 - ρ.ϱ ^ (n' + n))) ≠ ⊤ :=
  mean_ne_top _ fun n => ENNReal.ofReal_le_one.2 (sub_le_self _ (zpow_pos ρ.ϱ_pos _).le)
theorem over_ne_top (n' : ℤ) : (mean (ρ.normalCount h) fun n => .ofReal (ρ.ϱ ^ (n' + n) - 1)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((mean_mono _ fun _ _ => ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)).trans_eq (ρ.mean_pow h n'))
theorem split_one {x : ℝ} (h0 : 0 ≤ x) : ENNReal.ofReal x + .ofReal (1 - x) = .ofReal (x - 1) + 1 := by
  rcases le_total x 1 with c | c
  · rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 c), ENNReal.ofReal_of_nonpos (sub_nonpos.2 c)]; simp
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 c), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.2 c) zero_le_one]; simp
theorem pass_add_miss (n' : ℤ) : ρ.pass h n' + ρ.miss h n' = ρ.weight h n' := by
  have e := mean_congr (ρ.normalCount h) fun n _ => split_one (zpow_pos ρ.ϱ_pos (n' + n)).le
  rw [mean_add, mean_add_const, mean_pow] at e
  have := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ρ.miss_ne_top h n'), ENNReal.toReal_add (ρ.over_ne_top h n') ENNReal.one_ne_top,
    ENNReal.toReal_ofReal (ρ.pass_pos h n').le, ENNReal.toReal_one] at this
  rw [miss_eq, weight_eq, this, add_comm]
theorem zpow_anti {a b : ℤ} (l : a ≤ b) : ρ.ϱ ^ b ≤ ρ.ϱ ^ a := zpow_le_zpow_right_of_le_one₀ ρ.ϱ_pos ρ.ϱ_lt_one.le l
theorem miss_nonneg (n' : ℤ) : 0 ≤ ρ.miss h n' := by rw [miss_eq]; exact ENNReal.toReal_nonneg
theorem one_le_weight (n' : ℤ) : 1 ≤ ρ.weight h n' := by rw [weight_eq]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg
theorem weight_anti : Antitone (ρ.weight h) := fun a b l => by
  rw [weight_eq, weight_eq]
  exact add_le_add_right (ENNReal.toReal_mono (ρ.over_ne_top h a) (mean_mono _ fun n _ =>
    ENNReal.ofReal_le_ofReal (sub_le_sub_right (ρ.zpow_anti (by omega)) _))) _
theorem miss_mono : Monotone (ρ.miss h) := fun a b l => by
  rw [miss_eq, miss_eq]
  exact ENNReal.toReal_mono (ρ.miss_ne_top h b) (mean_mono _ fun n _ =>
    ENNReal.ofReal_le_ofReal (sub_le_sub_left (ρ.zpow_anti (by omega)) _))
theorem rate_anti : Antitone (ρ.rate h) := fun a b l => by
  have p : ρ.pass h b ≤ ρ.pass h a := mul_le_mul_of_nonneg_right (ρ.zpow_anti l) (exp_pos _).le
  have := mul_le_mul p (ρ.miss_mono h l) (ρ.miss_nonneg h a) (ρ.pass_pos h a).le
  rw [rate, rate, div_le_div_iff₀ (zero_lt_one.trans_le (ρ.one_le_weight h b)) (zero_lt_one.trans_le (ρ.one_le_weight h a)),
    ← pass_add_miss, ← pass_add_miss]
  linarith
end Row

theorem weights : Weights := fun ρ h => ⟨ρ.weight_anti h, ρ.rate_anti h, fun n' =>
  have w := zero_lt_one.trans_le (ρ.one_le_weight h n')
  ⟨ρ.pass_add_miss h n', ρ.pass_pos h n', ρ.miss_nonneg h n', ρ.one_le_weight h n', div_pos (ρ.pass_pos h n') w,
    (div_le_one w).2 (by linarith [ρ.pass_add_miss h n', ρ.miss_nonneg h n']),
    by rw [ρ.miss_eq, ENNReal.ofReal_toReal (ρ.miss_ne_top h n')]⟩⟩
theorem Row.mean_succ (ρ : Row) (h : ℕ) (F : ℤ → ℝ≥0∞) :
    mean (ρ.normalCount (h + 1)) F = mean ρ.single fun a => mean (ρ.normalCount h) fun b => F (a + b) := by
  simp only [Row.normalCount_eq, each, mean_map', mean_bind', mean_pure', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
theorem Row.mean_zero (ρ : Row) (F : ℤ → ℝ≥0∞) : mean (ρ.normalCount 0) F = F 0 := by
  simp [Row.normalCount_eq, each]
theorem sums : Sums := fun ρ F => ⟨ext_mean fun G => by simp only [Row.mean_succ, Row.mean_zero, add_zero], by
  simp only [Row.mean_succ, Row.mean_zero, add_zero], by simp only [Row.mean_succ, Row.mean_zero, add_zero, add_assoc, zero_add]⟩
end Ogive
