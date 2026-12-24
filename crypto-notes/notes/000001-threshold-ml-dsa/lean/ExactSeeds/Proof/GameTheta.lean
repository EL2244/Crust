import ExactSeeds.Proof.Plan
import Common.Regularity.Main
import Common.Tools.StatDist
/-! # Signs of the terms: the factor is at least 1, and the statistical terms are not negative -/
noncomputable section
namespace ExactSeeds.Proof.Terms
open Classical Finset Common Common.Regularity ExactSeeds.Online
open scoped BigOperators ENNReal

theorem rate_nonneg {n : ℕ} (σ : Sorting n) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ σ.rate r :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)
theorem delta_nonneg (σ : Slots) : 0 ≤ σ.delta :=
  add_nonneg (add_nonneg (rate_nonneg _ (by norm_num) (by norm_num)) (rate_nonneg _ (by norm_num) (by norm_num)))
    (rate_nonneg _ (by norm_num) (by norm_num))
theorem one_le_theta (S : Setting) (h : S.σ.delta < 1) : 1 ≤ S.theta := by
  have := delta_nonneg S.σ
  rw [Setting.theta, le_div_iff₀ (by linarith)]
  linarith
theorem one_le_ofReal_theta (S : Setting) (h : S.σ.delta < 1) : (1 : ℝ≥0∞) ≤ .ofReal S.theta :=
  ENNReal.one_le_ofReal.2 (one_le_theta S h)
theorem one_le_ofReal_theta_pow (S : Setting) (h : S.σ.delta < 1) (N : ℕ) : (1 : ℝ≥0∞) ≤ .ofReal S.theta ^ N :=
  one_le_pow₀ (one_le_ofReal_theta S h)
theorem fine_nonneg (A : Mat) : 0 ≤ fine A := Common.Regularity.Main.meanFine.1 A
theorem wide_nonneg (B : ℕ) (A : Mat) : 0 ≤ wide B A :=
  Real.iSup_nonneg fun _ => le_max_of_le_left (statDist_nonneg _ _)
theorem kept_nonneg (A : Mat) : 0 ≤ kept A := statDist_nonneg _ _
theorem carried_nonneg (S : Setting) (A : Mat) : 0 ≤ if S.carry then 2 * kept A else 0 := by
  have := kept_nonneg A
  split <;> linarith
theorem term_nonneg (S : Setting) (A : Mat) : 0 ≤ S.term A := by
  have := fine_nonneg A; have := wide_nonneg S.B A; have := carried_nonneg S A
  unfold Setting.term; linarith
end ExactSeeds.Proof.Terms
