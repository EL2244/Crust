import Common.Ladder.Proof.HintDirect
import Common.HintMlwe.Witness.Figures
/-! # Witnesses for the direct reduction from Hint-MLWE -/
noncomputable section
namespace Common.Ladder.Witness
open Matrix

/-- 1,024 hints with noise of width 2,048 on a secret of width 20 leave the width 6.808, and the key is taken out at 6.8. -/
def tightSizes : Hinting := ⟨1024, 10, 20, 20, 2048, 2048, 80000, 6.8, 6.8⟩
/-- With noise of width 8,192 on a secret of width 64, the key is taken out at width 21 on the integer grid. -/
def wideSizes : Hinting := ⟨1024, 1, 64, 64, 8192, 8192, 80000, 21, 21⟩
/-- Both sets meet the premises, and the challenges pass `B` with probability under `2^-170`. At the first set the factor is
under 1.1, and at the second the distance is under `2^-142` in all. -/
def HintSizes : Prop := tightSizes.Fit ∧ wideSizes.Fit ∧
  128 * Real.exp (-(1 / 128) * 80000) / (1 - 49 * (1 / 128)) ^ 1024 + (1024 : ℕ) / 2 ^ 256 ≤ (1 / 2 ^ 170 : ℝ) ∧
  Real.exp (1 / 2 ^ 240 + 1280 * slack 6.8 + 1536 * slack 6.8) ≤ 1.1 ∧
  1 / 2 ^ 170 + 1 / 2 ^ 239 + 640 * slack 21 + 768 * slack 21 ≤ 1 / 2 ^ 142
/-- The covariance of `soft a P` is that of `P` less `a²`, for each posterior that the claim meets. -/
def SoftCovariance : Prop := ∀ (N n M : ℕ) (π σ B a : ℝ) (o : Fin N → Out), 0 < B → Spare π σ B a M →
  (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef → (soft a (precision n π σ o))⁻¹ = (precision n π σ o)⁻¹ - a ^ 2 • 1

theorem spare {π σ B a : ℝ} {M : ℕ} (p : 0 < π) (s : 0 < σ) (b : 0 ≤ B) (a3 : 3 ≤ a) (h : a ^ 2 < (1 / π ^ 2 + B / σ ^ 2)⁻¹)
    (g : 1 / a ^ 2 + 1 / ((1 / π ^ 2 + B / σ ^ 2)⁻¹ - a ^ 2) ≤ M ^ 2 / 9) : Spare π σ B a M :=
  ⟨p, s, a3, Real.lt_sqrt_of_sq_lt h, by rwa [leftWidth, Real.sq_sqrt (by positivity)]⟩
theorem hintSizes : HintSizes := by
  have t : Spare 20 2048 80000 6.8 10 := spare (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w : Spare 64 8192 80000 21 1 := spare (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s := slack_le 6.8 15 0.85 0.87 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s21 := sizes.2.2.2.2.1
  refine ⟨⟨by norm_num [tightSizes], t, t⟩, ⟨by norm_num [wideSizes], w, w⟩, HintMlwe.figures_hold.2.2, ?_, ?_⟩
  · refine (Real.exp_le_exp.2 (show _ ≤ (0.08 : ℝ) by norm_num at s ⊢; linarith)).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  · norm_num at s21 ⊢; linarith
theorem softCovariance : SoftCovariance := fun _ _ _ _ _ _ _ o hB h hP => (fits o hB h hP).soft_inv
end Common.Ladder.Witness
