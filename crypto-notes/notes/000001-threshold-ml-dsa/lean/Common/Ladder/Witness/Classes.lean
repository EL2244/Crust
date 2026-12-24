import Common.Ladder.Proof.Classes
import Common.Ladder.Witness.Hint
/-! # A witness for the Rényi clause of Hint-MLWE at a narrow width -/
noncomputable section
namespace Common.Ladder.Witness

/-- 1,024 hints with noise of width 2,048 on a secret of width 5 leave the width 4.11, and the key is taken out at 4. -/
def narrowSizes : Hinting := ⟨1024, 4, 5, 5, 2048, 2048, 80000, 4, 4⟩
/-- The set meets the premises. If ML-DSA-65's advantage and the chance on an ideal sample add up to at most `2^-192`, the
chance on a real sample is at most `2^-155`. -/
def HintAtFour : Prop := narrowSizes.Fit ∧ ∀ (W : World) D,
  0 ≤ W.mlwe65 (narrowSizes.toStock D) + narrowSizes.ideal D →
  W.mlwe65 (narrowSizes.toStock D) + narrowSizes.ideal D ≤ 1 / 2 ^ 192 → narrowSizes.real D ≤ 1 / 2 ^ 155

theorem hintAtFour : HintAtFour := by
  have t : Spare 5 2048 80000 4 4 := spare (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have F : narrowSizes.Fit := ⟨by norm_num [narrowSizes], t, t⟩
  refine ⟨F, fun W D e0 e => ?_⟩
  obtain ⟨o, s⟩ := sharpSizes (4, 11, 36) (by simp)
  have k : Real.exp (1 / 2 ^ 240) ≤ 1.5 :=
    (Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
  have s0 : 0 ≤ sharp 11 4 4 := (Real.exp_pos _).le
  have p : (2 : ℝ) ^ (36 - 192 : ℝ) = 1 / 2 ^ 156 := by
    rw [show (36 - 192 : ℝ) = -(156 : ℕ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  refine ((sharpRenyi W 11 (by norm_num)).2 narrowSizes (1 / 128) D F (by norm_num) (by norm_num) o o).trans ?_
  rw [mul_assoc]
  refine (add_le_add hintSizes.2.2.1 (mul_le_mul k (le_trans ?_ (s.trans_eq p)) (by positivity) (by norm_num))).trans (by norm_num)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow e0 e (by norm_num)) s0
end Common.Ladder.Witness
