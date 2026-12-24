import Ml87.Glaze.Game.Proof.Untested.NarrowSteer
import Ml87.Glaze.Game.Statement.Forging
import Ml87.Glaze.JointTest.Statement.Share
-- A copy of `Glaze.Game.Proof.Untested.Often` at the constants of ML-DSA-87.
/-! # From the share of admissible challenges to numbers of pools -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Finset Classical JointTest Narrow Real
open scoped ENNReal
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Challenge.ball Ball Challenge.sampleInBall sampleInBall

theorem ratio {x y : ℕ} (p : 0 < x) (h : x ≤ 3400 * y) : (3400 : ℝ≥0∞)⁻¹ ≤ (x : ℝ≥0∞)⁻¹ * y := by
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast p.ne')) (.inl (by simp)), ← ENNReal.div_eq_inv_mul,
    ENNReal.div_le_iff (by simp) (by simp), mul_comm]
  exact_mod_cast h
set_option exponentiation.threshold 500 in
theorem steersOften_of (h : Share) : SteersOften := by
  have a : 1 / 3401 ≤ admissible := by
    have e := mean_fits fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at e
    have s : (3400 : ℝ≥0∞)⁻¹ ≤ (#Ball : ℝ≥0∞)⁻¹ * #fits := by
      rw [show fits = {c ∈ Ball | Fit c} from Finset.ext fun c => by rw [mem_fits, mem_filter, and_iff_right_of_imp fit_mem]]
      unfold Share at h
      exact ratio Ball_nonempty.card_pos h
    have u : 1 ≤ mean (Common.unif Out) (fun o => ind (Challenge.Suffices o)) + 1 / 2 ^ 300 :=
      (mean_ind_add_not ..).ge.trans (add_le_add_right runs_out _)
    have f : (3400 : ℝ≥0∞)⁻¹ ≤ .ofReal admissible + 1 / 2 ^ 300 := by
      rw [← admissible_eq]
      calc _ ≤ (mean (Common.unif Out) (fun o => ind (Challenge.Suffices o)) + 1 / 2 ^ 300) * 3400⁻¹ := le_mul_of_one_le_left' u
        _ ≤ mean (Common.unif Out) (fun o => ind (Challenge.Suffices o)) * ((#Ball : ℝ≥0∞)⁻¹ * #fits) + 1 / 2 ^ 300 * 1 := by
          rw [add_mul]; gcongr; exact ENNReal.inv_le_one.2 (by norm_num)
        _ ≤ _ := by rw [← mul_assoc, ← e, mul_one]; exact add_le_add_left (mean_ind_mono _ fun _ _ => And.right) _
    have g := ENNReal.toReal_mono (by finiteness) f
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal admissible_mem.1] at g
    simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one] at g
    have t : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 30 := by norm_num
    linarith
  have b : 1 / 54 ≤ steers := by
    have : (1 - admissible) ^ 64 ≤ (1 - 1 / 3401) ^ 64 := pow_le_pow_left₀ (sub_nonneg.2 admissible_mem.2) (by linarith) _
    have c : ((1 : ℝ) - 1 / 3401) ^ 64 ≤ 1 - 1 / 54 := by norm_num
    rw [steers]; linarith
  refine ⟨a, b, fun k n hn => ?_⟩
  have c : (2 : ℝ) ^ k * 64 ≤ n := by rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_add]; exact_mod_cast hn
  nlinarith [pow_pos (two_pos (α := ℝ)) k]
theorem rows_level : ∀ ρ ∈ rows, ρ.level ≤ 5006 := by decide +kernel
theorem forgedInNumbers_of (s : SteersOften) (d : Differs) (f : Forged) (g : ReuseForged) : ForgedInNumbers := by
  intro κ Γ Qa Qs P M' r ne row fits haar sound
  refine ⟨fun drop few many => f κ Γ Qa Qs P drop row fits M' r ne haar sound few (s.2.2 40 _ many), ?_⟩
  rintro rfl one
  refine le_trans ?_ (g Γ Qa Qs P (fun _ => 1024) M' r ne row fits one haar sound).1
  have l : (Γ.ρ.level : ℝ) ≤ 5006 := by exact_mod_cast rows_level _ row
  have e : (0.0066 : ℝ) ≤ exp (-(Γ.ρ.level / 1000)) := by
    refine le_trans ?_ (exp_le_exp.2 (show -5.006 ≤ _ by linarith))
    have a : exp (-5.006 : ℝ) = exp (-1) ^ 5 * exp (-0.006) := by rw [← exp_nat_mul, ← exp_add]; norm_num
    have b := add_one_le_exp (-0.006)
    have c := pow_le_pow_left₀ (by norm_num) exp_neg_one_gt_d9.le 5
    rw [a]
    exact le_trans (by norm_num) (mul_le_mul c b (by norm_num) (by positivity))
  have p : (1 / 54 : ℝ) ^ 2 - 2⁻¹ ^ 200 ≤ (world Γ).env.Pr (P.differs fun _ => 1024) :=
    le_trans (sub_le_sub_right (pow_le_pow_left₀ (by norm_num) s.2.1 2) _) (d Γ P)
  have q := mul_le_mul e p (by norm_num) (exp_pos _).le
  have n : (2⁻¹ : ℝ) ^ 22 + 2⁻¹ ^ 100 ≤ 0.18 * (0.0066 * ((1 / 54) ^ 2 - 2⁻¹ ^ 200)) := by norm_num
  rw [mul_assoc]
  exact sub_le_sub_right (le_sub_iff_add_le.2 (n.trans (mul_le_mul_of_nonneg_left q (by norm_num)))) _

end Glaze.Game.Untested.Proof
