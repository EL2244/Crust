import Flurry.Statement.Leak
import Flurry.Proof.PoolAll
import Common.Ladder.Proof.Gaussians
/-! # A control for the bridge: it fails without its MLWE term -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Ladder
open scoped ENNReal

/-- A machine with all widths 6 that leaves the widths 5, and a player that accepts if the vector is 0. -/
def narrow : Machine := ⟨fun _ => ⟨11, 1, 0, 6, 6, pure 0⟩, 6, 6, 5, 5⟩
def zero : Hinted Prop := fun _ t => pure (t = 0)
/-- The machine meets the premises of `Bridge`, and there the claim fails without its term for MLWE. The player accepts with a tiny
chance in both cases, so this does not refute a bridge with a negligible term in its place. -/
def BridgeNeedsTerm : Prop := narrow.Fits ∧ (∀ A t, Law.Calls Sum.isRight (zero A t) 0) ∧
  rounding 0 * splitting 5 5 * (rounding 0 * narrow.chance False zero) < narrow.chance True zero

theorem zero_eq (real : Prop) : narrow.chance real zero =
    (mean (unif Mat) fun A => mean (narrow.draw real A) fun x => ind (x.2 = 0)).toReal := by
  simp only [Machine.chance, Pr, law_sample, law_beside_true, zero]
  exact congrArg _ (mean_congr _ fun _ _ => mean_congr _ fun _ _ => worth_ret ..)
theorem bridgeNeedsTerm : BridgeNeedsTerm := by
  refine ⟨by norm_num [Machine.Fits, narrow], fun _ _ => trivial, ?_⟩
  have a : narrow.chance False zero ≤ ((q : ℝ) ^ 1536)⁻¹ := by
    rw [zero_eq]
    refine (ENNReal.toReal_mono (b := ((q : ℝ≥0∞) ^ 1536)⁻¹)
      (ENNReal.inv_ne_top.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (by norm_num [q])))) (mean_le _ fun A _ => ?_)).trans_eq
      (by rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast])
    simpa only [Machine.draw, if_false, mean_bind', mean_pure', mean_const] using unif_zero
  have z : (64 : ℝ≥0∞)⁻¹ ≤ gauss 6 0 0 := by simpa using Pool.mass_zero
  have b : ((64 : ℝ) ^ 2816)⁻¹ ≤ narrow.chance True zero := by
    rw [zero_eq]
    refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (mean_le _ fun _ _ => mean_le _ fun _ _ => ind_le_one _)) (a := (64⁻¹) ^ (5 * 256) * (64⁻¹) ^ (6 * 256))
      ((mean_const (unif Mat) _).symm.trans_le (mean_mono _ fun A _ => ?_)))
    · rw [← pow_add, ENNReal.toReal_pow, ENNReal.toReal_inv, inv_pow, ENNReal.toReal_ofNat]
    · simp only [Machine.draw, if_true, mean_bind', mean_pure', narrow, gauss₂]
      refine le_trans ?_ (mean_ge _ _ 0)
      refine mul_le_mul' ?_ (le_trans ?_ (mean_ge _ _ 0))
      · rw [each_apply]; simp only [Pi.zero_apply, prod_const, card_univ, Fintype.card_fin]
        exact pow_le_pow_left' z _
      · rw [each_apply, Flurry.image_zero]
        simp only [Pi.zero_apply, prod_const, card_univ, Fintype.card_fin, ind_true, mul_one]
        exact pow_le_pow_left' z _
  have e4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have r : rounding 0 < 4 := (Real.exp_le_exp.2 (by norm_num)).trans_lt e4
  have s : splitting 5 5 ≤ 4 ^ 2816 := by
    have := slack_lt_one (a := 5) (by norm_num)
    refine (Real.exp_le_exp.2 (show _ ≤ ((2816 : ℕ) : ℝ) * 1 by push_cast; linarith)).trans ?_
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le e4.le _
  have n : 16 * (4 : ℝ) ^ 2816 * 64 ^ 2816 ≤ (q : ℝ) ^ 1536 :=
    calc 16 * (4 : ℝ) ^ 2816 * 64 ^ 2816 = 2 ^ (4 + 2 * 2816 + 6 * 2816) := by
          rw [pow_add, pow_add, pow_mul, pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num,
            show (2 : ℝ) ^ 6 = 64 by norm_num]
      _ ≤ 2 ^ (22 * 1536) := pow_le_pow_right₀ one_le_two (by norm_num)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num [q]) _
  have p : 0 < (64 : ℝ) ^ 2816 := by positivity
  have p4 : 0 < (4 : ℝ) ^ 2816 := by positivity
  have r0 : 0 < rounding 0 := Real.exp_pos _
  have s0 : 0 < splitting 5 5 := Real.exp_pos _
  have c0 : 0 ≤ narrow.chance False zero := ENNReal.toReal_nonneg
  generalize (64 : ℝ) ^ 2816 = u at *
  generalize (4 : ℝ) ^ 2816 = y at *
  generalize (q : ℝ) ^ 1536 = v at *
  generalize rounding 0 = ρ at *
  generalize splitting 5 5 = κ at *
  generalize narrow.chance False zero = c at *
  have v0 : 0 < v := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) p4) p) n
  calc ρ * κ * (ρ * c) ≤ ρ * y * (ρ * v⁻¹) := by gcongr
    _ < 4 * y * (4 * v⁻¹) := by gcongr
    _ ≤ u⁻¹ := by
      rw [show 4 * y * (4 * v⁻¹) = 16 * y / v by ring, ← one_div, div_le_div_iff₀ v0 p]; linarith
    _ ≤ _ := b
end Flurry.Wit
