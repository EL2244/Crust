import Ml87.Common.Ladder.Proof.Gaussians
import Ml87.Common.Tools.Ratio
-- A copy of `Common.Ladder.Proof.Wide` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # MLWE with wide Gaussian secrets -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function Real
open scoped ENNReal

section Draw
variable {Q A β : Type} {R : Q → Type} (E : Env Q R) (pre : Prog Q R A) (f : A → β → Prog Q R Prop)
end Draw

variable {a1 a2 : ℝ} (h1 : 2 ≤ a1) (h2 : 2 ≤ a2) (u : Vec 7 ℝ × Vec 8 ℝ)
theorem conv_restAt : conv Stock.key (restAt a1 a2 u) =
    indep₂ (fun i => conv five (rest a1 (u.1 i))) fun i => conv five (rest a2 (u.2 i)) := (coefficients.1 _ _).symm
include h1 h2
theorem ratioLe_gaussAt : RatioLe (.ofReal (exp (1792 * slack a1 + 2048 * slack a2))) (gaussAt a1 a2 u)
    (conv Stock.key (restAt a1 a2 u)) := fun x => by
  rw [conv_restAt]
  refine (ratioLe_indep₂ (fun i => (gaussians a1 (u.1 i) h1).1) (fun i => (gaussians a2 (u.2 i) h2).1) x).trans ?_
  refine mul_le_mul_left ?_ _
  have e : ∀ (s : ℝ) (n : ℕ), ENNReal.ofReal (1 + s) ^ n ≤ .ofReal (exp (n * s)) := fun s n => by
    rw [exp_nat_mul, ENNReal.ofReal_pow (exp_pos _).le]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp s])) n
  rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  exact mul_le_mul' (by simpa using e (slack a1) 1792) (by simpa using e (slack a2) 2048)
omit h1 h2
/-! ## Numbers -/
theorem slack_le_mul {a : ℝ} (ha : 4 ≤ a) : slack a ≤ 2.01 * exp (-2 * π ^ 2 * a ^ 2 / 25) := by
  have hp := Gauss.pi_sq_gt
  have ha2 : 16 ≤ a ^ 2 := by nlinarith
  have r : exp (-2 * π ^ 2 * a ^ 2 / 25) ≤ 1 / 9 :=
    calc _ ≤ exp (-8) := exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; nlinarith)
      _ ≤ _ := by rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 8])
  have r0 := exp_pos (-2 * π ^ 2 * a ^ 2 / 25)
  unfold slack
  generalize exp (-2 * π ^ 2 * a ^ 2 / 25) = x at *
  have : x ^ 3 ≤ (1 / 9) ^ 3 := pow_le_pow_left₀ r0.le r 3
  have : x ^ 4 = x ^ 3 * x := by ring
  nlinarith
end Common.Ladder
