import Graupel.Adaptive.Keygen.Proof.Back.Laws.Errors
import Graupel.Adaptive.Keygen.Proof.Back.Laws.Shifts
import Graupel.Adaptive.Keygen.Proof.Back.Laws.Tie
import Graupel.Keygen.Whole.Proof.Laws.All
/-! # The way back: the two laws, joined -/
noncomputable section
namespace Graupel.Keygen.Whole.Turn
open Classical Finset Function Common Matrix Join
open Graupel.Adaptive.Keygen.Back (loose digitsOn lessened)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group indep
variable {P : Public} {x δ : Place → ℤ}

/-- A ratio near 1 holds the other way up to a small term. -/
theorem turned {β : Type} {p p' : PMF β} {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (h : RatioLe (.ofReal (Real.exp ε)) p p') {φ : β → ℝ≥0∞}
    (h1 : ∀ b, φ b ≤ 1) : mean p' φ ≤ mean p φ + .ofReal (2 * ε) := by
  refine (mean_le_add_excess p' p h1).trans (add_le_add_right ?_ _)
  rw [excess_comm]
  refine RatioLe.excess_le_sub (h.mono ?_)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
  have := (abs_le.1 (Real.abs_exp_sub_one_le (x := ε) (by rwa [abs_of_nonneg e0]))).2
  rw [abs_of_nonneg e0] at this
  exact ENNReal.ofReal_le_ofReal (by linarith)
/-- The tuple with c added to the digit sums. -/
def raised (c : Digit → ℤ) (X : Tuple) : Tuple := { X with sums := fun d => X.sums d + c d }
theorem mean_raised (t : Fin 512 → ℝ) (u c : Digit → ℤ) (G : Masked → ℝ≥0∞) :
    mean (maskedThird P t fun d => (u d + c d : ℤ)) G =
      mean (maskedThird P t fun d => u d) fun m => G ⟨m.shown, m.second, fun d => m.sums d + c d, m.e⟩ := by
  simp only [maskedThird, mean_bind', mean_pure', Int.cast_add, Tie.shift (fun _ : Digit => Tie.sums_ne) (fun d => u d) c, mean_map,
    Pi.add_apply, add_assoc]
theorem staged_raised (off : ∀ p, (∀ i, p ≠ .s2 i) → δ p = 0) (φ : Tuple → ℝ≥0∞) :
    mean (roundedAt (fun p => (x + δ) p) (aim x) >>= dummy P x δ) φ =
      mean (staged P (x + δ) false) fun X => φ (raised (fun d => digitsOn P δ d - ∑ p, P.digits d (.secret p) * δ p) X) := by
  have auto (k) : (x + δ) (.auto k) = x (.auto k) := by rw [Pi.add_apply, off _ fun _ e => Place.noConfusion e, add_zero]
  have aims : aim (x + δ) = aim x := funext fun k => by rw [aim, aim, auto]
  have thirds : thirdOn P (x + δ) = thirdOn P x := funext₂ fun Γ r => by simp only [thirdOn, auto]
  have sums (Γ d) : sumOn P x Γ d + digitsOn P δ d =
      sumOn P (x + δ) Γ d + (digitsOn P δ d - ∑ p, P.digits d (.secret p) * δ p) := by
    simp only [sumOn, Pi.add_apply, mul_add, sum_add_distrib]; ring
  rw [Shift.staged_old, mean_bind', mean_bind', aims]
  refine congrArg _ (funext fun y => ?_)
  simp only [dummy, Shift.after, mean_bind', mean_pure', Bool.false_eq_true, if_false, aims, thirds, sums]
  rw [mean_raised]
  rfl
theorem inside : 640 * (2671 / 10 ^ 7 : ℝ) + 2 ^ (-13.5 : ℝ) ≤ 640 * 2 ^ (-11.7 : ℝ) := by
  have a := two_rpow_gap (a := -12) (b := -11.7) (by norm_num)
  have b := two_rpow_gap (a := -13.5) (b := -12) (by norm_num)
  have c : (2 : ℝ) ^ (-12 : ℝ) = 1 / 4096 := by rw [show (-12 : ℝ) = (-12 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
  have := Real.rpow_nonneg zero_le_two (-13.5 : ℝ)
  rw [c] at a b
  linarith
theorem small : ENNReal.ofReal (Real.exp (2 ^ (-70 : ℝ))) * (.ofReal (2 ^ (-140 : ℝ)) +
    (.ofReal (Real.exp (640 * 2 ^ (-11.7 : ℝ))) * .ofReal (2 * (2 ^ (-200 : ℝ) + 2 ^ (-200 : ℝ)))) ^ (639 / 640 : ℝ)) ≤
      .ofReal (2 ^ (-139 : ℝ)) := by
  have pow (n : ℕ) : (2 : ℝ) ^ (-(n : ℝ)) = 1 / 2 ^ n := by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div]
  have a : Real.exp (2 ^ (-70 : ℝ)) ≤ 1.5 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 1 / 2 ^ 70) (by rw [abs_of_nonneg (by positivity)]; norm_num))).2
    rw [abs_of_nonneg (by positivity)] at this
    rw [show (-70 : ℝ) = -(70 : ℕ) by norm_num, pow]; linarith [show (1 / 2 ^ 70 : ℝ) ≤ 0.1 by norm_num]
  have b : Real.exp (640 * 2 ^ (-11.7 : ℝ)) ≤ 4 := by
    have : (2 : ℝ) ^ (-11.7 : ℝ) ≤ 2 ^ (-(10 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    rw [pow] at this
    exact (Real.exp_le_exp.2 (by linarith)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have c : (Real.exp (640 * 2 ^ (-11.7 : ℝ)) * (2 * (2 ^ (-200 : ℝ) + 2 ^ (-200 : ℝ)))) ^ (639 / 640 : ℝ) ≤ 1 / 2 ^ 190 := by
    refine (Real.rpow_le_rpow (y := 2 ^ (-(196 : ℕ) : ℝ)) (by positivity) ?_ (by norm_num)).trans ?_
    · rw [show (-200 : ℝ) = -(200 : ℕ) by norm_num, pow, pow]
      exact (mul_le_mul_of_nonneg_right b (by positivity)).trans (by norm_num)
    · rw [← Real.rpow_mul zero_le_two, ← pow]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul a (add_le_add_right c _) (by positivity) (by norm_num)).trans ?_)
  rw [show (-140 : ℝ) = -(140 : ℕ) by norm_num, show (-139 : ℝ) = -(139 : ℕ) by norm_num, pow, pow]
  norm_num
end Graupel.Keygen.Whole.Turn

namespace Graupel.Adaptive.Keygen.Back
open Common Graupel.Keygen.Whole Graupel.Keygen.Whole.Turn Graupel.Keygen.Whole.Join
open scoped ENNReal
theorem laws : Laws := fun P x δ φ narrow bounded off size h1 => by
  let ψ (X : Tuple) := φ (Turn.raised (fun d => digitsOn P δ d - ∑ p, P.digits d (.secret p) * δ p) X)
  have exact : mean (Keygen.Whole.joined P (x + δ) (roundedFirst (x + δ)) (maskedFirst P)) ψ =
      mean Draw.exact fun f => φ (tuple P (x + δ) (lessened P δ f)) := by
    rw [← (parts3 P _).1, mean_map]
    refine congrArg _ (funext fun f => congrArg φ ?_)
    simp only [Turn.raised, tuple, lessened, add_sub_assoc, add_assoc]
    rfl
  have two : (0 : ℝ) ≤ 2 ^ (-200 : ℝ) ∧ (2 : ℝ) ^ (-200 : ℝ) ≤ 1 / 2 := ⟨by positivity,
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-200 : ℝ) ≤ -1 by norm_num)).trans_eq (by rw [Real.rpow_neg_one]; norm_num)⟩
  have first := ratio_joined P (x + δ) (Keygen.Whole.rounding (x + δ)) (onMasks Keygen.Whole.hints Keygen.Whole.splits P narrow)
  rw [exp_mul] at first
  have back := turned (add_nonneg two.1 two.1) ((add_le_add two.2 two.2).trans_eq (add_halves 1)) first (φ := ψ) fun _ => h1 _
  have errors := (ratio_joined P (x + δ) (RatioLe.refl (roundedAt (fun p => (x + δ) p) (aim (x + δ))))
    (Turn.onErrors P narrow)).mean_le ψ
  rw [(parts3 P _).2, one_mul, ← staged_raised off] at errors
  rw [exact] at back
  have wide : ENNReal.ofReal (Real.exp (640 * (2671 / 10 ^ 7))) * .ofReal (Real.exp (2 ^ (-13.5 : ℝ))) ≤
      .ofReal (Real.exp (640 * 2 ^ (-11.7 : ℝ))) := (exp_mul ..).trans_le (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 inside))
  refine (Turn.onTie P x φ narrow).trans ((mul_le_mul_right ((Turn.shifts φ narrow bounded off size h1).trans (add_le_add_right
    ((ENNReal.rpow_le_rpow ((mul_le_mul_right (errors.trans (mul_le_mul_right back _)) _).trans
      ((mul_assoc ..).symm.trans_le ((mul_le_mul_left wide _).trans_eq (mul_add ..)))) (by norm_num)).trans
      (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))) _)) _).trans ?_)
  rw [add_comm (_ ^ _), ← add_assoc, mul_add]
  exact add_le_add small (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)))) _)
end Graupel.Adaptive.Keygen.Back
