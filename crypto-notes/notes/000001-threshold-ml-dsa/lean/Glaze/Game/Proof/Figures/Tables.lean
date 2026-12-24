import Glaze.Game.Statement.Figures
import Glaze.Game.Proof.Premises.Shells
import Pingo.Scores.Proof.Ends
/-! # The ends of the shells lie between the printed integers

The upper tail of the chi distribution places all ends but the lowest. The lowest end is placed by the series of the lower part. -/
noncomputable section
namespace Glaze.Game.Qty
open MeasureTheory Real
open Pingo.Scores (tail)
open Pingo.Scores.Proof

/-- `∫₀^r x^k e^{-x²/2} dx`. -/
def lowerPart (k : ℕ) (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, x ^ k * exp (-x ^ 2 / 2)

theorem lowerPart_step (k : ℕ) (r : ℝ) :
    lowerPart k r = (r ^ (k + 1) * exp (-r ^ 2 / 2) + lowerPart (k + 2) r) / (k + 1) := by
  have d (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ (k + 1) * exp (-x ^ 2 / 2))
      ((k + 1) * (x ^ k * exp (-x ^ 2 / 2)) - x ^ (k + 2) * exp (-x ^ 2 / 2)) x := by
    refine ((hasDerivAt_pow (k + 1) x).fun_mul (((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp)).congr_deriv ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r) (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, zero_pow k.succ_ne_zero] at this
  rw [eq_div_iff (by positivity)]
  unfold lowerPart; linarith

theorem lowerPart_nonneg (k : ℕ) {r : ℝ} (h : 0 ≤ r) : 0 ≤ lowerPart k r :=
  intervalIntegral.integral_nonneg h fun _ hx => mul_nonneg (pow_nonneg hx.1 _) (exp_pos _).le

theorem lowerPart_le (k : ℕ) {r : ℝ} (h : 0 ≤ r) (hk : r ^ 2 < k + 1) :
    lowerPart k r ≤ r ^ (k + 1) / (k + 1 - r ^ 2) * exp (-r ^ 2 / 2) := by
  have a : lowerPart (k + 2) r ≤ r ^ 2 * lowerPart k r := by
    rw [lowerPart, lowerPart, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have x0 := hx.1
    rw [pow_add, mul_comm (x ^ k), mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x0 hx.2 2) (by positivity)
  have b := lowerPart_step k r
  rw [eq_div_iff (by positivity)] at b
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- The series of the lower part after `j` steps, with the factor `z` on a bound for the rest. -/
def lowerSum (r z : ℚ) : ℕ → ℕ → ℚ
  | 0, k => z * (r ^ (k + 1) / (k + 1 - r ^ 2))
  | j + 1, k => (r ^ (k + 1) + lowerSum r z j (k + 2)) / (k + 1)

theorem lowerPart_mem {r : ℚ} (h : 0 ≤ r) (j : ℕ) : ∀ k : ℕ, r ^ 2 < k + 1 →
    lowerSum r 0 j k * exp (-(r : ℝ) ^ 2 / 2) ≤ lowerPart k r ∧ lowerPart k r ≤ lowerSum r 1 j k * exp (-(r : ℝ) ^ 2 / 2) := by
  have r0 : (0 : ℝ) ≤ r := by exact_mod_cast h
  induction j with
  | zero =>
    intro k hk
    simp only [lowerSum, zero_mul, one_mul, Rat.cast_zero]
    push_cast
    exact ⟨lowerPart_nonneg k r0, lowerPart_le k r0 (by exact_mod_cast hk)⟩
  | succ j ih =>
    intro k hk
    obtain ⟨a, b⟩ := ih (k + 2) (by push_cast; linarith)
    rw [lowerPart_step]
    simp only [lowerSum]
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_mul, add_mul]
    constructor <;> gcongr

theorem tail_lower {r : ℝ} (h : 0 ≤ r) : 1 - tail 257 r = lowerPart 256 r / (odds 128 * √(π / 2)) := by
  rw [tail_eq (by norm_num) h, chiTotal_eq, sub_sub_cancel]; rfl

/-- The lowest end. -/
theorem lowest : 1 - tail 257 (9725 / 1024 : ℚ) < 2⁻¹ ^ 78 ∧ 2⁻¹ ^ 78 < 1 - tail 257 (9726 / 1024 : ℚ) := by
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have key {r : ℝ} {a : ℝ} : a * exp (-r ^ 2 / 2) = a / exp (r ^ 2 / 2) := by rw [neg_div, exp_neg]; rfl
  obtain ⟨c, d⟩ : lowerSum (9725 / 1024) 1 12 256 < 2⁻¹ ^ 78 * (odds 128 * 1.253314) * expLo ((9725 / 1024) ^ 2 / 2) ∧
      2⁻¹ ^ 78 * (odds 128 * 1.2533143) * expHi ((9726 / 1024) ^ 2 / 2) < lowerSum (9726 / 1024) 0 12 256 := by decide +kernel
  have c := (Rat.cast_lt (K := ℝ)).2 c
  have d := (Rat.cast_lt (K := ℝ)).2 d
  have e := expLo_le (x := (9725 / 1024) ^ 2 / 2) (by positivity)
  have f := le_expHi (x := (9726 / 1024) ^ 2 / 2) (by positivity) (by norm_num)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_ofScientific] at c d
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at e f
  constructor
  · rw [tail_lower (by positivity), div_lt_iff₀ (by positivity)]
    refine ((lowerPart_mem (by norm_num) 12 256 (by norm_num)).2.trans_eq key).trans_lt ?_
    rw [div_lt_iff₀ (exp_pos _)]
    refine c.trans_le ((mul_le_mul_of_nonneg_left e (by positivity)).trans ?_)
    gcongr; exact root_mem.1
  · rw [tail_lower (by positivity), lt_div_iff₀ (by positivity)]
    refine lt_of_lt_of_le ?_ (key.symm.trans_le (lowerPart_mem (by norm_num) 12 256 (by norm_num)).1)
    rw [lt_div_iff₀ (exp_pos _)]
    refine lt_of_le_of_lt ?_ d
    gcongr; exact root_mem.2

/-- The integer below `2¹⁰ E_s`, and the tail chance at `E_s`. -/
def below (s : ℕ) : ℕ := (lowTable ++ [24162]).getD s 0
def rest (s : ℕ) : ℚ := if s ≤ 31 then 1 - s / 32 else if s ≤ 62 then 1 / 32 - (s - 31) / 1024 else 2⁻¹ ^ 78

theorem rest_cast {s : ℕ} (h : s ≠ 0) : (rest s : ℝ) = 1 - levelAt s := by
  rw [rest, levelAt, if_neg h]
  split_ifs <;> push_cast <;> ring

/-- The test on one end. -/
def Placed (s : ℕ) : Prop := let a : ℚ := below s / 1024; let b : ℚ := (below s + 1) / 1024; let t := rest s * (1 - 2⁻¹ ^ 30)
  2 ≤ a ∧ b ≤ 64 ∧ 0 < rest s ∧ rest s * odds 128 * 1.2533143 * expHi (a ^ 2 / 2) < poly a 128 ∧
    poly b 128 + odds 128 ≤ t * odds 128 * 1.253314 * expLo (b ^ 2 / 2)
instance (s : ℕ) : Decidable (Placed s) := by unfold Placed; infer_instance

theorem placed : ∀ s < 63, Placed (s + 1) := by decide +kernel

/-- Each end lies strictly between two neighbouring multiples of `2⁻¹⁰`. -/
theorem endAt_mem {s : ℕ} (h : s ≤ 63) : (below s : ℝ) < 2 ^ 10 * endAt s ∧ 2 ^ 10 * endAt s < below s + 1 := by
  have key : 1 - levelAt s < tail 257 (below s / 1024 : ℚ) ∧ tail 257 ((below s + 1) / 1024 : ℚ) < 1 - levelAt s := by
    rcases s with _ | s
    · have l := lowest
      rw [levelAt, if_pos rfl, show ((below 0 : ℕ) : ℚ) = 9725 from rfl, show (9725 + 1 : ℚ) = 9726 by norm_num]
      constructor <;> linarith [l.1, l.2]
    · obtain ⟨a, b, c, d, e⟩ := placed s (by omega)
      have le : (below (s + 1) / 1024 : ℚ) ≤ (below (s + 1) + 1) / 1024 := by gcongr; linarith
      rw [← rest_cast s.succ_ne_zero]
      refine ⟨lt_tail a (le.trans b) c.le d, (tail_le (a.trans le) (mul_nonneg c.le (by norm_num)) e).trans_lt ?_⟩
      exact Rat.cast_lt.2 (mul_lt_of_lt_one_right c (by norm_num))
  rw [← (Prem.end_spec s).2] at key
  have a := (tail_anti (n := 257) (by norm_num)).reflect_lt key.1
  have b := (tail_anti (n := 257) (by norm_num)).reflect_lt key.2
  push_cast at a b
  constructor <;> linarith

theorem below_eq : ∀ s < 63, below s = lowTable.getD s 0 ∧ below (s + 1) + 1 = highTable.getD s 0 := by decide +kernel

/-- **The printed ends are the quantiles.** -/
theorem tables : Tables := fun s h => by
  obtain ⟨a, b⟩ := below_eq s h
  have c := endAt_mem h.le
  have d := endAt_mem (s := s + 1) h
  rw [← a, ← b, lowEnd, highEnd, Int.floor_eq_iff, Int.ceil_eq_iff]
  push_cast
  exact ⟨⟨c.1.le, c.2⟩, by linarith [d.1], d.2.le⟩

end Glaze.Game.Qty
