import Graupel.Proof.HeadWinSteps
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Win
open Finset Real Mldsa.LawG.VG

def got (b : ℤ) (O : ℕ → ℤ) (n : ℕ) : ℝ := ∑ j ∈ range n, noiseChance (b + O j)
def main (b : ℤ) (O : ℕ → ℤ) (n : ℕ) : ℝ := base * lift * weight b O n

variable {O : ℕ → ℤ} {n : ℕ} {b : ℤ}
theorem front_pos (T : Tails) : 0 < base * lift := mul_pos base_pos (lt_of_lt_of_le one_pos (lift_lo T))
theorem main_nonneg (T : Tails) : 0 ≤ main b O n := mul_nonneg (front_pos T).le weight_nonneg
theorem main_shift (s : ℤ) : main (b - s) O n = exp (s / natScale) * main b O n := by
  rw [main, weight_shift, main]; ring
theorem nats {lo hi : ℤ} {x y : ℝ} (h : lo ≤ b) (h' : b ≤ hi) (hx : x * natScale ≤ lo) (hy : hi ≤ y * natScale) :
    (b : ℝ) / natScale ∈ Set.Icc x y :=
  ⟨(le_div_iff₀ nat_pos).2 (hx.trans (Int.cast_le.2 h)), (div_le_iff₀ nat_pos).2 ((Int.cast_le.2 h').trans hy)⟩

theorem got_both (N : Near) (S : Smooth) (E : Even O n) (h : 2940000000 ≤ b) (h' : b ≤ 112400000000) :
    |got b O n - base * lift * curved b O n| ≤ 25 / 10 ^ 16 * main b O n + 192 / 10 ^ 25 := by
  have a := near_run (b := b) N E
  have d : |∑ j ∈ range n, blur model (b + O j) - base * lift * curved b O n| ≤ 25 / 10 ^ 16 * main b O n := by
    rw [curved, main, weight, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have r := E.range (mem_range.1 hj)
    rw [← mul_assoc]
    exact (S (b + O j) (by omega)).1 (by omega)
  rw [abs_le] at a d ⊢
  unfold got at *
  constructor <;> linarith [a.1, a.2, d.1, d.2]

theorem got_upper (T : Tails) (N : Near) (S : Smooth) (C : Curve) (E : Even O n) (hn : 2319 ≤ n)
    (h : -28700000000 ≤ b) (h' : b ≤ 47506772152) : got b O n ≤ main b O n * (1 + 34 / 10 ^ 12) := by
  have a := (abs_le.1 (near_run (b := b) N E)).2
  have g := mul_le_mul_of_nonneg_left (abs_le.1 (curved_near C E h (by omega))).2 (front_pos T).le
  have d : ∑ j ∈ range n, blur model (b + O j) ≤ base * lift * (curved b O n - -(1 / 10 ^ 13) * weight b O n) := by
    rw [← curved_sub, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have r := E.range (mem_range.1 hj)
    rw [← mul_assoc, sub_neg_eq_add]
    exact (S (b + O j) (by omega)).2.2 (by omega)
  have w := weight_lo T E hn h'
  have p := main_nonneg (b := b) (O := O) (n := n) T
  unfold got main at *
  linarith

theorem got_lower (T : Tails) (N : Near) (S : Smooth) (C : Curve) (E : Even O n) (hn : 2319 ≤ n)
    (h : 2771423214 ≤ b) (h' : b ≤ 47506772152) : main b O n * (1 - 34 / 10 ^ 12) ≤ got b O n := by
  have a := (abs_le.1 (near_run (b := b) N E)).1
  have g := mul_le_mul_of_nonneg_left (abs_le.1 (curved_near (b := b) C E (by omega) (by omega))).1 (front_pos T).le
  have d : base * lift * (curved b O n - 1 / 10 ^ 13 * weight b O n) ≤ ∑ j ∈ range n, blur model (b + O j) := by
    rw [← curved_sub, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have r := E.range (mem_range.1 hj)
    rw [← mul_assoc]
    exact (S (b + O j) (by omega)).2.1 (by omega)
  have w := weight_lo T E hn h'
  have p := main_nonneg (b := b) (O := O) (n := n) T
  unfold got main at *
  linarith

theorem back_le {x : ℝ} (h : x ≤ 1.03) : exp x ≤ 3 := by
  have a := (abs_le.1 (abs_exp_sub_one_le (x := 0.03) (by norm_num [abs_of_pos]))).2
  rw [abs_of_pos (by norm_num)] at a
  calc exp x ≤ exp 1 * exp 0.03 := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    _ ≤ 2.7182818286 * 1.06 := mul_le_mul exp_one_lt_d9.le (by linarith) (exp_pos _).le (by norm_num)
    _ ≤ 3 := by norm_num

theorem got_shift (T : Tails) (N : Near) (S : Smooth) (C : Curve) (D : Steady) (E : Even O n) (hn : 2319 ≤ n)
    (h : 36137856928 ≤ b) (h' : b ≤ 47506772152) {s : ℤ} (lo : -64829419588 ≤ s) (hi : s ≤ 33195677938) :
    |got (b - s) O n - exp (s / natScale) * got b O n| ≤
      (25 / 10 ^ 15 + 28 / 10 ^ 12 * |s / natScale|) * (exp (s / natScale) * got b O n) := by
  have x0 := exp_pos ((s : ℝ) / natScale)
  have a := got_both N S E (b := b - s) (by omega) (by omega)
  have c := mul_le_mul_of_nonneg_left (got_both N S E (b := b) (by omega) (by omega)) x0.le
  have d := mul_le_mul_of_nonneg_left (curved_shift D E (b := b) (s := s) (by omega) (by omega) (by omega) (by omega))
    (front_pos T).le
  have small : (s : ℝ) / natScale ∈ Set.Icc (-1.03 : ℝ) 1 :=
    nats lo hi (by push_cast; linarith [nat_lo]) (by push_cast; linarith [nat_lo])
  have u := mul_le_mul_of_nonneg_left (back_le (x := -(s / natScale)) (by linarith [small.1])) x0.le
  rw [← exp_add, add_neg_cancel, exp_zero] at u
  have w := mul_le_mul_of_nonneg_left (weight_lo T E hn h') x0.le
  have start := mul_le_mul_of_nonneg_left (got_lower T N S C E hn (b := b) (by omega) h') x0.le
  have p := mul_nonneg x0.le (main_nonneg (b := b) (O := O) (n := n) T)
  have t0 := abs_nonneg ((s : ℝ) / natScale)
  have z := mul_le_mul_of_nonneg_left start (by positivity : 0 ≤ 25 / 10 ^ 15 + 28 / 10 ^ 12 * |(s : ℝ) / natScale|)
  have q := mul_nonneg p t0
  refine le_trans ?_ z
  rw [main_shift] at a
  rw [← abs_of_pos x0, ← abs_mul, abs_of_pos x0] at c
  rw [← abs_of_pos (front_pos T), ← abs_mul, abs_of_pos (front_pos T)] at d
  unfold main at *
  rw [abs_le] at a c d ⊢
  constructor <;> nlinarith [a.1, a.2, c.1, c.2, d.1, d.2]
end Graupel.Proof.Head.Win
