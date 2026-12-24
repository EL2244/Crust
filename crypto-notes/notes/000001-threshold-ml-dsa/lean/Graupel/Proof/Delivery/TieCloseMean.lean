import Graupel.Proof.Delivery.TieCloseLaw
open Graupel.Proof Graupel.Proof.Flood
/-! # Graupel: a divergence of order 2 bounds a difference of means, and the cost of one coefficient -/
noncomputable section
namespace Graupel.Luck.Close
open Classical Finset Function Common Real
open Common (avg)
open Graupel.Proof.Flood (Div three)
open scoped ENNReal

/-- The sum of |P - Q| is at most the square root of exp x - 1 when the divergence of order 2 is at most x. -/
theorem sum_abs_le {β : Type} [Fintype β] {P Q : PMF β} {x : ℝ} (h : Flood.Div 2 P Q x) :
    ∑ b, |(P b).toReal - (Q b).toReal| ≤ √(exp x - 1) := by
  set p : β → ℝ := fun b => (P b).toReal with hp
  set q : β → ℝ := fun b => (Q b).toReal with hq
  have p0 (b) : 0 ≤ p b := ENNReal.toReal_nonneg
  have q0 (b) : 0 ≤ q b := ENNReal.toReal_nonneg
  have one {R : PMF β} : ∑ b, (R b).toReal = 1 := by
    have t := R.tsum_coe
    rw [tsum_fintype] at t
    rw [← ENNReal.toReal_sum fun b _ => R.apply_ne_top b, t, ENNReal.toReal_one]
  have off (b) (hb : q b = 0) : p b = 0 := by
    have z : Q b = 0 := ((ENNReal.toReal_eq_zero_iff _).1 hb).resolve_right (Q.apply_ne_top b)
    simp only [hp, Div.zero (by norm_num) h z, ENNReal.toReal_zero]
  have term (b) : P b ^ (2 : ℝ) * Q b ^ (1 - 2 : ℝ) * (1 : β → ℝ≥0∞) b =
      ENNReal.ofReal (if q b = 0 then 0 else p b ^ 2 / q b) := by
    rw [Pi.one_apply, mul_one]
    by_cases hb : q b = 0
    · have z : P b = 0 := ((ENNReal.toReal_eq_zero_iff _).1 (off b hb)).resolve_right (P.apply_ne_top b)
      rw [if_pos hb, z, ENNReal.zero_rpow_of_pos two_pos, zero_mul, ENNReal.ofReal_zero]
    · have qpos : 0 < q b := lt_of_le_of_ne (q0 b) (Ne.symm hb)
      rw [if_neg hb, ← ENNReal.ofReal_toReal (P.apply_ne_top b), ← ENNReal.ofReal_toReal (Q.apply_ne_top b),
        ENNReal.ofReal_rpow_of_nonneg (p0 b) two_pos.le, ENNReal.ofReal_rpow_of_pos qpos, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (1 - 2 : ℝ) = -1 by norm_num, rpow_neg_one, rpow_two, div_eq_mul_inv]
  have mom : ∑ b, (if q b = 0 then 0 else p b ^ 2 / q b) ≤ exp x := by
    have hm := h
    simp only [Flood.Div, Hop.moment] at hm
    rw [tsum_fintype] at hm
    simp only [term] at hm
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by split_ifs <;> positivity, show (2 - 1 : ℝ) * x = x by ring] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (exp_pos x).le).1 hm
  have split : ∑ b, (if q b = 0 then 0 else (p b - q b) ^ 2 / q b) =
      ∑ b, (if q b = 0 then 0 else p b ^ 2 / q b) - 2 * ∑ b, p b + ∑ b, q b := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : q b = 0
    · rw [if_pos hb, if_pos hb, off b hb, hb]; ring
    · rw [if_neg hb, if_neg hb]; field_simp; ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun b => if q b = 0 then 0 else |p b - q b| / √(q b)) fun b => √(q b)
  have lhs : ∑ b, (if q b = 0 then 0 else |p b - q b| / √(q b)) * √(q b) = ∑ b, |p b - q b| := by
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : q b = 0
    · rw [if_pos hb, zero_mul, off b hb, hb, sub_zero, abs_zero]
    · rw [if_neg hb, div_mul_cancel₀ _ (sqrt_ne_zero'.2 (lt_of_le_of_ne (q0 b) (Ne.symm hb)))]
  have f2 : ∑ b, (if q b = 0 then 0 else |p b - q b| / √(q b)) ^ 2 = ∑ b, (if q b = 0 then 0 else (p b - q b) ^ 2 / q b) := by
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : q b = 0
    · rw [if_pos hb, if_pos hb]; ring
    · rw [if_neg hb, if_neg hb, div_pow, sq_abs, sq_sqrt (q0 b)]
  have g2 : ∑ b, √(q b) ^ 2 = 1 := by simp only [sq_sqrt (q0 _)]; exact one
  rw [lhs, f2, g2, mul_one, split, one, one] at cs
  have nn : 0 ≤ ∑ b, |p b - q b| := sum_nonneg fun _ _ => abs_nonneg _
  calc ∑ b, |p b - q b| = √((∑ b, |p b - q b|) ^ 2) := (sqrt_sq nn).symm
    _ ≤ √(exp x - 1) := sqrt_le_sqrt (by linarith)

theorem avg_eq {β : Type} [Fintype β] (P : PMF β) {φ : β → ℝ≥0∞} (hφ : ∀ b, φ b ≤ 1) :
    avg P φ = ENNReal.ofReal (∑ b, (P b).toReal * (φ b).toReal) := by
  rw [avg, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity]
  refine sum_congr rfl fun b _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top b),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ b))]
theorem mean_side {β : Type} [Fintype β] {P Q : PMF β} {φ : β → ℝ≥0∞} (hφ : ∀ b, φ b ≤ 1) {D : ℝ}
    (h : ∑ b, |(P b).toReal - (Q b).toReal| ≤ D) : avg P φ ≤ avg Q φ + ENNReal.ofReal D := by
  have D0 : 0 ≤ D := (sum_nonneg fun _ _ => abs_nonneg _).trans h
  rw [avg_eq P hφ, avg_eq Q hφ, ← ENNReal.ofReal_add (sum_nonneg fun b _ => by positivity) D0]
  refine ENNReal.ofReal_le_ofReal ?_
  have f1 (b) : (φ b).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hφ b)
  have e : ∑ b, (P b).toReal * (φ b).toReal - ∑ b, (Q b).toReal * (φ b).toReal ≤ ∑ b, |(P b).toReal - (Q b).toReal| := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun b _ => ?_
    rw [← sub_mul]
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le (by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact mul_le_of_le_one_right (abs_nonneg _) (f1 b)))
  linarith
theorem mean_close {β : Type} [Fintype β] {P Q : PMF β} {x : ℝ} (h : Flood.Div 2 P Q x) (φ : β → ℝ≥0∞) (hφ : ∀ b, φ b ≤ 1) :
    avg P φ ≤ avg Q φ + ENNReal.ofReal (√(exp x - 1)) ∧ avg Q φ ≤ avg P φ + ENNReal.ofReal (√(exp x - 1)) := by
  have s := sum_abs_le h
  refine ⟨mean_side hφ s, mean_side hφ ((sum_congr rfl fun b _ => abs_sub_comm _ _).trans_le s)⟩

/-- The cost of one coefficient of the wide or narrow part. -/
theorem cost_le (d : NoiseDraw) (hd : d = .wide ∨ d = .narrow) {η : ℕ} (h1 : 1 ≤ η) (h : η ≤ 128) (x : ℝ) :
    cost d η x ≤ 1 / 2 ^ 88 + x ^ 2 / 2 ^ 7 := by
  have s1 : (1314 : ℝ) ≤ NoiseDraw.deviation d := by
    have := (Round.table d).1
    rcases hd with rfl | rfl <;> norm_num [NoiseDraw.least] at this ⊢ <;> linarith
  have k : (2 : ℝ) ^ Round.within2 d ≤ 1.34 / 2 ^ 96 := by
    rcases hd with rfl | rfl
    · refine (Flood.two_le (x := Round.within2 .wide) (-97) 41 100 1.3287 (by norm_num [Round.within2]) (by norm_num) (by norm_num)
        (by norm_num)).trans ?_
      norm_num
    · refine (Flood.two_le (x := Round.within2 .narrow) (-96) 21 50 1.338 (by norm_num [Round.within2]) (by norm_num) (by norm_num)
        (by norm_num)).trans ?_
      norm_num
  have r := Flood.wide_sum (s := NoiseDraw.deviation d) (by linarith)
  have e := Flood.wide_edge (s := NoiseDraw.deviation d) (by linarith)
  have xs : 16384 * x ^ 2 / (2 * NoiseDraw.deviation d ^ 2) ≤ x ^ 2 * (16384 / (2 * 1314 ^ 2)) := by
    rw [mul_div_assoc', mul_comm (x ^ 2)]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  have ηk : (η : ℝ) * 2 ^ Round.within2 d ≤ 128 * (1.34 / 2 ^ 96) :=
    mul_le_mul (by exact_mod_cast h) k (by positivity) (by norm_num)
  have hB : x ^ 2 * (16384 / (2 * 1314 ^ 2)) * (1 + 1 / 4096) ≤ x ^ 2 / 2 ^ 7 := by
    rw [mul_assoc, div_eq_mul_one_div (x ^ 2)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg x)
  unfold cost three
  have hA : (128 * (1.34 / 2 ^ 96) + 8193 * (1 / 2 ^ 200) ^ 2 + 2.001 * (1 / 2 ^ 250) : ℝ) * (1 + 1 / 4096) ≤ 1 / 2 ^ 88 := by
    norm_num
  nlinarith [ηk, r, e, xs, hA, hB]
end Graupel.Luck.Close
