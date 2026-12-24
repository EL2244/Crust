import Ml87.Glaze.Centred.Game.Proof.Fixed.TailRows
import Glaze.Game.Proof.Fixed.TailChain
import Ml87.Glaze.Centred.Game.Proof.Fixed.ScoreProgram
-- A copy of `Glaze.Centred.Game.Proof.Fixed.TailLog` at the constants of ML-DSA-87.
/-! # The series of the binary logarithm, checked by the derivative of a longer series -/
noncomputable section
namespace Glaze.Game.Fixed.Tail
open Real Set Spec

/-- A polynomial at 125 bits. -/
def real (a : List ℤ) (w : ℝ) : ℝ := ev a w / 2 ^ 125
theorem real_der (a : List ℤ) (w : ℝ) : HasDerivAt (real a) (real (der a) w) w := (ev_der a).div_const _
theorem real_int (a : List ℤ) : real a 2 = evInt a 2 / 2 ^ 125 ∧ real a (-2) = evInt a (-2) / 2 ^ 125 := by
  rw [← ev_int, ← ev_int]; push_cast; exact ⟨rfl, rfl⟩

def logFix : List ℤ := [
  314263, 1130, -1295, -658, 1559, 1922, -1094, -1598, -7, 1279, -1169, -257, 1021, -713, 756, -1158, -804, -1426, -764, -1925, 1013, -537, -1570,
  420, 1411, 660, 1823, -1284, -406, 867, -824, -519, 609719601356, -101441304342, 16892676954, -2815515866, 469647648, -78400992, 13097497, -2189555]
theorem log_fits : let a := inPowers (plus (times (2 ^ 12) logTable) logFix)
    evInt a 2 = 0 ∧ weight (inBasis (der a)) ≤ 2 ^ 125 ∧ weight (inBasis (plus [2 ^ 265] (times lnTwo (mul [6, 1] (der a))))) ≤ 2 ^ 172 ∧
    weight logFix ≤ 171 * 2 ^ 32 ∧ logTable.length = 32 := by decide +kernel

set_option exponentiation.threshold 300 in
theorem log_near (t : ℤ) (h : |(t : ℝ) / 2 ^ 112| ≤ 1) : |chebyshev logTable t / 2 ^ 112 + logb 2 ((3 + t / 2 ^ 112) / 4)| ≤ 11 / 2 ^ 88 := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := log_fits
  have a := chebyshev_near logTable h
  have b := (abs_series_le logFix h).trans (Int.cast_le.2 f4)
  have e := ev_inPowers (w := 2 * (t / 2 ^ 112)) (plus (times (2 ^ 12) logTable) logFix)
  rw [mul_div_cancel_left₀ _ two_ne_zero, series_plus, series_times] at e
  generalize inPowers _ = p at *
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have c := near_of_slope (f := fun w => real p w + log ((6 + w) / 8) / log 2) (f' := fun w => real (der p) w + 1 / 8 / ((6 + w) / 8) / log 2)
    (a := -2) (b := 2) (C := 2⁻¹ ^ 94) (x := 2) (y := 2 * (t / 2 ^ 112)) (fun w hw => by
      have w0 : 4 ≤ 6 + w := by linarith [hw.1]
      have l := log_two_gt_d9
      refine ⟨(real_der p w).add (((((hasDerivAt_id' w).const_add 6).div_const 8).log (by positivity)).div_const _), ?_⟩
      have r := abs_le.1 (ev_le f3 hw)
      have s : |(6 + w) * ev (der p) w| ≤ 8 * 2 ^ 125 := by
        rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith [hw.2]⟩) (by exact_mod_cast ev_le f2 hw) (abs_nonneg _) (by norm_num)
      have u : |log 2 - lnTwo / 2 ^ 140| ≤ 2 / 2 ^ 140 := by
        rw [abs_le, lnTwo]; push_cast; constructor <;> linarith [Score.log_two_mem.1, Score.log_two_mem.2]
      have v := mul_le_mul u s (abs_nonneg _) (by positivity)
      have m := mul_le_mul w0 l.le (by norm_num) (by linarith)
      simp only [ev_plus, ev_times, ev_mul, ev] at r
      push_cast at r
      rw [← abs_mul, abs_le] at v
      rw [real, show ev (der p) w / 2 ^ 125 + 1 / 8 / ((6 + w) / 8) / log 2 = (1 + log 2 * ((6 + w) * ev (der p) w) / 2 ^ 125) / ((6 + w) * log 2) by
        field_simp; ring, abs_div, abs_of_pos (show 0 < (6 + w) * log 2 by positivity), div_le_iff₀ (by positivity), abs_le]
      constructor <;> linarith [r.1, r.2, v.1, v.2]) (by norm_num) ⟨by linarith, by linarith⟩
  rw [(real_int p).1, f1, real, e, show (6 + 2 * ((t : ℝ) / 2 ^ 112)) / 8 = (3 + t / 2 ^ 112) / 4 by ring, ← logb,
    abs_of_nonpos (show 2 * ((t : ℝ) / 2 ^ 112) - 2 ≤ 0 by linarith), show ((6 + 2) / 8 : ℝ) = 1 by norm_num, log_one, zero_div] at c
  rw [f5] at a
  push_cast at a b c
  rw [abs_le] at a b c ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end Glaze.Game.Fixed.Tail
