import Ml87.Glaze.Common.Tools.SpectrumTail
-- A copy of `Pingo.Rate.Proof.Shift`, cut to what is used here.
/-! # The root mean square of 128 values, and the weighted sum of mean and deviation of their squares -/
noncomputable section
namespace Pingo.Rate
open Finset Real Common.Spectrum

/-- The root mean square. -/
def rms (f : Fin 128 → ℝ) : ℝ := √((∑ k, f k ^ 2) / 128)

theorem rms_nonneg (f : Fin 128 → ℝ) : 0 ≤ rms f := sqrt_nonneg _
theorem rms_sq (f : Fin 128 → ℝ) : rms f ^ 2 = (∑ k, f k ^ 2) / 128 := sq_sqrt (by positivity)
theorem rms_le {f : Fin 128 → ℝ} {a : ℝ} (h0 : 0 ≤ a) (h : ∑ k, f k ^ 2 ≤ 128 * a ^ 2) : rms f ≤ a :=
  sqrt_le_iff.2 ⟨h0, by linarith⟩
theorem dot_le (f g : Fin 128 → ℝ) : ∑ k, f k * g k ≤ 128 * (rms f * rms g) := by
  refine (abs_le_of_sq_le_sq' ((sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_) ?_).2
  · rw [mul_pow, mul_pow, rms_sq, rms_sq]; ring
  · have := rms_nonneg f; have := rms_nonneg g; positivity
theorem rms_add (f g : Fin 128 → ℝ) : rms (fun k => f k + g k) ≤ rms f + rms g := by
  refine rms_le (add_nonneg (rms_nonneg f) (rms_nonneg g)) ?_
  have := dot_le f g
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, rms_sq]
  linarith
theorem rms_mul {f g : Fin 128 → ℝ} {a : ℝ} (h : ∀ k, |f k| ≤ a) : rms (fun k => f k * g k) ≤ a * rms g := by
  have a0 := (abs_nonneg _).trans (h 0)
  refine rms_le (mul_nonneg a0 (rms_nonneg g)) ?_
  rw [mul_pow, rms_sq, show 128 * (a ^ 2 * ((∑ k, g k ^ 2) / 128)) = a ^ 2 * ∑ k, g k ^ 2 by ring, mul_sum]
  exact sum_le_sum fun k _ => by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (h k)).1 (abs_le.1 (h k)).2) (sq_nonneg _)
theorem rms_bound {f : Fin 128 → ℝ} {a : ℝ} (h : ∀ k, |f k| ≤ a) : rms f ≤ a := by
  simpa [rms] using rms_mul (g := fun _ => 1) h
theorem abs_le_rms (f : Fin 128 → ℝ) (k : Fin 128) : |f k| ≤ 11.314 * rms f := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (rms_nonneg f))
  have := single_le_sum (f := fun k => f k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)
  rw [mul_pow, rms_sq]; linarith [sq_nonneg (f k)]
/-- The mean is the centre with the least mean square. -/
theorem rms_centre (f : Fin 128 → ℝ) (c : ℝ) : rms (fun k => f k - (∑ i, f i) / 128) ≤ rms fun k => f k - c := by
  refine sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg ((∑ i, f i) / 128 - c)]

theorem stat_sq (f : Fin 128 → ℝ) :
    stat 60 54.9 (fun k => f k ^ 2) = 60 * rms f ^ 2 + 54.9 * rms fun k => f k ^ 2 - rms f ^ 2 := by rw [rms_sq]; rfl

/-- Under the level `B²`, no value passes `0.455 B`. -/
theorem top_le {n : Fin 128 → ℝ} {B : ℝ} (B0 : 0 ≤ B) (h : stat 60 54.9 (fun k => n k ^ 2) ≤ B ^ 2) (k : Fin 128) :
    |n k| ≤ 0.455 * B := by
  rw [stat_sq] at h
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have := (abs_le.1 (abs_le_rms (fun k => n k ^ 2 - rms n ^ 2) k)).2
  have := rms_nonneg fun k => n k ^ 2 - rms n ^ 2
  rw [mul_pow]; nlinarith [sq_nonneg (rms n)]

end Pingo.Rate
