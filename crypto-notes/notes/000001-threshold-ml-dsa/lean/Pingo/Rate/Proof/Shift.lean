import Common.Tools.SpectrumTail

/-! # A small change of 128 values changes the weighted sum of mean and deviation of their squares by little -/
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
    stat 49 44.76 (fun k => f k ^ 2) = 49 * rms f ^ 2 + 44.76 * rms fun k => f k ^ 2 - rms f ^ 2 := by rw [rms_sq]; rfl

/-- Under the level `B²`, no value passes `0.503 B`. -/
theorem top_le {n : Fin 128 → ℝ} {B : ℝ} (B0 : 0 ≤ B) (h : stat 49 44.76 (fun k => n k ^ 2) ≤ B ^ 2) (k : Fin 128) :
    |n k| ≤ 0.503 * B := by
  rw [stat_sq] at h
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have := (abs_le.1 (abs_le_rms (fun k => n k ^ 2 - rms n ^ 2) k)).2
  have := rms_nonneg fun k => n k ^ 2 - rms n ^ 2
  rw [mul_pow]; nlinarith [sq_nonneg (rms n)]

/-- A common shift of at most 91 and an error of root mean square at most 10.4 cost 1,170 in the level. -/
theorem stat_shift {n e : Fin 128 → ℝ} {Δ B : ℝ} (n0 : ∀ k, 0 ≤ n k) (hΔ : |Δ| ≤ 91) (he : rms e ≤ 10.4) (B0 : 0 ≤ B)
    (h : stat 49 44.76 (fun k => n k ^ 2) ≤ B ^ 2) : stat 49 44.76 (fun k => (n k + Δ + e k) ^ 2) ≤ (B + 1170) ^ 2 := by
  have top := top_le B0 h
  rw [stat_sq] at h ⊢
  set μ := rms n
  set D := rms fun k => n k ^ 2 - μ ^ 2
  have μ0 : 0 ≤ μ := rms_nonneg _
  have e0 := rms_nonneg e
  have a1 : rms (fun k => n k + Δ + e k) ≤ μ + 101.4 := by
    have := rms_add (fun k => n k + Δ) e
    have := rms_add n fun _ => Δ
    have := rms_bound (f := fun _ => Δ) fun _ => hΔ
    linarith
  set s := rms fun k => n k - μ
  have s0 : 0 ≤ s := rms_nonneg _
  have a2 : s ^ 2 ≤ D := by
    have := dot_le (fun k => |n k ^ 2 - μ ^ 2|) fun _ => 1
    have e1 : rms (fun k => |n k ^ 2 - μ ^ 2|) = D := by simp only [rms, sq_abs, D]
    have e2 : rms (fun _ => 1) = 1 := by simp [rms]
    rw [e1, e2] at this
    rw [rms_sq, div_le_iff₀ (by norm_num)]
    refine (sum_le_sum fun k _ => ?_).trans (this.trans_eq (by ring))
    rw [mul_one, sq_sub_sq, abs_mul, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [n0 k, le_abs_self (n k + μ)], by linarith [le_abs_self (n k + μ)]⟩)
      (abs_nonneg _)
  have a3 : rms (fun k => (n k + Δ + e k) ^ 2 - rms (fun k => n k + Δ + e k) ^ 2) ≤ D + 182 * s + (1.006 * B + 300) * 10.4 := by
    rw [rms_sq]
    refine (rms_centre _ (μ ^ 2 + 2 * Δ * μ + Δ ^ 2)).trans ?_
    have e1 : ∀ k, (n k + Δ + e k) ^ 2 - (μ ^ 2 + 2 * Δ * μ + Δ ^ 2) =
      n k ^ 2 - μ ^ 2 + 2 * Δ * (n k - μ) + (2 * n k + 2 * Δ + e k) * e k := fun k => by ring
    simp only [e1]
    have b1 := rms_add (fun k => n k ^ 2 - μ ^ 2 + 2 * Δ * (n k - μ)) fun k => (2 * n k + 2 * Δ + e k) * e k
    have b2 := rms_add (fun k => n k ^ 2 - μ ^ 2) fun k => 2 * Δ * (n k - μ)
    have b3 := rms_mul (f := fun _ => 2 * Δ) (g := fun k => n k - μ) (a := 182) fun _ => by rw [abs_mul, abs_two]; linarith
    have b4 := rms_mul (f := fun k => 2 * n k + 2 * Δ + e k) (g := e) (a := 1.006 * B + 300) fun k => by
      have := abs_le.1 (top k); have := abs_le.1 hΔ; have := abs_le.1 (abs_le_rms e k)
      rw [abs_le]; constructor <;> linarith
    have b5 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1.006 * B + 300)
    linarith
  have a4 : 9937.2 * μ + 8146.32 * s ≤ 1870.5 * B := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [sq_nonneg (49 * 8146.32 * μ - 44.76 * 9937.2 * s), sq_nonneg μ, sq_nonneg s]
  have a5 := pow_le_pow_left₀ (rms_nonneg _) a1 2
  nlinarith
end Pingo.Rate
