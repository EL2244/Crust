import LowerBounds.Reject.Widths.Proof.Layer
/-! # Two uniforms

The sum of two uniforms on `[-a, a]` and `[-b, b]` falls in `(-l, l)` on an area of
`4ab - (a + b - l)₊² + (|a - b| - l)₊²`. With the product `ab` fixed, widths nearer each other give a larger area for
every `l`. -/
noncomputable section
namespace LowerBounds.Reject.Widths
open MeasureTheory Set Function intervalIntegral
open scoped ENNReal

/-- The positive part. -/
def ramp (z : ℝ) : ℝ := max z 0

theorem continuous_ramp : Continuous ramp := continuous_id.max continuous_const

theorem integral_ramp {p q : ℝ} (c : ℝ) (hpq : p ≤ q) :
    ∫ t in p..q, ramp (t + c) = (ramp (q + c) ^ 2 - ramp (p + c) ^ 2) / 2 := by
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun t => ramp (t + c)) volume u v := fun u v =>
    (continuous_ramp.comp (continuous_id.add continuous_const)).intervalIntegrable u v
  rcases le_total (q + c) 0 with h1 | h1
  · have : ∫ t in p..q, ramp (t + c) = ∫ t in p..q, (0 : ℝ) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hpq] at ht
      simp only [ramp]; exact max_eq_right (by linarith [ht.2])
    rw [this, intervalIntegral.integral_zero]
    simp only [ramp, max_eq_right h1, max_eq_right (show p + c ≤ 0 by linarith)]; ring
  rcases le_total 0 (p + c) with h2 | h2
  · have : ∫ t in p..q, ramp (t + c) = ∫ t in p..q, (t + c) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hpq] at ht
      simp only [ramp]; exact max_eq_left (by linarith [ht.1])
    rw [this, integral_add intervalIntegral.intervalIntegrable_id intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const]
    simp only [ramp, max_eq_left h1, max_eq_left h2, smul_eq_mul]; ring
  · rw [← integral_add_adjacent_intervals (hi p (-c)) (hi (-c) q)]
    have e1 : ∫ t in p..(-c), ramp (t + c) = ∫ t in p..(-c), (0 : ℝ) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [ramp]; exact max_eq_right (by linarith [ht.2])
    have e2 : ∫ t in (-c)..q, ramp (t + c) = ∫ t in (-c)..q, (t + c) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [ramp]; exact max_eq_left (by linarith [ht.1])
    rw [e1, e2, intervalIntegral.integral_zero, integral_add intervalIntegral.intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
    simp only [ramp, max_eq_left h1, max_eq_right h2, smul_eq_mul]; ring

theorem wlen_ramp {b l : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l) (t : ℝ) :
    max (wlen b l t) 0 = ramp (t + (b + l)) - ramp (t + (b - l)) - ramp (t + (-b + l)) + ramp (t + (-b - l)) := by
  simp only [wlen, ramp, min_def, max_def]
  split_ifs <;> linarith

/-- The area in closed form. -/
def pairArea (a b l : ℝ) : ℝ := 4 * a * b - ramp (a + b - l) ^ 2 + ramp (|a - b| - l) ^ 2

theorem ramp_eq (z : ℝ) : ramp z = (z + |z|) / 2 := by
  unfold ramp
  rcases le_total 0 z with h | h
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right h, abs_of_nonpos h]; ring

theorem ramp_sq_sub (z : ℝ) : ramp z ^ 2 - ramp (-z) ^ 2 = z * |z| := by
  rw [ramp_eq, ramp_eq, abs_neg]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_nonpos h]; ring

theorem pairArea_abs {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    ((a + b + l) * |a + b + l| + (a - b - l) * |a - b - l| - (a + b - l) * |a + b - l| - (a - b + l) * |a - b + l|) / 2
      = pairArea a b l := by
  rw [pairArea, ramp_eq, ramp_eq, abs_of_nonneg (show 0 ≤ a + b + l by linarith)]
  rcases lt_or_ge 0 (a - b) with h4 | h4
  · rw [abs_of_pos h4]
    rcases lt_or_ge 0 (a - b - l) with h1 | h1 <;> rcases lt_or_ge 0 (a + b - l) with h2 | h2 <;>
      rcases lt_or_ge 0 (a - b + l) with h3 | h3 <;>
      simp (disch := assumption) only [abs_of_pos, abs_of_nonpos] <;>
      first | ring1 | (exfalso; linarith)
  · rw [abs_of_nonpos h4, show -(a - b) - l = -(a - b + l) by ring, abs_neg]
    rcases lt_or_ge 0 (a - b - l) with h1 | h1 <;> rcases lt_or_ge 0 (a + b - l) with h2 | h2 <;>
      rcases lt_or_ge 0 (a - b + l) with h3 | h3 <;>
      simp (disch := assumption) only [abs_of_pos, abs_of_nonpos] <;>
      first | ring1 | (exfalso; linarith)

theorem integral_wlen {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) :
    ∫ t in (-a)..a, max (wlen b l t) 0 = pairArea a b l := by
  have hi : ∀ c : ℝ, IntervalIntegrable (fun t => ramp (t + c)) volume (-a) a := fun c =>
    (continuous_ramp.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  simp only [wlen_ramp hb hl]
  rw [integral_add (((hi _).sub (hi _)).sub (hi _)) (hi _), integral_sub ((hi _).sub (hi _)) (hi _),
    integral_sub (hi _) (hi _)]
  rw [integral_ramp _ (show -a ≤ a by linarith), integral_ramp _ (show -a ≤ a by linarith),
    integral_ramp _ (show -a ≤ a by linarith), integral_ramp _ (show -a ≤ a by linarith), ← pairArea_abs ha hb hl]
  rw [show -a + (b + l) = -(a - b - l) by ring, show a + (-b - l) = a - b - l by ring,
    show -a + (-b - l) = -(a + b + l) by ring, show a + (b + l) = a + b + l by ring,
    show a + (b - l) = a + b - l by ring, show -a + (-b + l) = -(a + b - l) by ring,
    show a + (-b + l) = a - b + l by ring, show -a + (b - l) = -(a - b + l) by ring]
  linarith [ramp_sq_sub (a + b + l), ramp_sq_sub (a - b - l), ramp_sq_sub (a + b - l), ramp_sq_sub (a - b + l)]

end LowerBounds.Reject.Widths
