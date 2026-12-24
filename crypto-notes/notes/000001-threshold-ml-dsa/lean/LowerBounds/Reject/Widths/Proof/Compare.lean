import LowerBounds.Reject.Widths.Proof.Pair
/-! # Two widths moved toward each other

With the product of two widths fixed, moving them toward each other raises the area of every centred slab, and
`mass` of two coordinates is that area. -/
noncomputable section
namespace LowerBounds.Reject.Widths
open MeasureTheory Set Function intervalIntegral
open scoped ENNReal

/-- A quadratic with leading coefficient `-1` that is nonnegative at two points is nonnegative between them. -/
theorem quad_nonneg {B C α β l : ℝ} (hα : α ≤ l) (hβ : l ≤ β) (h1 : 0 ≤ -α ^ 2 + B * α + C)
    (h2 : 0 ≤ -β ^ 2 + B * β + C) : 0 ≤ -l ^ 2 + B * l + C := by
  rcases eq_or_lt_of_le (hα.trans hβ) with h | h
  · have : l = α := le_antisymm (h ▸ hβ) hα
    subst this; exact h1
  · have key : (β - α) * (-l ^ 2 + B * l + C) =
        (β - l) * (-α ^ 2 + B * α + C) + (l - α) * (-β ^ 2 + B * β + C) + (β - α) * ((l - α) * (β - l)) := by ring
    have hp : 0 ≤ (β - α) * (-l ^ 2 + B * l + C) := by
      rw [key]
      have := sub_nonneg.2 hα; have := sub_nonneg.2 hβ; have := sub_nonneg.2 h.le
      positivity
    exact (mul_nonneg_iff_of_pos_left (sub_pos.2 h)).1 hp

/-- The core inequality, in the sum `S` and the gap `D` of the two widths. -/
theorem ramp_core {S D S' D' l : ℝ} (hl : 0 ≤ l) (h0 : 0 ≤ D') (hD : D' ≤ D) (hS : S' ≤ S) (hDS' : D' ≤ S')
    (hDS : D ≤ S) (he : S ^ 2 - D ^ 2 = S' ^ 2 - D' ^ 2) (hd : S - D ≤ S' - D') :
    ramp (S' - l) ^ 2 - ramp (D' - l) ^ 2 ≤ ramp (S - l) ^ 2 - ramp (D - l) ^ 2 := by
  simp only [ramp]
  rcases le_total S l with hA | hA
  · rw [max_eq_right (by linarith : S' - l ≤ 0), max_eq_right (by linarith : D' - l ≤ 0),
      max_eq_right (by linarith : S - l ≤ 0), max_eq_right (by linarith : D - l ≤ 0)]
  rcases le_total S' l with hB | hB
  · rw [max_eq_right (by linarith : S' - l ≤ 0), max_eq_right (by linarith : D' - l ≤ 0), max_eq_left (by linarith : 0 ≤ S - l)]
    rcases le_total D l with hD2 | hD2
    · rw [max_eq_right (by linarith : D - l ≤ 0)]; nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ D - l)]; nlinarith
  rw [max_eq_left (by linarith : 0 ≤ S' - l), max_eq_left (by linarith : 0 ≤ S - l)]
  rcases le_total l D' with hC | hC
  · rw [max_eq_left (by linarith : 0 ≤ D' - l), max_eq_left (by linarith : 0 ≤ D - l)]
    nlinarith [mul_nonneg hl (sub_nonneg.2 hd)]
  rw [max_eq_right (by linarith : D' - l ≤ 0)]
  rcases le_total l D with hC2 | hC2
  · rw [max_eq_left (by linarith : 0 ≤ D - l)]
    have g0 : 0 ≤ -D' ^ 2 + 2 * (S' + D - S) * D' + (S ^ 2 - D ^ 2 - S' ^ 2) := by
      nlinarith [mul_nonneg h0 (show 0 ≤ S' - D' + D - S by linarith)]
    have key : 0 ≤ -l ^ 2 + 2 * (S' + D - S) * l + (S ^ 2 - D ^ 2 - S' ^ 2) := by
      rcases le_total D S' with hE | hE
      · refine quad_nonneg hC hC2 g0 ?_
        nlinarith [mul_nonneg (show 0 ≤ S' - D by linarith) (show 0 ≤ S - S' by linarith)]
      · refine quad_nonneg hC hB g0 ?_
        nlinarith [mul_nonneg (show 0 ≤ S - D by linarith) (show 0 ≤ D - S' by linarith),
          mul_nonneg (show 0 ≤ S - D by linarith) (show 0 ≤ S - S' by linarith)]
    nlinarith
  · rw [max_eq_right (by linarith : D - l ≤ 0)]
    nlinarith [mul_nonneg (show 0 ≤ S' - l by linarith) (show 0 ≤ S - S' by linarith)]

/-- **Two widths moved toward each other.** With the product fixed and both new widths between the old ones, the
area of every centred slab does not fall. -/
theorem pairArea_le {a b a' b' l : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') (hp : a' * b' = a * b)
    (h1 : min a b ≤ a') (h2 : a' ≤ max a b) (hl : 0 ≤ l) : pairArea a b l ≤ pairArea a' b' l := by
  have hS : a' + b' ≤ a + b := by
    have k : (a + b - a' - b') * a' = (a - a') * (a' - b) := by linear_combination -1 * hp
    have hn : 0 ≤ (a - a') * (a' - b) := by
      rcases le_total a b with h | h
      · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
        exact mul_nonneg (by linarith) (by linarith)
    have := (mul_nonneg_iff_of_pos_right ha').1 (k ▸ hn)
    linarith
  have hq : (a' - b') ^ 2 ≤ (a - b) ^ 2 := by nlinarith
  have hDD : |a' - b'| ≤ |a - b| := sq_le_sq.1 hq
  have hD1 : |a - b| ≤ a + b := abs_le.2 ⟨by linarith, by linarith⟩
  have hD2 : |a' - b'| ≤ a' + b' := abs_le.2 ⟨by linarith, by linarith⟩
  have he : (a + b) ^ 2 - |a - b| ^ 2 = (a' + b') ^ 2 - |a' - b'| ^ 2 := by
    rw [sq_abs, sq_abs]; linear_combination -4 * hp
  have hd : a + b - |a - b| ≤ a' + b' - |a' - b'| := by
    by_contra hc
    push Not at hc
    have hpos : 0 < a + b + |a - b| := by have := abs_nonneg (a - b); linarith
    have e1 : (a + b - |a - b|) * (a + b + |a - b|) = (a' + b' - |a' - b'|) * (a' + b' + |a' - b'|) := by
      linear_combination he
    nlinarith [mul_lt_mul_of_pos_right hc hpos,
      mul_le_mul_of_nonneg_left (show a' + b' + |a' - b'| ≤ a + b + |a - b| by linarith)
        (show 0 ≤ a' + b' - |a' - b'| by linarith)]
  have core := ramp_core hl (abs_nonneg _) hDD hS hD2 hD1 he hd
  unfold pairArea
  nlinarith [core, hp]

end LowerBounds.Reject.Widths
