import LowerBounds.Reject.Widths.Proof.Dither
import LowerBounds.Reject.Check.Proof.Any
/-! # Equal widths are best for boxes: assembly -/
noncomputable section
namespace LowerBounds.Reject.Widths
open MeasureTheory Set Function Finset LowerBounds.Reject LowerBounds.Reject.Check
open scoped ENNReal

theorem realFactor_nonneg {T : ℕ} {β : ℝ} {x : Fin T → ℝ} (h : ∀ j, 0 ≤ x j + β) (r : ℝ) : 0 ≤ realFactor β x r :=
  mul_nonneg (prod_nonneg fun j _ => inv_nonneg.2 (by linarith [h j])) ENNReal.toReal_nonneg

/-- The integer factor at a common shift lies under the factor of equal widths. -/
theorem boxFactorAt_le_equal {T : ℕ} (a : Fin T → ℕ) (b : ℕ) (h : ∀ j, b < a j) :
    (boxFactorAt a fun _ => b).toReal ≤ equalFactor a b :=
  (boxBelowReal_holds T a b h).trans (equalWidthsBest_holds T b _ _ (Nat.cast_nonneg b) fun j =>
    sub_pos.2 (by exact_mod_cast h j))

theorem le_equal_pow {T : ℕ} (a : Fin T → ℕ) (b : ℕ) (h : ∀ j, b < a j) {p : ℝ≥0∞}
    (hp : p ≤ boxFactorAt a (fun _ => b) ^ 1280) : p.toReal ≤ equalFactor a b ^ 1280 := by
  have hb := boxFactorAt_ne_top a (fun _ : Fin T => b) fun j => by have := h j; omega
  refine (ENNReal.toReal_mono (ENNReal.pow_ne_top hb) hp).trans ?_
  rw [ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (boxFactorAt_le_equal a b h) 1280

theorem boxEqualWidths_holds : BoxEqualWidths := by
  intro T c κ η a acc hc hs ha hacc hkf hl
  have h1 := (localIsBest _ _ _ T (fun j => boxParty c (κ j) (a j)) Verifies).1 acc hacc hkf hl
  rw [boxExact T c κ (fun _ => η) a hc hs (fun j => by have := ha j; omega), boxFactorAtLargest_holds] at h1
  exact le_equal_pow a _ ha h1

theorem boxErrorEqualWidths_holds : BoxErrorEqualWidths := fun D T g a b π ε hg hb =>
  le_equal_pow a b hb (boxErrorAndCheck_holds D T g a _ π ε hg)

end LowerBounds.Reject.Widths
