import Mathlib
import Model.Skel.Base
/-! The weights of a finite list of rational weights, as extended reals. -/
namespace Bridge
open Skel Classical
variable {β : Type}

/-- The chance of x, and at none the mass that the list lacks. -/
noncomputable def weight (d : Skel.Dist β) : Option β → ENNReal
  | some x => .ofReal (d.Pr (· = x))
  | none => .ofReal (1 - d.mass)

theorem tsum_weight (d : Skel.Dist β) {f : β → ℚ} (hf : ∀ x, 0 ≤ f x) :
    ∑' x, weight d (some x) * .ofReal (f x) = .ofReal (d.E f) := by
  obtain ⟨l, nn, le⟩ := d
  simp only [weight, Dist.Pr, Dist.E]
  clear le
  induction l with
  | nil => simp
  | cons a l ih =>
    have h0 := nn a (.head _)
    have h1 {g : β → ℚ} (hg : ∀ x, 0 ≤ g x) : (0 : ℝ) ≤ (lsum l fun p => p.2 * g p.1 : ℚ) :=
      Rat.cast_nonneg.2 (lsum_nonneg fun p hp => mul_nonneg (nn p (.tail _ hp)) (hg _))
    have h2 {g : β → ℚ} (hg : ∀ x, 0 ≤ g x) : ENNReal.ofReal (lsum (a :: l) fun p => p.2 * g p.1 : ℚ) =
        .ofReal (a.2 * g a.1 : ℚ) + .ofReal (lsum l fun p => p.2 * g p.1 : ℚ) := by
      rw [lsum_cons, Rat.cast_add, ENNReal.ofReal_add (Rat.cast_nonneg.2 (mul_nonneg h0 (hg _))) (h1 hg)]
    have h3 (x : β) := h2 (g := fun y => ind (decide (y = x))) fun _ => ind_nonneg _
    simp only [h3, add_mul]
    rw [ENNReal.tsum_add, ih fun p hp => nn p (.tail _ hp), h2 hf, tsum_eq_single a.1 fun x hx => by simp [hx.symm]]
    simp [ENNReal.ofReal_mul (Rat.cast_nonneg.2 h0 : (0 : ℝ) ≤ a.2)]

theorem tsum_option (f : Option β → ENNReal) : ∑' x, f x = f none + ∑' x, f (some x) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} β).symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable, add_comm]
  simp

theorem hasSum_weight (d : Skel.Dist β) : HasSum (weight d) 1 := by
  have h := tsum_weight d (f := fun _ => 1) fun _ => zero_le_one
  simp only [Rat.cast_one, ENNReal.ofReal_one, mul_one] at h
  have a : (0 : ℝ) ≤ d.mass := Rat.cast_nonneg.2 d.mass_nonneg
  have b : (d.mass : ℝ) ≤ 1 := by exact_mod_cast d.mass_le_one
  convert ENNReal.summable.hasSum
  rw [tsum_option, h, weight, ← Dist.mass, ← ENNReal.ofReal_add (by linarith) a]
  simp

end Bridge
