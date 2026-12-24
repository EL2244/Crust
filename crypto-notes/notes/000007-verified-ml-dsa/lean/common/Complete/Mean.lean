import Problems.Filter.Prod
/-! A lower bound that is linear in V, outside a rare event, passes to the mean. -/
namespace MlDsa.Complete
open Skel Skel.Dist

theorem scale_le {z r δ x y : Rat} (hz : 0 ≤ z) (hr : 0 ≤ r) (h : x ≤ y) : z * (r * x - δ) ≤ z * (r * y - δ) := by
  have := Rat.mul_le_mul_of_nonneg_left h hr
  exact Rat.mul_le_mul_of_nonneg_left (by grind) hz
theorem mean_ge {α : Type} {d : Dist α} (hd : d.mass = 1) {z r δ top k m η : Rat} (hz : 0 ≤ z) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hk : 0 ≤ k)
    (ht : top ≤ 1) {V P : α → Rat} {bad : α → Bool} (hV : ∀ a, 0 ≤ V a) (hP : ∀ a, 0 ≤ P a)
    (h : ∀ a, bad a = false → z * (r * (top - k * V a) - δ) ≤ P a) (mV : d.E V ≤ m) (mb : d.Pr bad ≤ η) :
    z * (r * (top - k * m - η) - δ) ≤ d.E P := by
  have one : ∀ a, z * (r * (top - (k * V a + ind (bad a))) - δ) ≤ P a := fun a => by
    cases c : bad a
    · rw [ind_false, Rat.add_zero]; exact h a c
    · have := Rat.mul_nonneg hk (hV a)
      have := Rat.mul_nonneg hz hδ
      refine Rat.le_trans (Rat.le_trans (scale_le (y := 0) hz hr ?_) ?_) (hP a)
      · rw [ind_true]; grind
      · grind
  have := Rat.mul_le_mul_of_nonneg_left mV hk
  refine Rat.le_trans (scale_le (y := top - (k * d.E V + d.Pr bad)) hz hr (by grind)) (Rat.le_trans (le_of_eq' ?_) (E_mono _ one))
  rw [E_mul_left, E_sub, E_mul_left, E_sub, E_add, E_mul_left, Problems.PF.E_one hd, Problems.PF.E_one hd, Pr]
theorem pr_or {α : Type} (d : Dist α) (p p' : α → Bool) : d.Pr (fun a => p a || p' a) ≤ d.Pr p + d.Pr p' := by
  rw [Pr, Pr, Pr, ← E_add]
  refine E_mono _ fun a => ?_
  cases p a <;> cases p' a <;> simp only [Bool.or_true, Bool.or_false, ind_true, ind_false] <;> grind
theorem sub_sub' (a b c : Rat) : a - b - c = a - (b + c) := by grind
end MlDsa.Complete
