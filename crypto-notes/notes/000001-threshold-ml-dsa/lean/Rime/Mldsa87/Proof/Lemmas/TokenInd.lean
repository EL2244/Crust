import Rime.Proof.Lemmas.Binding.Defs

open scoped ENNReal Classical

namespace Rime.Lemmas.Binding

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> simp
theorem ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h

theorem Ex_zero {α : Type*} (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a = 0) : Ex p f = 0 := by
  rw [show f = fun _ => 0 from funext h, Ex_const]

end Rime.Lemmas.Binding
