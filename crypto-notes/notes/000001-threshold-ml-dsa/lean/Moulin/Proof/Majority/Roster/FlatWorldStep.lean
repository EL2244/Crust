import Mathlib
noncomputable section
namespace Moulin.Engine.Maj.Sides
open Classical Finset Function
variable {β γ : Type}

theorem forall₂_get {R : β → γ → Prop} {l l'} (h : List.Forall₂ R l l') {c : ℕ} {a} (e : l[c]? = some a) : ∃ b, l'[c]? = some b ∧ R a b := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have hc' := h.length_eq ▸ hc
  exact ⟨l'[c], List.getElem?_eq_getElem hc', h.get hc hc'⟩
theorem forall₂_set {R : β → γ → Prop} {l l'} (h : List.Forall₂ R l l') (c : ℕ) {a b} (r : R a b) : List.Forall₂ R (l.set c a) (l'.set c b) := by
  induction h generalizing c with
  | nil => exact .nil
  | cons x y ih => cases c; exacts [.cons r y, .cons x (ih _)]
theorem forall₂_set_left {R : β → γ → Prop} {l l'} (h : List.Forall₂ R l l') {c : ℕ} {a₀ a} (e : l[c]? = some a₀) (r : ∀ b, R a₀ b → R a b) :
    List.Forall₂ R (l.set c a) l' := by
  obtain ⟨b, hb, x⟩ := forall₂_get h e
  have := forall₂_set h c (r b x)
  rwa [show l'.set c b = l' from by obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hb; simp] at this

end Moulin.Engine.Maj.Sides
