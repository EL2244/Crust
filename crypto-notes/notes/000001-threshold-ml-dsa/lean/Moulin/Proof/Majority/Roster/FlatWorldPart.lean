import Moulin.Proof.Majority.Roster.FlatPlanWorld
noncomputable section
namespace Moulin.Engine.Maj.Sides
open Classical Finset Function
variable {G : Setup} {β γ : Type}

def Ren (f : Task G → Option (Task G)) : Prop :=
  (∀ t t', f t = some t' → ∃ n, t' = renum t n) ∧ ∀ t₁ t₂ u, f t₁ = some u → f t₂ = some u → t₁ = t₂
theorem on_some {aim : Aim G} {s t t'} : aim.on s t = some t' ↔ aim t = some (s, t') := by
  unfold Aim.on
  rcases aim t with _ | ⟨b, y⟩
  · simp
  · by_cases e : b = s <;> simp [e]
theorem on_other {aim : Aim G} {s s' t t'} (h : aim t = some (s, t')) (e : s' ≠ s) : aim.on s' t = none := by
  simp [Aim.on, h, e.symm]
theorem Renames.ren {aim : Aim G} (h : Renames aim) (s) : Ren (aim.on s) :=
  ⟨fun t _ e => h.1 t _ (on_some.1 e), fun _ _ _ e e' => h.2 _ _ _ (on_some.1 e) (on_some.1 e')⟩
theorem find?_rel {R : β → γ → Prop} {l l'} (h : List.Forall₂ R l l') {p : β → Bool} {p' : γ → Bool} (e : ∀ a b, R a b → p' b = p a) :
    (l.find? p = none ∧ l'.find? p' = none) ∨ ∃ a b, R a b ∧ p a ∧ l.find? p = some a ∧ l'.find? p' = some b := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b _ _ r _ ih =>
    cases ha : p a
    · simpa [List.find?_cons, ha, e a b r] using ih
    · exact .inr ⟨a, b, r, ha, by simp [ha], by simp [ha, e a b r]⟩
end Moulin.Engine.Maj.Sides
