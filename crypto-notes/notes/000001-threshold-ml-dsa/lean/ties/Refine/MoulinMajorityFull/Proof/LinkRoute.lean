import Refine.MoulinMajorityFull.Proof.WireField
open MoulinMajority
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {f : MoulinMajority.Field G} {w : wire.Name}

theorem FieldIs.kind_le (h : FieldIs t n kept c f) : c.kind.val ≤ 10 ∧ (c.kind.val = 2 → ∃ a b d e g, f = .echo a b d e g) ∧
    (c.kind.val = 8 → ∃ a b, f = .batched a b) := by
  obtain ⟨-, -, k⟩ := h
  cases f <;> first
    | exact k.elim
    | exact ⟨by have := k.1; omega, fun _ => ⟨_, _, _, _, _, rfl⟩, fun _ => by have := k.1; omega⟩
    | exact ⟨by have := k.1; omega, fun _ => by have := k.1; omega, fun _ => ⟨_, _, rfl⟩⟩
    | (have := k.1; (try split at this) <;> exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩)
theorem route_kind (h : c.kind.val ≤ 10) : (routeOf c = .Echo w → c.kind.val = 2) ∧ (routeOf c = .Spread w → c.kind.val = 8) := by
  rcases (by omega : c.kind.val < 8 ∨ c.kind.val = 8 ∨ c.kind.val = 9 ∨ c.kind.val = 10) with e | e | e | e
  · rw [routeOf_kind rfl e]
    generalize c.kind.val = k at e
    interval_cases k <;> simp [routeOfNat]
  · simp [routeOf_eight e, e]
  · simp [routeOf_nine e]
  · simp [routeOf_ten e]
theorem FieldIs.of_echo (h : FieldIs t n kept c f) (e : routeOf c = .Echo w) : ∃ a b d e g, f = .echo a b d e g :=
  h.kind_le.2.1 ((route_kind h.kind_le.1).1 e)
theorem FieldIs.of_spread (h : FieldIs t n kept c f) (e : routeOf c = .Spread w) : ∃ a b, f = .batched a b :=
  h.kind_le.2.2 ((route_kind h.kind_le.1).2 e)
end Refine.MoulinMajorityFull
