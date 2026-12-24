/-! # The seal

Lean compares two terms by unfolding them, and an algorithm of a standard that is unfolded on unknown input can fill the
memory. The seal is the identity in a form that no kernel unfolds. It adds no trust, since its type fixes its value. -/
namespace Seal

opaque identity : {f : (α : Type) → α → α // f = fun _ x => x} := ⟨_, rfl⟩
def wrap {α : Type} (x : α) : α := identity.1 α x
theorem wrap_eq {α : Type} (x : α) : wrap x = x := by rw [wrap, identity.2]

end Seal
