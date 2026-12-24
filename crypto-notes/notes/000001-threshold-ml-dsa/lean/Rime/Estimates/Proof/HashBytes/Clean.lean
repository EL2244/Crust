import Rime.Estimates.Model.Rows
import Rime.Estimates.Proof.HashBytes.OrderBase
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Encoding
variable {Q α β : Type} {R : Q → Type} {good : Q → Prop} {rare : (x : Q) → R x → Prop}
abbrev Safe (good : Q → Prop) (rare : (x : Q) → R x → Prop) (p : Prog Q R α) : Prop := Proper good rare p fun _ => True
theorem safe_then {p : Prog Q R α} {f : α → Prog Q R β} {P : β → Prop} (h : Safe good rare p) (h' : ∀ a, Proper good rare (f a) P) :
    Proper good rare (p >>= f) P := proper_bind h fun a _ => h' a
theorem safe_call {x : Q} (h : good x) : Safe good rare (call x : Prog Q R (R x)) := proper_call h fun _ => .inr trivial
theorem safe_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Safe good rare (f i)) : Safe good rare (each n f) :=
  proper_mono (proper_each h) fun _ _ => trivial
theorem safe_map {p : Prog Q R α} (f : α → β) (h : Safe good rare p) : Safe good rare (f <$> p) := proper_map h

variable {ρ : Row} (hn : ρ.n ≤ 10) (hk : ρ.K ≤ 1000)
include hn hk
omit hn hk
theorem rows_sized : ∀ ρ ∈ rows, ρ.n ≤ 10 ∧ ρ.K ≤ 1000 := by decide
end Rime.Estimates.Whole
