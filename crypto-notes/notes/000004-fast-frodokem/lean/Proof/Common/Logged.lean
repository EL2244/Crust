import Proof.Common.MemFrame
import Proof.Model.Logic
import Proof.Model.Events

/-!
# Steps that add events
-/

namespace FrodoAsm

/-- `P` holds of the value of `o`, if it has one. -/
def always {α : Type} (P : α → Prop) (o : Option α) : Prop := ∀ x, o = some x → P x

section
variable {α β : Type} {P : α → Prop}

theorem always_none : always P none := nofun

theorem always_some {x : α} (h : P x) : always P (some x) := fun _ e => Option.some.inj e ▸ h

theorem always_ite {c : Prop} [Decidable c] {a b : Option α} (ha : always P a) (hb : always P b) :
    always P (if c then a else b) := by
  split <;> assumption

theorem always_bind {Q : β → Prop} {o : Option β} {f : β → Option α} (ho : always Q o)
    (hf : ∀ y, Q y → always P (f y)) : always P (o.bind f) := fun x e =>
  let ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
  hf y (ho y hy) x e

end

/-- The regions of the stores among events. -/
def stores (l : List trace_event) : List (BitVec 64 × Nat) :=
  l.filterMap fun | .Stores a k => some (a, k) | _ => none

variable {S : Type} {step : S → S → Prop} {mem : S → Memory} {ev : S → List trace_event}

/-- From `t` to `u` events are added, and memory changes only inside the stores among them. -/
def logged (mem : S → Memory) (ev : S → List trace_event) (t u : S) : Prop :=
  ∃ l, ev u = l ++ ev t ∧ agrees_outside (stores l) (mem t) (mem u)

theorem logged.suffix {t u : S} (h : logged mem ev t u) : ev t <:+ ev u :=
  let ⟨l, h, _⟩ := h; ⟨l, h.symm⟩

/-- A state that steps to itself comes to no other for certain. -/
theorem now_of_loop {P : S → Prop} {t : S} (h : surely step P t) (ht : step t t) : P t := by
  induction h with
  | now h => exact h
  | later _ _ ih => exact ih _ ht ht

theorem surely_exists {P : S → Prop} {t : S} (h : surely step P t) : ∃ w, P w := by
  induction h with
  | now h => exact ⟨_, h⟩
  | later ex _ ih => exact ex.elim ih

end FrodoAsm
