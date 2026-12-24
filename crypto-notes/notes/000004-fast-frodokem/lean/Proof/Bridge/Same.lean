import Proof.Model.Events
import Spec.Call

/-! # The events of a step in the shared model and in the working model -/

namespace FrodoAsm.Bridge

open Isa Isa.Core trace_event

/-- The events `new` of the working model have the access of `e`, and a jump among them is to `dst`. -/
def same_access (new : List trace_event) (e : Event) (dst : W) : Prop :=
  (∀ a n, Stores a n ∈ new ↔ e.isStore = true ∧ a = e.addr ∧ n = e.size) ∧
  (∀ a n, Loads a n ∈ new → a = e.addr ∧ n = e.size) ∧
  (e.size ≠ 0 → e.isStore = false → Loads e.addr e.size ∈ new) ∧
  ∀ a b, Jumps a b ∈ new → b = dst

/-- The instruction at the bytes `l` does not both load and store. -/
def one_way (c : Convention) (l : List Byte) : Prop :=
  ∀ (m : Mem) a i next μ x, m.bytes a l.length = l → a.toNat % c.align = 0 →
    (c.fetch m).code a = some (i, next) → i.effect = some μ → μ.acc = some x → x.load → x.store = []

end FrodoAsm.Bridge
