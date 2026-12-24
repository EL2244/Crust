import Rust.Std.Models
/-! # retain, split_off and resize_with of Vec -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- The items on which f is true, which it is called on in order. The last state of f is dropped, as the call takes f by
value. -/
def alloc.kept {T F : Type} (inst : core.ops.function.FnMut F T Bool) :
    (l : List T) → F → Result {m : List T // m.length ≤ l.length}
  | [], _ => ok ⟨[], Nat.le_refl _⟩
  | x :: l, f => do
    let (b, next) ← inst.call_mut f x
    let m ← alloc.kept inst l next
    ok (if b then ⟨x :: m.val, Nat.succ_le_succ m.property⟩ else ⟨m.val, Nat.le_succ_of_le m.property⟩)
/-- Vec::retain. -/
def alloc.vec.Vec.retain {T : Type} (_ : Type) {F : Type} (inst : core.ops.function.FnMut F T Bool) (v : alloc.vec.Vec T)
    (f : F) : Result (alloc.vec.Vec T) := do
  let m ← alloc.kept inst v.val f
  ok (.from m.val (m.property.trans v.property))
/-- Vec::split_off: the items from place n, and those before it, which stay. It panics past the end. -/
def alloc.vec.Vec.split_off {T A : Type} (_ : core.clone.Clone A) (v : alloc.vec.Vec T) (n : Usize) :
    Result (alloc.vec.Vec T × alloc.vec.Vec T) :=
  if n.val ≤ v.val.length then ok (⟨Slice.part v.slice n.val v.val.length⟩, ⟨Slice.part v.slice 0 n.val⟩) else fail .panic
/-- The values of n calls of f. -/
def alloc.made {T F : Type} (inst : core.ops.function.FnMut F Unit T) :
    (n : Nat) → F → Result {m : List T // m.length = n}
  | 0, _ => ok ⟨[], rfl⟩
  | n + 1, f => do
    let (x, f) ← inst.call_mut f ()
    let m ← alloc.made inst n f
    ok ⟨x :: m.val, by simp [m.property]⟩
/-- Vec::resize_with: the first n items, then the values of f up to the length n. The model takes the allocation to
succeed. -/
def alloc.vec.Vec.resize_with {T : Type} (_ : Type) {F : Type} (inst : core.ops.function.FnMut F Unit T)
    (v : alloc.vec.Vec T) (n : Usize) (f : F) : Result (alloc.vec.Vec T) := do
  let m ← alloc.made inst (n.val - v.val.length) f
  ok (.from (v.val.take n.val ++ m.val) (by
    have := m.property; have : n.val ≤ Usize.max := by scalar_tac
    simp only [List.length_append, List.length_take]; omega))
