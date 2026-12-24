import Rust.Std.Funs
/-! # Vec::dedup -/
open Aeneas Aeneas.Std Result
/-- The items after x, less each one that equals the last item kept. -/
def alloc.vec.keptAfter {T : Type} (inst : core.cmp.PartialEq T T) (x : T) : (l : List T) → Result {m : List T // m.length ≤ l.length}
  | [] => ok ⟨[], le_rfl⟩
  | y :: l => do
    let same ← inst.eq y x
    if same then do
      let m ← alloc.vec.keptAfter inst x l
      ok ⟨m.val, m.property.trans (Nat.le_succ _)⟩
    else do
      let m ← alloc.vec.keptAfter inst y l
      ok ⟨y :: m.val, Nat.succ_le_succ m.property⟩
/-- Vec::dedup: one item of each run of equal items. -/
def alloc.vec.Vec.dedup {T : Type} (_ : Type) (inst : core.cmp.PartialEq T T) (v : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  match h : v.val with
  | [] => ok v
  | x :: l => do
    let m ← alloc.vec.keptAfter inst x l
    ok (.from (x :: m.val) (by have := v.property; have := m.property; rw [h] at *; simp at *; omega))
