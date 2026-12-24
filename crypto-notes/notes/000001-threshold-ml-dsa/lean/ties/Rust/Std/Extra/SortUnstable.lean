import Rust.Std.Funs
/-! # sort_unstable -/
open Aeneas Aeneas.Std Result
/-- Puts x before the first item that is not less than x. -/
def core.slice.putSorted {T : Type} (inst : core.cmp.Ord T) (x : T) : (l : List T) → Result {m : List T // m.length = l.length + 1}
  | [] => ok ⟨[x], rfl⟩
  | y :: l => do
    let c ← inst.cmp y x
    if c = .lt then do
      let m ← core.slice.putSorted inst x l
      ok ⟨y :: m.val, by simp [m.property]⟩
    else ok ⟨x :: y :: l, rfl⟩
/-- The items in rising order. -/
def core.slice.sorted {T : Type} (inst : core.cmp.Ord T) : (l : List T) → Result {m : List T // m.length = l.length}
  | [] => ok ⟨[], rfl⟩
  | x :: l => do
    let m ← core.slice.sorted inst l
    let n ← core.slice.putSorted inst x m.val
    ok ⟨n.val, by simp [n.property, m.property]⟩
/-- sort_unstable, for an order in which equal items are the same value. -/
def core.slice.Slice.sort_unstable {T : Type} (inst : core.cmp.Ord T) (s : Slice T) : Result (Slice T) := do
  let m ← core.slice.sorted inst s.val
  ok (.from m.val (by rw [m.property]; exact s.property))
