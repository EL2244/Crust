import Rust.Std.Extra.SortUnstable
/-! # sort, sort_by_key and binary_search

Rust sorts by <, and the models by cmp. They hold for types on which both agree and the order is total, as Ord demands. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- sort keeps equal items in their order. -/
def alloc.slice.Slice.sort {T : Type} (inst : core.cmp.Ord T) (s : Slice T) : Result (Slice T) :=
  core.slice.Slice.sort_unstable inst s
/-- Each item behind its key. -/
def alloc.slice.keyed {T K F : Type} (inst : core.ops.function.FnMut F T K) (f : F) :
    (l : List T) → Result {m : List (K × T) // m.length = l.length}
  | [] => ok ⟨[], rfl⟩
  | x :: l => do
    let (k, _) ← inst.call_mut f x
    let m ← alloc.slice.keyed inst f l
    ok ⟨(k, x) :: m.val, by simp [m.property]⟩
/-- sort_by_key, for a function that keeps no state. Rust calls it only where it compares two items. -/
def alloc.slice.Slice.sort_by_key {T K F : Type} (inst : core.ops.function.FnMut F T K) (o : core.cmp.Ord K) (s : Slice T)
    (f : F) : Result (Slice T) := do
  let l ← alloc.slice.keyed inst f s.val
  let same : core.cmp.PartialEq (K × T) (K × T) := { eq := fun x y => o.eqInst.partialEqInst.eq x.1 y.1 }
  let m ← core.slice.sorted
    { eqInst := { partialEqInst := same }, cmp := fun x y => o.cmp x.1 y.1
      partialOrdInst := { partialEqInst := same, partial_cmp := fun x y => o.partialOrdInst.partial_cmp x.1 y.1 } } l.val
  ok (.from (m.val.map (·.2)) (by rw [List.length_map, m.property, l.property]; exact s.property))
/-- Whether each item lies below the next. -/
def core.slice.rising {T : Type} (o : core.cmp.Ord T) : List T → Result Bool
  | x :: y :: l => do let c ← o.cmp x y; if c = .lt then core.slice.rising o (y :: l) else ok false
  | _ => ok true
/-- The place of x, or the place where it would stand, counted from i. -/
def core.slice.sought {T : Type} (o : core.cmp.Ord T) (x : T) : List T → Nat → Result (core.result.Result Usize Usize)
  | [], i => ok (.Err ⟨BitVec.ofNat _ i⟩)
  | y :: l, i => do
    let c ← o.cmp y x
    match c with
    | .lt => core.slice.sought o x l (i + 1)
    | .eq => ok (.Ok ⟨BitVec.ofNat _ i⟩)
    | .gt => ok (.Err ⟨BitVec.ofNat _ i⟩)
/-- binary_search on items that rise strictly. On others the model fails, since Rust does not always fix the result. -/
def core.slice.Slice.binary_search {T : Type} (o : core.cmp.Ord T) (s : Slice T) (x : T) :
    Result (core.result.Result Usize Usize) := do
  let b ← core.slice.rising o s.val
  if b then core.slice.sought o x s.val 0 else fail .panic
