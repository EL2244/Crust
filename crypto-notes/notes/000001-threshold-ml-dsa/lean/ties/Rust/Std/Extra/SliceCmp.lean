import Rust.Std.Models
/-! # cmp on slices -/
open Aeneas Aeneas.Std Result
/-- cmp of two slices, in the order of a dictionary. -/
def Slice.Insts.CoreCmpOrd.cmp {T : Type} (inst : core.cmp.Ord T) (a b : Slice T) : Result Ordering := do
  let order ← core.cmp.listCmp (fun x y => do let c ← inst.cmp x y; ok (some c)) a.val b.val
  ok (order.getD .eq)
