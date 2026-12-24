import Aeneas
import Rust.Std.Funs
open Aeneas Aeneas.Std Result

def core.num.niche_types.NonZeroU64Inner : Type := {x : U64 // x.val ≠ 0}
abbrev core.num.nonzero.NonZero (_T Inner : Type) : Type := Inner

/-- Two shared pointers are equal if their values are. -/
def alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq {T : Type} (_ : Type) (inst : core.cmp.PartialEq T T) (a b : alloc.sync.Arc T) :
    Result Bool := inst.eq a.val b.val

namespace aggregate_verify

def base.number (x : core.num.nonzero.NonZero U64 core.num.niche_types.NonZeroU64Inner) : Result U64 := ok x.val
def table.terms.keyLe {N : Usize} (a b : Array U64 N) : Bool := decide (a.val.map (·.val) ≤ b.val.map (·.val))
def table.terms.sort_keys {N : Usize} (v : alloc.vec.Vec (Array U64 N)) : Result (alloc.vec.Vec (Array U64 N)) :=
  ok (alloc.vec.Vec.from (v.val.mergeSort table.terms.keyLe) (by simpa using v.property))
/-- Calls for other forms of aggregate. Their models fail, so each claim shows that they are not reached. -/
def systems.max_len_other {A R : Type} (_ : A) : Result R := fail .panic
def key_list.com_in_lanes {I : Type 1} {A B C D E R : Type} (_ : I) (_ : A) (_ : B) (_ : C) (_ : D) (_ : E) : Result R := fail .panic

end aggregate_verify
