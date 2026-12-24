import Rust.Std.Models
/-! # count, fold, max and min of iterators

Rust builds count, max and min on the type's fold, and the models on next. They hold where fold is the provided one or
agrees with it. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
namespace core.iter.traits.iterator.Iterator
variable {Self Item : Type}
def fold.default {B F : Type} (it : Std.core.iter.traits.iterator.Iterator Self Item)
    (inst : core.ops.function.FnMut F (B × Item) B) (self : Self) (acc : B) (f : F) : Result B := do
  let (o, self) ← it.next self
  match o with
  | none => ok acc
  | some x =>
    let (acc, f) ← inst.call_mut f (acc, x)
    fold.default it inst self acc f
partial_fixpoint
/-- The number of items that are left, added to n with the test of overflow. -/
def countFrom (next : Self → Result (Option Item × Self)) (self : Self) (n : Usize) : Result Usize := do
  let (o, self) ← next self
  match o with
  | none => ok n
  | some _ =>
    let n ← n + 1#usize
    countFrom next self n
partial_fixpoint
def count.default (it : Std.core.iter.traits.iterator.Iterator Self Item) (self : Self) : Result Usize :=
  countFrom it.next self 0#usize
/-- The best item so far gives way to the next one unless their order lets it stay. -/
def bestFrom (it : Std.core.iter.traits.iterator.Iterator Self Item) (o : core.cmp.Ord Item) (stays : Ordering → Bool)
    (self : Self) (best : Item) : Result Item := do
  let (x, self) ← it.next self
  match x with
  | none => ok best
  | some x =>
    let c ← o.cmp best x
    bestFrom it o stays self (if stays c then best else x)
partial_fixpoint
/-- max gives the last of the greatest items. -/
def max.default (it : Std.core.iter.traits.iterator.Iterator Self Item) (o : core.cmp.Ord Item) (self : Self) :
    Result (Option Item) := do
  let (x, self) ← it.next self
  match x with
  | none => ok none
  | some x => do let y ← bestFrom it o (· = .gt) self x; ok (some y)
/-- min gives the first of the least items. -/
def min.default (it : Std.core.iter.traits.iterator.Iterator Self Item) (o : core.cmp.Ord Item) (self : Self) :
    Result (Option Item) := do
  let (x, self) ← it.next self
  match x with
  | none => ok none
  | some x => do let y ← bestFrom it o (· ≠ .gt) self x; ok (some y)
end core.iter.traits.iterator.Iterator
def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count {I P Item : Type}
    (it : core.iter.traits.iterator.Iterator I Item) (inst : core.ops.function.FnMut P Item Bool)
    (self : core.iter.adapters.filter.Filter I P) : Result Usize :=
  core.iter.traits.iterator.Iterator.countFrom
    (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it inst) self 0#usize
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold {T B F : Type}
    (inst : core.ops.function.FnMut F (B × T) B) : core.slice.iter.Iter T → B → F → Result B :=
  core.iter.traits.iterator.Iterator.fold.default (core.iter.traits.iterator.IteratorSliceIter T) inst
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.count {T : Type} :
    core.slice.iter.Iter T → Result Usize :=
  core.iter.traits.iterator.Iterator.count.default (core.iter.traits.iterator.IteratorSliceIter T)
