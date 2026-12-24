import Aeneas
/-! # Provided methods of Eq, PartialOrd and Ord applied to an instance, and some calls on Option, slices and iterators -/
open Aeneas Aeneas.Std Result

/-- `PartialOrd::lt`, the provided method: `partial_cmp` says that `x` is less than `y`. -/
@[trait_default]
def core.cmp.PartialOrd.lt.trait_default {Self Rhs : Type} (inst : core.cmp.PartialOrd Self Rhs)
    (x : Self) (y : Rhs) : Result Bool :=
  core.cmp.PartialOrd.lt.default inst.partial_cmp x y

/-- `PartialOrd::le`, the provided method: `partial_cmp` says that `x` is less than or equal to `y`. -/
@[trait_default]
def core.cmp.PartialOrd.le.trait_default {Self Rhs : Type} (inst : core.cmp.PartialOrd Self Rhs)
    (x : Self) (y : Rhs) : Result Bool :=
  core.cmp.PartialOrd.le.default inst.partial_cmp x y

/-- `PartialOrd::gt`, the provided method: `partial_cmp` says that `x` is greater than `y`. -/
@[trait_default]
def core.cmp.PartialOrd.gt.trait_default {Self Rhs : Type} (inst : core.cmp.PartialOrd Self Rhs)
    (x : Self) (y : Rhs) : Result Bool :=
  core.cmp.PartialOrd.gt.default inst.partial_cmp x y

/-- `PartialOrd::ge`, the provided method: `partial_cmp` says that `x` is greater than or equal to `y`. -/
@[trait_default]
def core.cmp.PartialOrd.ge.trait_default {Self Rhs : Type} (inst : core.cmp.PartialOrd Self Rhs)
    (x : Self) (y : Rhs) : Result Bool :=
  core.cmp.PartialOrd.ge.default inst.partial_cmp x y

/-- `Ord::max`, the provided method: the greater of the two, and `y` when neither is greater. -/
@[trait_default]
def core.cmp.Ord.max.trait_default {Self : Type} (inst : core.cmp.Ord Self) (x y : Self) :
    Result Self :=
  core.cmp.Ord.max.default inst.partialOrdInst.lt x y

/-- `Ord::clamp`, the provided method: `x` restricted to `[lo, hi]`; it panics unless `lo <= hi`. -/
@[trait_default]
def core.cmp.Ord.clamp.trait_default {Self : Type} (inst : core.cmp.Ord Self) (x lo hi : Self) :
    Result Self :=
  core.cmp.Ord.clamp.default inst.partialOrdInst.le inst.partialOrdInst.lt inst.partialOrdInst.gt
    x lo hi

/-- `Eq::assert_fields_are_eq`, the provided method: a compile-time check with an empty body. -/
@[trait_default]
def core.cmp.Eq.assert_fields_are_eq.trait_default {Self : Type} (_ : core.cmp.Eq Self)
    (_ : Self) : Result Unit :=
  ok ()

/-- `Option::and_then`: `None` on `None`, and otherwise the closure's result on the wrapped value. -/
def core.option.Option.and_then {T U F : Type} (inst : core.ops.function.FnOnce F T (Option U)) :
    Option T → F → Result (Option U)
  | none, _ => ok none
  | some x, f => inst.call_once f x

/-- `<[T]>::split_first`: the first element and the rest, or `None` on an empty slice. -/
def core.slice.Slice.split_first {T : Type} (s : Slice T) : Result (Option (T × Slice T)) :=
  match h : s.val with
  | [] => ok none
  | x :: rest => ok (some (x, .from rest (by have := s.property; simp [h] at this; omega)))

/-- `<[T]>::split_at_checked`: the two parts that `split_at` gives, or `None` if `n` exceeds the length. -/
def core.slice.Slice.split_at_checked {T : Type} (s : Slice T) (n : Usize) :
    Result (Option (Slice T × Slice T)) :=
  if n.val ≤ s.length then do
    let parts ← core.slice.Slice.split_at s n
    ok (some parts)
  else ok none

/-- The loop of `Iterator::position`: `i` counts the items refused so far, and its overflow panics. -/
def core.iter.traits.iterator.Iterator.position.go {Self P Item : Type}
    (it : core.iter.traits.iterator.Iterator Self Item)
    (inst : core.ops.function.FnMut P Item Bool) (self : Self) (f : P) (i : Usize) :
    Result (Option Usize × Self) := do
  let (item, self1) ← it.next self
  match item with
  | none => ok (none, self1)
  | some x =>
    let (found, f1) ← inst.call_mut f x
    if found then ok (some i, self1)
    else
      let i1 ← i + 1#usize
      core.iter.traits.iterator.Iterator.position.go it inst self1 f1 i1
partial_fixpoint

/-- `Iterator::position`, the provided method: the index of the first item that the closure accepts. -/
def core.iter.traits.iterator.Iterator.position.default {Self P Item : Type}
    (it : core.iter.traits.iterator.Iterator Self Item)
    (inst : core.ops.function.FnMut P Item Bool) (self : Self) (f : P) :
    Result (Option Usize × Self) :=
  core.iter.traits.iterator.Iterator.position.go it inst self f 0#usize

/-- `Iterator::position` on a slice's iterator: the provided method, run on that iterator's `next`. -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position {T P : Type}
    (inst : core.ops.function.FnMut P T Bool) :
    core.slice.iter.Iter T → P → Result (Option Usize × core.slice.iter.Iter T) :=
  core.iter.traits.iterator.Iterator.position.default
    (core.iter.traits.iterator.IteratorSliceIter T) inst
