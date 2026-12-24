import Rust.Std.Models
/-! # Orders on slices, references, bool, pairs, triples and Arc

The models hold for types on which partial_cmp and the four operators of order agree. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
def Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp {T : Type} (i : core.cmp.PartialOrd T T) (x y : Slice T) :
    Result (Option Ordering) := core.cmp.listCmp i.partial_cmp x.val y.val
def Slice.Insts.CoreCmpPartialOrdSlice.lt {T : Type} (i : core.cmp.PartialOrd T T) (x y : Slice T) : Result Bool :=
  core.cmp.PartialOrd.lt_body (Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp i) x y
def Slice.Insts.CoreCmpPartialOrdSlice.le {T : Type} (i : core.cmp.PartialOrd T T) (x y : Slice T) : Result Bool :=
  core.cmp.PartialOrd.le_body (Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp i) x y
def Slice.Insts.CoreCmpPartialOrdSlice.gt {T : Type} (i : core.cmp.PartialOrd T T) (x y : Slice T) : Result Bool :=
  core.cmp.PartialOrd.gt_body (Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp i) x y
def Slice.Insts.CoreCmpPartialOrdSlice.ge {T : Type} (i : core.cmp.PartialOrd T T) (x y : Slice T) : Result Bool :=
  core.cmp.PartialOrd.ge_body (Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp i) x y
def Bool.Insts.CoreCmpOrd.cmp (x y : Bool) : Result Ordering := ok (compare x.toNat y.toNat)
def Shared0A.Insts.CoreCmpOrd.cmp {A : Type} (i : core.cmp.Ord A) (x y : A) : Result Ordering := i.cmp x y
def Shared1A.Insts.CoreCmpPartialOrdShared0B.partial_cmp {A B : Type} (i : core.cmp.PartialOrd A B) (x : A) (y : B) :
    Result (Option Ordering) := i.partial_cmp x y
def Shared1A.Insts.CoreCmpPartialOrdShared0B.lt {A B : Type} (i : core.cmp.PartialOrd A B) (x : A) (y : B) :
    Result Bool := i.lt x y
def Shared1A.Insts.CoreCmpPartialOrdShared0B.le {A B : Type} (i : core.cmp.PartialOrd A B) (x : A) (y : B) :
    Result Bool := i.le x y
def Shared1A.Insts.CoreCmpPartialOrdShared0B.gt {A B : Type} (i : core.cmp.PartialOrd A B) (x : A) (y : B) :
    Result Bool := i.gt x y
def Shared1A.Insts.CoreCmpPartialOrdShared0B.ge {A B : Type} (i : core.cmp.PartialOrd A B) (x : A) (y : B) :
    Result Bool := i.ge x y
def Pair.Insts.CoreCmpPartialOrdPair.le {U T : Type} (i : core.cmp.PartialOrd U U) (j : core.cmp.PartialOrd T T)
    (x y : U × T) : Result Bool :=
  core.cmp.PartialOrd.le_body (Pair.Insts.CoreCmpPartialOrdPair.partial_cmp i j) x y
def Pair.Insts.CoreCmpPartialOrdPair.gt {U T : Type} (i : core.cmp.PartialOrd U U) (j : core.cmp.PartialOrd T T)
    (x y : U × T) : Result Bool :=
  core.cmp.PartialOrd.gt_body (Pair.Insts.CoreCmpPartialOrdPair.partial_cmp i j) x y
/-- The first parts that differ decide. -/
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.partial_cmp {V U T : Type} (i : core.cmp.PartialOrd V V)
    (j : core.cmp.PartialOrd U U) (k : core.cmp.PartialOrd T T) (x y : V × U × T) : Result (Option Ordering) := do
  let a ← i.partial_cmp x.1 y.1
  if a = some .eq then Pair.Insts.CoreCmpPartialOrdPair.partial_cmp j k x.2 y.2 else ok a
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.lt {V U T : Type} (i : core.cmp.PartialOrd V V)
    (j : core.cmp.PartialOrd U U) (k : core.cmp.PartialOrd T T) (x y : V × U × T) : Result Bool :=
  core.cmp.PartialOrd.lt_body (TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.partial_cmp i j k) x y
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.le {V U T : Type} (i : core.cmp.PartialOrd V V)
    (j : core.cmp.PartialOrd U U) (k : core.cmp.PartialOrd T T) (x y : V × U × T) : Result Bool :=
  core.cmp.PartialOrd.le_body (TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.partial_cmp i j k) x y
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.gt {V U T : Type} (i : core.cmp.PartialOrd V V)
    (j : core.cmp.PartialOrd U U) (k : core.cmp.PartialOrd T T) (x y : V × U × T) : Result Bool :=
  core.cmp.PartialOrd.gt_body (TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.partial_cmp i j k) x y
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.ge {V U T : Type} (i : core.cmp.PartialOrd V V)
    (j : core.cmp.PartialOrd U U) (k : core.cmp.PartialOrd T T) (x y : V × U × T) : Result Bool :=
  core.cmp.PartialOrd.ge_body (TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.partial_cmp i j k) x y
def TupleVUT.Insts.CoreCmpOrd.cmp {V U T : Type} (i : core.cmp.Ord V) (j : core.cmp.Ord U) (k : core.cmp.Ord T)
    (x y : V × U × T) : Result Ordering := do
  let a ← i.cmp x.1 y.1
  if a = .eq then Pair.Insts.CoreCmpOrd.cmp j k x.2 y.2 else ok a
def alloc.sync.Arc.Insts.CoreCmpOrd.cmp {T : Type} (_ : Type) (i : core.cmp.Ord T) (x y : alloc.sync.Arc T) :
    Result Ordering := i.cmp x.val y.val
def alloc.sync.Arc.Insts.CoreCmpPartialOrdArc.partial_cmp {T : Type} (_ : Type) (i : core.cmp.PartialOrd T T)
    (x y : alloc.sync.Arc T) : Result (Option Ordering) := i.partial_cmp x.val y.val
def alloc.sync.Arc.Insts.CoreConvertFrom.from {T : Type} (x : T) : Result (alloc.sync.Arc T) := ok ⟨x⟩
def alloc.sync.Arc.Insts.CoreConvertAsRef.as_ref {T : Type} (_ : Type) (x : alloc.sync.Arc T) : Result T := ok x.val
def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq (x y : Ordering) : Result Bool := ok (x = y)
