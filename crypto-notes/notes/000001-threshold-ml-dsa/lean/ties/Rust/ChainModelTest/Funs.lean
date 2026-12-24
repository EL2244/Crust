-- Written by code/translate.sh from the crate chain-model-test. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainModelTest.Types
import Rust.Std.Extra.ArcSlice
import Rust.Std.Extra.BTreeSet
import Rust.Std.Extra.Bounds
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.Cow
import Rust.Std.Extra.Extend
import Rust.Std.Extra.IterMore
import Rust.Std.Extra.IterOver
import Rust.Std.Extra.Keep
import Rust.Std.Extra.MapEnds
import Rust.Std.Extra.MapIter
import Rust.Std.Extra.MapMore
import Rust.Std.Extra.Narrowing
import Rust.Std.Extra.NonZero
import Rust.Std.Extra.NonZeroEq
import Rust.Std.Extra.NonZeroMore
import Rust.Std.Extra.Numbers
import Rust.Std.Extra.OptionAsDeref
import Rust.Std.Extra.OptionCmp
import Rust.Std.Extra.OptionMore
import Rust.Std.Extra.Ordered
import Rust.Std.Extra.Orders
import Rust.Std.Extra.PairGe
import Rust.Std.Extra.SliceCmp
import Rust.Std.Extra.SliceEnds
import Rust.Std.Extra.Sort
import Rust.Std.Extra.TimeMore
import Rust.Std.Extra.VecDeque
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_model_test

/-- Trait implementation: [core::array::{impl core::borrow::Borrow<[T]> for [T; N]}]
    Source: 'core/src/array/mod.rs' -/
@[reducible]
def _root_.chain_model_test.Array.Insts.CoreBorrowBorrowSlice (T : Type) (N : Std.Usize) :
  core.borrow.Borrow (Array T N) (Slice T) := {
  borrow := Array.Insts.CoreBorrowBorrowSlice.borrow
}

/-- Trait implementation: [core::borrow::{impl core::borrow::Borrow<T> for T}]
    Source: 'core/src/borrow.rs' -/
@[reducible]
def _root_.chain_model_test.core.borrow.Borrow.Blanket (T : Type) : core.borrow.Borrow T T := {
  borrow := core.borrow.Borrow.Blanket.borrow
}

/-- Trait implementation: [core::borrow::{impl core::borrow::Borrow<T> for &'_0 T}]
    Source: 'core/src/borrow.rs' -/
@[reducible]
def _root_.chain_model_test.Shared0T.Insts.CoreBorrowBorrow (T : Type) : core.borrow.Borrow T T := {
  borrow := Shared0T.Insts.CoreBorrowBorrow.borrow
}

/-- Trait implementation: [core::cmp::{impl core::cmp::PartialEq<core::cmp::Ordering> for core::cmp::Ordering}]
    Source: 'core/src/cmp.rs' -/
@[reducible]
impl_def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering : core.cmp.PartialEq
  Ordering Ordering := {
  eq := core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq
  ne := core.cmp.PartialEq.ne.trait_default
    core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering
}

/-- Trait implementation: [core::cmp::impls::{impl core::cmp::PartialOrd<&'_0 B> for &'_1 A}]
    Source: 'core/src/cmp.rs' -/
@[reducible]
def _root_.chain_model_test.Shared1A.Insts.CoreCmpPartialOrdShared0B {A : Type} {B : Type}
  (PartialOrdInst : core.cmp.PartialOrd A B) : core.cmp.PartialOrd A B := {
  partialEqInst := core.cmp.PartialEqShared PartialOrdInst.partialEqInst
  partial_cmp := Shared1A.Insts.CoreCmpPartialOrdShared0B.partial_cmp
    PartialOrdInst
  lt := Shared1A.Insts.CoreCmpPartialOrdShared0B.lt PartialOrdInst
  le := Shared1A.Insts.CoreCmpPartialOrdShared0B.le PartialOrdInst
  gt := Shared1A.Insts.CoreCmpPartialOrdShared0B.gt PartialOrdInst
  ge := Shared1A.Insts.CoreCmpPartialOrdShared0B.ge PartialOrdInst
}

/-- Trait implementation: [core::cmp::impls::{impl core::cmp::Eq for &'_0 A}]
    Source: 'core/src/cmp.rs' -/
@[reducible]
def _root_.chain_model_test.Shared0A.Insts.CoreCmpEq {A : Type} (EqInst : core.cmp.Eq A) : core.cmp.Eq
  A := {
  partialEqInst := core.cmp.PartialEqShared EqInst.partialEqInst
}

/-- Trait implementation: [core::cmp::impls::{impl core::cmp::Ord for &'_0 A}]
    Source: 'core/src/cmp.rs' -/
@[reducible]
impl_def Shared0A.Insts.CoreCmpOrd {A : Type} (OrdInst : core.cmp.Ord A) :
  core.cmp.Ord A := {
  eqInst := Shared0A.Insts.CoreCmpEq OrdInst.eqInst
  partialOrdInst := Shared1A.Insts.CoreCmpPartialOrdShared0B
    OrdInst.partialOrdInst
  cmp := Shared0A.Insts.CoreCmpOrd.cmp OrdInst
  max := core.cmp.Ord.max.trait_default (Shared0A.Insts.CoreCmpOrd OrdInst)
  min := core.cmp.Ord.min.trait_default (Shared0A.Insts.CoreCmpOrd OrdInst)
}

/-- Trait implementation: [core::iter::traits::accum::{impl core::iter::traits::accum::Sum<&'a u64> for u64}]
    Source: 'core/src/iter/traits/accum.rs' -/
@[reducible]
def _root_.chain_model_test.U64.Insts.CoreIterTraitsAccumSumSharedAU64 : core.iter.traits.accum.Sum
  Std.U64 Std.U64 := {
  sum := fun {I : Type} (iteratorIteratorPSharedU64Inst :
    core.iter.traits.iterator.Iterator I Std.U64) =>
    U64.Insts.CoreIterTraitsAccumSumSharedAU64.sum
    iteratorIteratorPSharedU64Inst
}

/-- Trait implementation: [core::num::niche_types::{impl core::clone::Clone for core::num::niche_types::NonZeroU64Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_model_test.core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone :
  core.clone.Clone core.num.niche_types.NonZeroU64Inner := {
  clone := core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [core::num::niche_types::{impl core::clone::Clone for core::num::niche_types::NonZeroU32Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_model_test.core.num.niche_types.NonZeroU32Inner.Insts.CoreCloneClone :
  core.clone.Clone core.num.niche_types.NonZeroU32Inner := {
  clone := core.num.niche_types.NonZeroU32Inner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [core::num::niche_types::{impl core::clone::Clone for core::num::niche_types::NonZeroUsizeInner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_model_test.core.num.niche_types.NonZeroUsizeInner.Insts.CoreCloneClone :
  core.clone.Clone core.num.niche_types.NonZeroUsizeInner := {
  clone := core.num.niche_types.NonZeroUsizeInner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [core::num::niche_types::{impl core::marker::Copy for core::num::niche_types::NonZeroU64Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_model_test.core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy :
  core.marker.Copy core.num.niche_types.NonZeroU64Inner := {
  cloneInst := core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone
}

/-- Trait implementation: [core::num::niche_types::{impl core::marker::Copy for core::num::niche_types::NonZeroU32Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_model_test.core.num.niche_types.NonZeroU32Inner.Insts.CoreMarkerCopy :
  core.marker.Copy core.num.niche_types.NonZeroU32Inner := {
  cloneInst := core.num.niche_types.NonZeroU32Inner.Insts.CoreCloneClone
}

/-- Trait implementation: [core::num::niche_types::{impl core::marker::Copy for core::num::niche_types::NonZeroUsizeInner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_model_test.core.num.niche_types.NonZeroUsizeInner.Insts.CoreMarkerCopy :
  core.marker.Copy core.num.niche_types.NonZeroUsizeInner := {
  cloneInst := core.num.niche_types.NonZeroUsizeInner.Insts.CoreCloneClone
}

/-- Trait implementation: [core::num::nonzero::{impl core::clone::Clone for core::num::nonzero::NonZero<T, Clause0_NonZeroInner>}]
    Source: 'core/src/num/nonzero.rs' -/
@[reducible]
def _root_.chain_model_test.core.num.nonzero.NonZero.Insts.CoreCloneClone {T : Type}
  {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
  core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner) : core.clone.Clone
  (core.num.nonzero.NonZero T Clause0_NonZeroInner) := {
  clone := core.num.nonzero.NonZero.Insts.CoreCloneClone.clone
    ZeroablePrimitiveInst
}

/-- Trait implementation: [core::num::nonzero::{impl core::cmp::PartialEq<core::num::nonzero::NonZero<T, Clause0_NonZeroInner>> for core::num::nonzero::NonZero<T, Clause0_NonZeroInner>}]
    Source: 'core/src/num/nonzero.rs' -/
@[reducible]
def _root_.chain_model_test.core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero {T : Type}
  {Clause0_NonZeroInner : Type} (ZeroablePrimitiveInst :
  core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner) (cmpPartialEqInst
  : core.cmp.PartialEq T T) : core.cmp.PartialEq (core.num.nonzero.NonZero T
  Clause0_NonZeroInner) (core.num.nonzero.NonZero T Clause0_NonZeroInner) := {
  eq := core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq
    ZeroablePrimitiveInst cmpPartialEqInst
  ne := core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.ne
    ZeroablePrimitiveInst cmpPartialEqInst
}

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeFull}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_model_test.core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds core.ops.range.RangeFull T := {
  start_bound :=
    core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound T
  end_bound := core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound
    T
}

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeFrom<T>}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_model_test.core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds (core.ops.range.RangeFrom T) T := {
  start_bound :=
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound
}

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeTo<T>}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_model_test.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds (core.ops.range.RangeTo T) T := {
  start_bound :=
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound
}

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::Range<T>}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_model_test.core.ops.range.Range.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds (core.ops.range.Range T) T := {
  start_bound := core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound
}

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeInclusive<T>}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_model_test.core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds (core.ops.range.RangeInclusive T) T := {
  start_bound :=
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound :=
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound
}

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeToInclusive<T>}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_model_test.core.ops.range.RangeToInclusive.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds (core.ops.range.RangeToInclusive T) T := {
  start_bound :=
    core.ops.range.RangeToInclusive.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound :=
    core.ops.range.RangeToInclusive.Insts.CoreOpsRangeRangeBounds.end_bound
}

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for (core::ops::range::Bound<T>, core::ops::range::Bound<T>)}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_model_test.PairBoundBound.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds ((core.ops.range.Bound T) × (core.ops.range.Bound
  T)) T := {
  start_bound := PairBoundBound.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := PairBoundBound.Insts.CoreOpsRangeRangeBounds.end_bound
}

/-- Trait implementation: [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
impl_def core.option.Option.Insts.CoreCmpPartialEqOption {T : Type}
  (cmpPartialEqInst : core.cmp.PartialEq T T) : core.cmp.PartialEq (Option T)
  (Option T) := {
  eq := core.option.Option.Insts.CoreCmpPartialEqOption.eq cmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default
    (core.option.Option.Insts.CoreCmpPartialEqOption cmpPartialEqInst)
}

/-- Trait implementation: [core::option::{impl core::cmp::Eq for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
def _root_.chain_model_test.core.option.Option.Insts.CoreCmpEq {T : Type} (cmpEqInst : core.cmp.Eq T) :
  core.cmp.Eq (Option T) := {
  partialEqInst := core.option.Option.Insts.CoreCmpPartialEqOption
    cmpEqInst.partialEqInst
}

/-- Trait implementation: [core::option::{impl core::cmp::PartialOrd<core::option::Option<T>> for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
impl_def core.option.Option.Insts.CoreCmpPartialOrdOption {T : Type}
  (cmpPartialOrdInst : core.cmp.PartialOrd T T) : core.cmp.PartialOrd (Option
  T) (Option T) := {
  partialEqInst := core.option.Option.Insts.CoreCmpPartialEqOption
    cmpPartialOrdInst.partialEqInst
  partial_cmp := core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
    cmpPartialOrdInst
  lt := core.cmp.PartialOrd.lt.trait_default
    (core.option.Option.Insts.CoreCmpPartialOrdOption cmpPartialOrdInst)
  le := core.cmp.PartialOrd.le.trait_default
    (core.option.Option.Insts.CoreCmpPartialOrdOption cmpPartialOrdInst)
  gt := core.cmp.PartialOrd.gt.trait_default
    (core.option.Option.Insts.CoreCmpPartialOrdOption cmpPartialOrdInst)
  ge := core.cmp.PartialOrd.ge.trait_default
    (core.option.Option.Insts.CoreCmpPartialOrdOption cmpPartialOrdInst)
}

/-- Trait implementation: [core::option::{impl core::cmp::Ord for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
impl_def core.option.Option.Insts.CoreCmpOrd {T : Type} (cmpOrdInst :
  core.cmp.Ord T) : core.cmp.Ord (Option T) := {
  eqInst := core.option.Option.Insts.CoreCmpEq cmpOrdInst.eqInst
  partialOrdInst := core.option.Option.Insts.CoreCmpPartialOrdOption
    cmpOrdInst.partialOrdInst
  cmp := core.option.Option.Insts.CoreCmpOrd.cmp cmpOrdInst
  max := core.cmp.Ord.max.trait_default (core.option.Option.Insts.CoreCmpOrd
    cmpOrdInst)
  min := core.cmp.Ord.min.trait_default (core.option.Option.Insts.CoreCmpOrd
    cmpOrdInst)
}

/-- Trait implementation: [core::slice::cmp::{impl core::cmp::PartialEq<[U]> for [T]}]
    Source: 'core/src/slice/cmp.rs' -/
@[reducible]
impl_def Slice.Insts.CoreCmpPartialEqSlice {T : Type} {U : Type}
  (cmpPartialEqInst : core.cmp.PartialEq T U) : core.cmp.PartialEq (Slice T)
  (Slice U) := {
  eq := core.slice.cmp.PartialEqSlice.eq cmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
    cmpPartialEqInst)
}

/-- Trait implementation: [core::slice::cmp::{impl core::cmp::Eq for [T]}]
    Source: 'core/src/slice/cmp.rs' -/
@[reducible]
def _root_.chain_model_test.Slice.Insts.CoreCmpEq {T : Type} (cmpEqInst : core.cmp.Eq T) : core.cmp.Eq
  (Slice T) := {
  partialEqInst := Slice.Insts.CoreCmpPartialEqSlice cmpEqInst.partialEqInst
}

/-- Trait implementation: [core::slice::cmp::{impl core::cmp::PartialOrd<[T]> for [T]}]
    Source: 'core/src/slice/cmp.rs' -/
@[reducible]
def _root_.chain_model_test.Slice.Insts.CoreCmpPartialOrdSlice {T : Type} (cmpPartialOrdInst :
  core.cmp.PartialOrd T T) : core.cmp.PartialOrd (Slice T) (Slice T) := {
  partialEqInst := Slice.Insts.CoreCmpPartialEqSlice
    cmpPartialOrdInst.partialEqInst
  partial_cmp := Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp
    cmpPartialOrdInst
  lt := Slice.Insts.CoreCmpPartialOrdSlice.lt cmpPartialOrdInst
  le := Slice.Insts.CoreCmpPartialOrdSlice.le cmpPartialOrdInst
  gt := Slice.Insts.CoreCmpPartialOrdSlice.gt cmpPartialOrdInst
  ge := Slice.Insts.CoreCmpPartialOrdSlice.ge cmpPartialOrdInst
}

/-- Trait implementation: [core::slice::cmp::{impl core::cmp::Ord for [T]}]
    Source: 'core/src/slice/cmp.rs' -/
@[reducible]
impl_def Slice.Insts.CoreCmpOrd {T : Type} (cmpOrdInst : core.cmp.Ord T) :
  core.cmp.Ord (Slice T) := {
  eqInst := Slice.Insts.CoreCmpEq cmpOrdInst.eqInst
  partialOrdInst := Slice.Insts.CoreCmpPartialOrdSlice
    cmpOrdInst.partialOrdInst
  cmp := Slice.Insts.CoreCmpOrd.cmp cmpOrdInst
  max := core.cmp.Ord.max.trait_default (Slice.Insts.CoreCmpOrd cmpOrdInst)
  min := core.cmp.Ord.min.trait_default (Slice.Insts.CoreCmpOrd cmpOrdInst)
}

/-- Trait implementation: [core::slice::{impl core::slice::SlicePattern<T> for [T]}]
    Source: 'core/src/slice/mod.rs' -/
@[reducible]
def _root_.chain_model_test.Slice.Insts.CoreSliceSlicePattern (T : Type) : core.slice.SlicePattern
  (Slice T) T := {
  as_slice := Slice.Insts.CoreSliceSlicePattern.as_slice
}

/-- Trait implementation: [core::time::{impl core::cmp::PartialEq<core::time::Duration> for core::time::Duration}]
    Source: 'core/src/time.rs' -/
@[reducible]
impl_def core.time.Duration.Insts.CoreCmpPartialEqDuration : core.cmp.PartialEq
  core.time.Duration core.time.Duration := {
  eq := core.time.Duration.Insts.CoreCmpPartialEqDuration.eq
  ne := core.cmp.PartialEq.ne.trait_default
    core.time.Duration.Insts.CoreCmpPartialEqDuration
}

/-- Trait implementation: [core::time::{impl core::cmp::Eq for core::time::Duration}]
    Source: 'core/src/time.rs' -/
@[reducible]
def _root_.chain_model_test.core.time.Duration.Insts.CoreCmpEq : core.cmp.Eq core.time.Duration := {
  partialEqInst := core.time.Duration.Insts.CoreCmpPartialEqDuration
}

/-- Trait implementation: [core::time::{impl core::cmp::PartialOrd<core::time::Duration> for core::time::Duration}]
    Source: 'core/src/time.rs' -/
@[reducible]
impl_def core.time.Duration.Insts.CoreCmpPartialOrdDuration :
  core.cmp.PartialOrd core.time.Duration core.time.Duration := {
  partialEqInst := core.time.Duration.Insts.CoreCmpPartialEqDuration
  partial_cmp := core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp
  lt := core.cmp.PartialOrd.lt.trait_default
    core.time.Duration.Insts.CoreCmpPartialOrdDuration
  le := core.cmp.PartialOrd.le.trait_default
    core.time.Duration.Insts.CoreCmpPartialOrdDuration
  gt := core.cmp.PartialOrd.gt.trait_default
    core.time.Duration.Insts.CoreCmpPartialOrdDuration
  ge := core.cmp.PartialOrd.ge.trait_default
    core.time.Duration.Insts.CoreCmpPartialOrdDuration
}

/-- Trait implementation: [core::time::{impl core::cmp::Ord for core::time::Duration}]
    Source: 'core/src/time.rs' -/
@[reducible]
impl_def core.time.Duration.Insts.CoreCmpOrd : core.cmp.Ord core.time.Duration
  := {
  eqInst := core.time.Duration.Insts.CoreCmpEq
  partialOrdInst := core.time.Duration.Insts.CoreCmpPartialOrdDuration
  cmp := core.time.Duration.Insts.CoreCmpOrd.cmp
  max := core.cmp.Ord.max.trait_default core.time.Duration.Insts.CoreCmpOrd
  min := core.cmp.Ord.min.trait_default core.time.Duration.Insts.CoreCmpOrd
}

/-- Trait implementation: [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.chain_model_test.Pair.Insts.CoreCmpPartialEqPair {U : Type} {T : Type} (cmpPartialEqInst :
  core.cmp.PartialEq U U) (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  core.cmp.PartialEq (U × T) (U × T) := {
  eq := Pair.Insts.CoreCmpPartialEqPair.eq cmpPartialEqInst cmpPartialEqInst1
  ne := Pair.Insts.CoreCmpPartialEqPair.ne cmpPartialEqInst cmpPartialEqInst1
}

/-- Trait implementation: [core::tuple::{impl core::cmp::Eq for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.chain_model_test.Pair.Insts.CoreCmpEq {U : Type} {T : Type} (cmpEqInst : core.cmp.Eq U)
  (cmpEqInst1 : core.cmp.Eq T) : core.cmp.Eq (U × T) := {
  partialEqInst := Pair.Insts.CoreCmpPartialEqPair cmpEqInst.partialEqInst
    cmpEqInst1.partialEqInst
}

/-- Trait implementation: [core::tuple::{impl core::cmp::PartialOrd<(U, T)> for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.chain_model_test.Pair.Insts.CoreCmpPartialOrdPair {U : Type} {T : Type} (cmpPartialOrdInst :
  core.cmp.PartialOrd U U) (cmpPartialOrdInst1 : core.cmp.PartialOrd T T) :
  core.cmp.PartialOrd (U × T) (U × T) := {
  partialEqInst := Pair.Insts.CoreCmpPartialEqPair
    cmpPartialOrdInst.partialEqInst cmpPartialOrdInst1.partialEqInst
  partial_cmp := Pair.Insts.CoreCmpPartialOrdPair.partial_cmp cmpPartialOrdInst
    cmpPartialOrdInst1
  lt := Pair.Insts.CoreCmpPartialOrdPair.lt cmpPartialOrdInst
    cmpPartialOrdInst1
  le := Pair.Insts.CoreCmpPartialOrdPair.le cmpPartialOrdInst
    cmpPartialOrdInst1
  gt := Pair.Insts.CoreCmpPartialOrdPair.gt cmpPartialOrdInst
    cmpPartialOrdInst1
  ge := Pair.Insts.CoreCmpPartialOrdPair.ge cmpPartialOrdInst
    cmpPartialOrdInst1
}

/-- Trait implementation: [core::tuple::{impl core::cmp::Ord for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
impl_def Pair.Insts.CoreCmpOrd {U : Type} {T : Type} (cmpOrdInst : core.cmp.Ord
  U) (cmpOrdInst1 : core.cmp.Ord T) : core.cmp.Ord (U × T) := {
  eqInst := Pair.Insts.CoreCmpEq cmpOrdInst.eqInst cmpOrdInst1.eqInst
  partialOrdInst := Pair.Insts.CoreCmpPartialOrdPair cmpOrdInst.partialOrdInst
    cmpOrdInst1.partialOrdInst
  cmp := Pair.Insts.CoreCmpOrd.cmp cmpOrdInst cmpOrdInst1
  max := core.cmp.Ord.max.trait_default (Pair.Insts.CoreCmpOrd cmpOrdInst
    cmpOrdInst1)
  min := core.cmp.Ord.min.trait_default (Pair.Insts.CoreCmpOrd cmpOrdInst
    cmpOrdInst1)
}

/-- Trait implementation: [alloc::alloc::{impl core::alloc::AllocatorClone for alloc::alloc::Global}]
    Source: 'alloc/src/alloc.rs' -/
@[reducible]
def _root_.chain_model_test.alloc.alloc.Global.Insts.CoreAllocAllocatorClone :
  core.alloc.AllocatorClone Global := {
  cloneCloneInst := core.core.clone.CloneGlobal
}

/-- Trait implementation: [alloc::collections::btree::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for alloc::collections::btree::map::Iter<'a, K, V>}]
    Source: 'alloc/src/collections/btree/map.rs' -/
@[reducible]
impl_def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
  (K : Type) (V : Type) : core.iter.traits.iterator.Iterator
  (alloc.collections.btree.map.Iter K V) (K × V) := {
  next :=
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
}

/-- Trait implementation: [alloc::collections::btree::map::{impl core::iter::traits::iterator::Iterator<&'a K> for alloc::collections::btree::map::Keys<'a, K, V>}]
    Source: 'alloc/src/collections/btree/map.rs' -/
@[reducible]
impl_def alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK
  (K : Type) (V : Type) : core.iter.traits.iterator.Iterator
  (alloc.collections.btree.map.Keys K V) K := {
  next :=
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next
}

/-- Trait implementation: [alloc::collections::btree::map::{impl core::iter::traits::iterator::Iterator<&'a V> for alloc::collections::btree::map::Values<'a, K, V>}]
    Source: 'alloc/src/collections/btree/map.rs' -/
@[reducible]
impl_def alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV
  (K : Type) (V : Type) : core.iter.traits.iterator.Iterator
  (alloc.collections.btree.map.Values K V) V := {
  next :=
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
}

/-- Trait implementation: [alloc::collections::btree::set::{impl core::cmp::PartialEq<alloc::collections::btree::set::BTreeSet<T, A>> for alloc::collections::btree::set::BTreeSet<T, A>}]
    Source: 'alloc/src/collections/btree/set.rs' -/
@[reducible]
impl_def alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet {T
  : Type} {A : Type} (corecmpPartialEqInst : core.cmp.PartialEq T T)
  (corecloneCloneInst : core.clone.Clone A) : core.cmp.PartialEq
  (alloc.collections.btree.set.BTreeSet T A)
  (alloc.collections.btree.set.BTreeSet T A) := {
  eq := alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
    corecmpPartialEqInst corecloneCloneInst
  ne := core.cmp.PartialEq.ne.trait_default
    (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
    corecmpPartialEqInst corecloneCloneInst)
}

/-- Trait implementation: [alloc::collections::btree::set::{impl core::iter::traits::collect::FromIterator<T> for alloc::collections::btree::set::BTreeSet<T, alloc::alloc::Global>}]
    Source: 'alloc/src/collections/btree/set.rs' -/
@[reducible]
def _root_.chain_model_test.alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
  {T : Type} (corecmpOrdInst : core.cmp.Ord T) :
  core.iter.traits.collect.FromIterator (alloc.collections.btree.set.BTreeSet T
  Global) T := {
  from_iter := fun {T1 : Type} {Clause0_IntoIter : Type}
    (coreitertraitscollectIntoIteratorInst :
    core.iter.traits.collect.IntoIterator T1 T Clause0_IntoIter) =>
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter
    corecmpOrdInst coreitertraitscollectIntoIteratorInst
}

/-- Trait implementation: [alloc::collections::btree::set::{impl core::iter::traits::iterator::Iterator<T> for alloc::collections::btree::set::IntoIter<T, A>}]
    Source: 'alloc/src/collections/btree/set.rs' -/
@[reducible]
impl_def alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator (T
  : Type) {A : Type} (corecloneCloneInst : core.clone.Clone A) :
  core.iter.traits.iterator.Iterator (alloc.collections.btree.set.IntoIter T A)
  T := {
  next :=
    alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    corecloneCloneInst
}

/-- Trait implementation: [alloc::collections::btree::set::{impl core::iter::traits::collect::IntoIterator<T, alloc::collections::btree::set::IntoIter<T, A>> for alloc::collections::btree::set::BTreeSet<T, A>}]
    Source: 'alloc/src/collections/btree/set.rs' -/
@[reducible]
def _root_.chain_model_test.alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter
  (T : Type) {A : Type} (corecloneCloneInst : core.clone.Clone A) :
  core.iter.traits.collect.IntoIterator (alloc.collections.btree.set.BTreeSet T
  A) T (alloc.collections.btree.set.IntoIter T A) := {
  iteratorInst :=
    alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator T
    corecloneCloneInst
  into_iter :=
    alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    corecloneCloneInst
}

/-- Trait implementation: [alloc::collections::btree::set::{impl core::iter::traits::iterator::Iterator<&'a T> for alloc::collections::btree::set::Iter<'a, T>}]
    Source: 'alloc/src/collections/btree/set.rs' -/
@[reducible]
impl_def alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
  (T : Type) : core.iter.traits.iterator.Iterator
  (alloc.collections.btree.set.Iter T) T := {
  next :=
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
}

/-- Trait implementation: [alloc::collections::vec_deque::into_iter::{impl core::iter::traits::iterator::Iterator<T> for alloc::collections::vec_deque::into_iter::IntoIter<T, A>}]
    Source: 'alloc/src/collections/vec_deque/into_iter.rs' -/
@[reducible]
impl_def alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator
  (T : Type) (A : Type) : core.iter.traits.iterator.Iterator
  (alloc.collections.vec_deque.into_iter.IntoIter T A) T := {
  next :=
    alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
}

/-- Trait implementation: [alloc::collections::vec_deque::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for alloc::collections::vec_deque::iter::Iter<'a, T>}]
    Source: 'alloc/src/collections/vec_deque/iter.rs' -/
@[reducible]
impl_def alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
  (T : Type) : core.iter.traits.iterator.Iterator
  (alloc.collections.vec_deque.iter.Iter T) T := {
  next :=
    alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
}

/-- Trait implementation: [alloc::slice::{impl alloc::slice::Concat<T, alloc::vec::Vec<T>> for [V]}]
    Source: 'alloc/src/slice.rs' -/
@[reducible]
def _root_.chain_model_test.Slice.Insts.AllocSliceConcatTVec {T : Type} {V : Type} (corecloneCloneInst
  : core.clone.Clone T) (coreborrowBorrowVSliceInst : core.borrow.Borrow V
  (Slice T)) : alloc.slice.Concat (Slice V) T (alloc.vec.Vec T) := {
  concat := Slice.Insts.AllocSliceConcatTVec.concat corecloneCloneInst
    coreborrowBorrowVSliceInst
}

/-- Trait implementation: [alloc::slice::{impl core::borrow::Borrow<[T]> for alloc::vec::Vec<T>}]
    Source: 'alloc/src/slice.rs' -/
@[reducible]
def _root_.chain_model_test.alloc.vec.Vec.Insts.CoreBorrowBorrowSlice (T : Type) (A : Type) :
  core.borrow.Borrow (alloc.vec.Vec T) (Slice T) := {
  borrow := alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow A
}

/-- Trait implementation: [alloc::slice::{impl alloc::borrow::ToOwned<alloc::vec::Vec<T>> for [T]}]
    Source: 'alloc/src/slice.rs' -/
@[reducible]
def _root_.chain_model_test.Slice.Insts.AllocBorrowToOwnedVec {T : Type} (corecloneCloneInst :
  core.clone.Clone T) : alloc.borrow.ToOwned (Slice T) (alloc.vec.Vec T) := {
  coreborrowBorrowInst := alloc.vec.Vec.Insts.CoreBorrowBorrowSlice T Global
  to_owned := Slice.Insts.AllocBorrowToOwnedVec.to_owned corecloneCloneInst
}

/-- Trait implementation: [alloc::sync::{impl core::convert::From<alloc::vec::Vec<T>> for alloc::sync::Arc<[T]>}]
    Source: 'alloc/src/sync.rs' -/
@[reducible]
def _root_.chain_model_test.alloc.sync.ArcSlice.Insts.CoreConvertFromVec (T : Type) {A : Type}
  (coreallocAllocatorCloneInst : core.alloc.AllocatorClone A) :
  core.convert.From (alloc.sync.Arc (Slice T)) (alloc.vec.Vec T) := {
  «from» := alloc.sync.ArcSlice.Insts.CoreConvertFromVec.from
    coreallocAllocatorCloneInst
}

/-- Trait implementation: [alloc::vec::{impl core::cmp::PartialOrd<alloc::vec::Vec<T>> for alloc::vec::Vec<T>}]
    Source: 'alloc/src/vec/mod.rs' -/
@[reducible]
impl_def alloc.vec.Vec.Insts.CoreCmpPartialOrdVec {T : Type} (A1 : Type) (A2 :
  Type) (corecmpPartialOrdInst : core.cmp.PartialOrd T T) : core.cmp.PartialOrd
  (alloc.vec.Vec T) (alloc.vec.Vec T) := {
  partialEqInst := core.cmp.PartialEqVec corecmpPartialOrdInst.partialEqInst
  partial_cmp := alloc.vec.Vec.Insts.CoreCmpPartialOrdVec.partial_cmp A1 A2
    corecmpPartialOrdInst
  lt := core.cmp.PartialOrd.lt.trait_default
    (alloc.vec.Vec.Insts.CoreCmpPartialOrdVec A1 A2 corecmpPartialOrdInst)
  le := core.cmp.PartialOrd.le.trait_default
    (alloc.vec.Vec.Insts.CoreCmpPartialOrdVec A1 A2 corecmpPartialOrdInst)
  gt := core.cmp.PartialOrd.gt.trait_default
    (alloc.vec.Vec.Insts.CoreCmpPartialOrdVec A1 A2 corecmpPartialOrdInst)
  ge := core.cmp.PartialOrd.ge.trait_default
    (alloc.vec.Vec.Insts.CoreCmpPartialOrdVec A1 A2 corecmpPartialOrdInst)
}

/-- Trait implementation: [alloc::vec::{impl core::cmp::Eq for alloc::vec::Vec<T>}]
    Source: 'alloc/src/vec/mod.rs' -/
@[reducible]
def _root_.chain_model_test.alloc.vec.Vec.Insts.CoreCmpEq {T : Type} (A : Type) (corecmpEqInst :
  core.cmp.Eq T) : core.cmp.Eq (alloc.vec.Vec T) := {
  partialEqInst := core.cmp.PartialEqVec corecmpEqInst.partialEqInst
}

/-- Trait implementation: [alloc::vec::{impl core::cmp::Ord for alloc::vec::Vec<T>}]
    Source: 'alloc/src/vec/mod.rs' -/
@[reducible]
impl_def alloc.vec.Vec.Insts.CoreCmpOrd {T : Type} (A : Type) (corecmpOrdInst :
  core.cmp.Ord T) : core.cmp.Ord (alloc.vec.Vec T) := {
  eqInst := alloc.vec.Vec.Insts.CoreCmpEq A corecmpOrdInst.eqInst
  partialOrdInst := alloc.vec.Vec.Insts.CoreCmpPartialOrdVec A A
    corecmpOrdInst.partialOrdInst
  cmp := alloc.vec.Vec.Insts.CoreCmpOrd.cmp A corecmpOrdInst
  max := core.cmp.Ord.max.trait_default (alloc.vec.Vec.Insts.CoreCmpOrd A
    corecmpOrdInst)
  min := core.cmp.Ord.min.trait_default (alloc.vec.Vec.Insts.CoreCmpOrd A
    corecmpOrdInst)
}

/-- Trait implementation: [bytes::bytes::{impl core::borrow::Borrow<[u8]> for bytes::bytes::Bytes}]
    Source: 'bytes/src/bytes.rs' -/
@[reducible]
def _root_.chain_model_test.bytes.bytes.Bytes.Insts.CoreBorrowBorrowSliceU8 : core.borrow.Borrow
  bytes.bytes.Bytes (Slice Std.U8) := {
  borrow := bytes.bytes.Bytes.Insts.CoreBorrowBorrowSliceU8.borrow
}

/-- Trait implementation: [bytes::bytes::{impl core::cmp::PartialEq<bytes::bytes::Bytes> for bytes::bytes::Bytes}]
    Source: 'bytes/src/bytes.rs' -/
@[reducible]
impl_def bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes : core.cmp.PartialEq
  bytes.bytes.Bytes bytes.bytes.Bytes := {
  eq := bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq
  ne := core.cmp.PartialEq.ne.trait_default
    bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes
}

/-- Trait implementation: [bytes::bytes::{impl core::cmp::PartialOrd<bytes::bytes::Bytes> for bytes::bytes::Bytes}]
    Source: 'bytes/src/bytes.rs' -/
@[reducible]
impl_def bytes.bytes.Bytes.Insts.CoreCmpPartialOrdBytes : core.cmp.PartialOrd
  bytes.bytes.Bytes bytes.bytes.Bytes := {
  partialEqInst := bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes
  partial_cmp := bytes.bytes.Bytes.Insts.CoreCmpPartialOrdBytes.partial_cmp
  lt := core.cmp.PartialOrd.lt.trait_default
    bytes.bytes.Bytes.Insts.CoreCmpPartialOrdBytes
  le := core.cmp.PartialOrd.le.trait_default
    bytes.bytes.Bytes.Insts.CoreCmpPartialOrdBytes
  gt := core.cmp.PartialOrd.gt.trait_default
    bytes.bytes.Bytes.Insts.CoreCmpPartialOrdBytes
  ge := core.cmp.PartialOrd.ge.trait_default
    bytes.bytes.Bytes.Insts.CoreCmpPartialOrdBytes
}

/-- Trait implementation: [bytes::bytes::{impl core::cmp::Eq for bytes::bytes::Bytes}]
    Source: 'bytes/src/bytes.rs' -/
@[reducible]
def _root_.chain_model_test.bytes.bytes.Bytes.Insts.CoreCmpEq : core.cmp.Eq bytes.bytes.Bytes := {
  partialEqInst := bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes
}

/-- Trait implementation: [bytes::bytes::{impl core::cmp::Ord for bytes::bytes::Bytes}]
    Source: 'bytes/src/bytes.rs' -/
@[reducible]
impl_def bytes.bytes.Bytes.Insts.CoreCmpOrd : core.cmp.Ord bytes.bytes.Bytes
  := {
  eqInst := bytes.bytes.Bytes.Insts.CoreCmpEq
  partialOrdInst := bytes.bytes.Bytes.Insts.CoreCmpPartialOrdBytes
  cmp := bytes.bytes.Bytes.Insts.CoreCmpOrd.cmp
  max := core.cmp.Ord.max.trait_default bytes.bytes.Bytes.Insts.CoreCmpOrd
  min := core.cmp.Ord.min.trait_default bytes.bytes.Bytes.Insts.CoreCmpOrd
}

/-- Trait implementation: [bytes::bytes::{impl core::cmp::PartialEq<[u8]> for bytes::bytes::Bytes}]
    Source: 'bytes/src/bytes.rs' -/
@[reducible]
impl_def bytes.bytes.Bytes.Insts.CoreCmpPartialEqSliceU8 : core.cmp.PartialEq
  bytes.bytes.Bytes (Slice Std.U8) := {
  eq := bytes.bytes.Bytes.Insts.CoreCmpPartialEqSliceU8.eq
  ne := core.cmp.PartialEq.ne.trait_default
    bytes.bytes.Bytes.Insts.CoreCmpPartialEqSliceU8
}

/-- Trait implementation: [bytes::bytes::{impl core::convert::From<alloc::vec::Vec<u8>> for bytes::bytes::Bytes}]
    Source: 'bytes/src/bytes.rs' -/
@[reducible]
def _root_.chain_model_test.bytes.bytes.Bytes.Insts.CoreConvertFromVecU8 : core.convert.From
  bytes.bytes.Bytes (alloc.vec.Vec Std.U8) := {
  «from» := bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from
}

/-- Trait implementation: [commonware_utils::ordered::{impl core::cmp::PartialEq<commonware_utils::ordered::Set<T>> for commonware_utils::ordered::Set<T>}]
    Source: 'commonware-utils/src/ordered.rs' -/
@[reducible]
impl_def commonware_utils.ordered.Set.Insts.CoreCmpPartialEqSet {T : Type}
  (corecmpPartialEqInst : core.cmp.PartialEq T T) : core.cmp.PartialEq
  (commonware_utils.ordered.Set T) (commonware_utils.ordered.Set T) := {
  eq := commonware_utils.ordered.Set.Insts.CoreCmpPartialEqSet.eq
    corecmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default
    (commonware_utils.ordered.Set.Insts.CoreCmpPartialEqSet
    corecmpPartialEqInst)
}

/-- [chain_model_test::NONE]
    Source: 'model-test/src/lib.rs' -/
@[global_simps, irreducible] def NONE : Std.U64 := 99#u64

/-- [chain_model_test::or_none]:
    Source: 'model-test/src/lib.rs' -/
def or_none (o : Option Std.U64) : Result Std.U64 := do
  match o with
  | none => ok NONE
  | some x => ok x

/-- [chain_model_test::at]:
    Source: 'model-test/src/lib.rs' -/
def «at» (o : Option Std.U64) : Result Std.U64 := do
  match o with
  | none => ok NONE
  | some x => ok x

/-- [chain_model_test::place]:
    Source: 'model-test/src/lib.rs' -/
def place (o : Option Std.Usize) : Result Std.U64 := do
  match o with
  | none => ok NONE
  | some x => ok (UScalar.cast .U64 x)

/-- [chain_model_test::pair]:
    Source: 'model-test/src/lib.rs' -/
def pair
  (out : alloc.vec.Vec Std.U64) (o : Option (Std.U64 × Std.U64)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match o with
  | none => alloc.vec.Vec.push out NONE
  | some p =>
    let (k, v) := p
    let out1 ← alloc.vec.Vec.push out k
    alloc.vec.Vec.push out1 v

/-- [chain_model_test::pair_at]:
    Source: 'model-test/src/lib.rs' -/
def pair_at
  (out : alloc.vec.Vec Std.U64) (o : Option (Std.U64 × Std.U64)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match o with
  | none => alloc.vec.Vec.push out NONE
  | some p =>
    let (k, v) := p
    let out1 ← alloc.vec.Vec.push out k
    alloc.vec.Vec.push out1 v

/-- [chain_model_test::order]:
    Source: 'model-test/src/lib.rs' -/
def order (o : Ordering) : Result Std.U64 := do
  match o with
  | Ordering.lt => ok 0#u64
  | Ordering.eq => ok 1#u64
  | Ordering.gt => ok 2#u64

/-- [chain_model_test::flag]:
    Source: 'model-test/src/lib.rs' -/
def flag (b : Bool) : Result Std.U64 := do
  if b
  then ok 1#u64
  else ok 0#u64

/-- [chain_model_test::widen]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.widen_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [chain_model_test::widen]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def widen_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (b : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => widen_loop.body b iter1 out1)
    (iter, out)

/-- [chain_model_test::widen]:
    Source: 'model-test/src/lib.rs' -/
def widen
  (out : alloc.vec.Vec Std.U64) (b : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len b
  let i1 ← lift (UScalar.cast .U64 i)
  let out1 ← alloc.vec.Vec.push out i1
  let i2 := Slice.len b
  widen_loop { start := 0#usize, «end» := i2 } out1 b

/-- [chain_model_test::narrow]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.narrow_loop.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← lift (i2 &&& 3#u8)
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [chain_model_test::narrow]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def narrow_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => narrow_loop.body a iter1 out1)
    (iter, out)

/-- [chain_model_test::narrow]:
    Source: 'model-test/src/lib.rs' -/
def narrow
  (a : Slice Std.U64) («from» : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len a
  narrow_loop { start := «from», «end» := i } a (alloc.vec.Vec.new Std.U8)

/-- [chain_model_test::maybe]:
    Source: 'model-test/src/lib.rs' -/
def maybe (x : Std.U64) : Result (Option Std.U64) := do
  let i ← lift (x &&& 1#u64)
  if i = 1#u64
  then let i1 ← x >>> 1#i32
       let i2 ← lift (i1 &&& 7#u64)
       ok (some i2)
  else ok none

/-- [chain_model_test::map_of]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.map_of_loop.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global))
    (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (i1 &&& 15#u64)
    let i3 ← Slice.index_usize a i
    let i4 ← i3 >>> 4#i32
    let i5 ← lift (i4 &&& 15#u64)
    let (_, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m i2 i5
    ok (cont (iter1, m1))

/-- [chain_model_test::map_of]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def map_of_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global) :
  Result (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  := do
  loop
    (fun (iter1, m1) => map_of_loop.body a iter1 m1)
    (iter, m)

/-- [chain_model_test::map_of]:
    Source: 'model-test/src/lib.rs' -/
def map_of
  (a : Slice Std.U64) :
  Result (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  := do
  let m ← alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U64 Std.U64
  let i := Slice.len a
  map_of_loop { start := 0#usize, «end» := i } a m

/-- [chain_model_test::set_of]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.set_of_loop.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (s : alloc.collections.btree.set.BTreeSet Std.U64 Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.set.BTreeSet Std.U64 Global))
    (alloc.collections.btree.set.BTreeSet Std.U64 Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (i1 &&& 15#u64)
    let (_, s1) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 s i2
    ok (cont (iter1, s1))

/-- [chain_model_test::set_of]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def set_of_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (s : alloc.collections.btree.set.BTreeSet Std.U64 Global) :
  Result (alloc.collections.btree.set.BTreeSet Std.U64 Global)
  := do
  loop
    (fun (iter1, s1) => set_of_loop.body a iter1 s1)
    (iter, s)

/-- [chain_model_test::set_of]:
    Source: 'model-test/src/lib.rs' -/
def set_of
  (a : Slice Std.U64) :
  Result (alloc.collections.btree.set.BTreeSet Std.U64 Global)
  := do
  let s ← alloc.collections.btree.set.BTreeSetTGlobal.new Std.U64
  let i := Slice.len a
  set_of_loop { start := 0#usize, «end» := i } a s

/-- [chain_model_test::deque_of]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.deque_of_loop.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (d : alloc.collections.vec_deque.VecDeque Std.U64 Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.vec_deque.VecDeque Std.U64 Global))
    (alloc.collections.vec_deque.VecDeque Std.U64 Global))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (i1 &&& 16#u64)
    if i2 = 0#u64
    then
      let i3 ← Slice.index_usize a i
      let i4 ← lift (i3 &&& 15#u64)
      let d1 ← alloc.collections.vec_deque.VecDeque.push_back d i4
      ok (cont (iter1, d1))
    else
      let i3 ← Slice.index_usize a i
      let i4 ← lift (i3 &&& 15#u64)
      let d1 ← alloc.collections.vec_deque.VecDeque.push_front d i4
      ok (cont (iter1, d1))

/-- [chain_model_test::deque_of]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def deque_of_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (d : alloc.collections.vec_deque.VecDeque Std.U64 Global) :
  Result (alloc.collections.vec_deque.VecDeque Std.U64 Global)
  := do
  loop
    (fun (iter1, d1) => deque_of_loop.body a iter1 d1)
    (iter, d)

/-- [chain_model_test::deque_of]:
    Source: 'model-test/src/lib.rs' -/
def deque_of
  (a : Slice Std.U64) :
  Result (alloc.collections.vec_deque.VecDeque Std.U64 Global)
  := do
  let d ← alloc.collections.vec_deque.VecDequeTGlobal.new Std.U64
  let i := Slice.len a
  deque_of_loop { start := 0#usize, «end» := i } a d

/-- [chain_model_test::entries]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.entries_loop.body
  (iter : alloc.collections.btree.map.Iter Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let out1 ← alloc.vec.Vec.push out k
    let out2 ← alloc.vec.Vec.push out1 v
    ok (cont (iter1, out2))

/-- [chain_model_test::entries]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def entries_loop
  (iter : alloc.collections.btree.map.Iter Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => entries_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::entries]:
    Source: 'model-test/src/lib.rs' -/
def entries
  (out : alloc.vec.Vec Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m
  entries_loop iter out

/-- [chain_model_test::members]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.members_loop.body
  (iter : alloc.collections.btree.set.Iter Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.set.Iter Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [chain_model_test::members]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def members_loop
  (iter : alloc.collections.btree.set.Iter Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => members_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::members]:
    Source: 'model-test/src/lib.rs' -/
def members
  (out : alloc.vec.Vec Std.U64)
  (s : alloc.collections.btree.set.BTreeSet Std.U64 Global) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.set.BTreeSet.iter core.core.clone.CloneGlobal s
  members_loop iter out

/-- [chain_model_test::items]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.items_loop.body
  (iter : alloc.collections.vec_deque.iter.Iter Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.vec_deque.iter.Iter Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [chain_model_test::items]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def items_loop
  (iter : alloc.collections.vec_deque.iter.Iter Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => items_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::items]:
    Source: 'model-test/src/lib.rs' -/
def items
  (out : alloc.vec.Vec Std.U64)
  (d : alloc.collections.vec_deque.VecDeque Std.U64 Global) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ← alloc.collections.vec_deque.VecDeque.iter d
  items_loop iter out

/-- [chain_model_test::map_ends_step::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::map_ends_step::{closure}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.map_ends_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : map_ends_step.closure) (_ : Unit) : Result Std.U64 := do
  c + 20#u64

/-- Trait implementation: [chain_model_test::map_ends_step::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::map_ends_step::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.map_ends_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce map_ends_step.closure Unit Std.U64 := {
  call_once :=
    map_ends_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [chain_model_test::map_ends_step]:
    Source: 'model-test/src/lib.rs' -/
def map_ends_step
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) (x : Std.U64) :
  Result ((alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global) ×
    (alloc.vec.Vec Std.U64))
  := do
  let i ← x >>> 4#i32
  let k ← lift (i &&& 7#u64)
  let i1 ← x >>> 8#i32
  let v ← lift (i1 &&& 15#u64)
  let i2 ← lift (x &&& 15#u64)
  match i2 with
  | 0#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m k v
    let i3 ← or_none o
    let out1 ← alloc.vec.Vec.push out i3
    ok (m1, out1)
  | 1#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m k v
    let i3 ← or_none o
    let out1 ← alloc.vec.Vec.push out i3
    ok (m1, out1)
  | 2#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m k v
    let i3 ← or_none o
    let out1 ← alloc.vec.Vec.push out i3
    ok (m1, out1)
  | 3#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m k v
    let i3 ← or_none o
    let out1 ← alloc.vec.Vec.push out i3
    ok (m1, out1)
  | 4#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m k v
    let i3 ← or_none o
    let out1 ← alloc.vec.Vec.push out i3
    ok (m1, out1)
  | 5#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m k v
    let i3 ← or_none o
    let out1 ← alloc.vec.Vec.push out i3
    ok (m1, out1)
  | 6#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m k v
    let i3 ← or_none o
    let out1 ← alloc.vec.Vec.push out i3
    ok (m1, out1)
  | 7#uscalar =>
    let o ←
      alloc.collections.btree.map.BTreeMap.first_key_value
        core.core.clone.CloneGlobal core.cmp.OrdU64 m
    let out1 ← pair_at out o
    ok (m, out1)
  | 8#uscalar =>
    let o ←
      alloc.collections.btree.map.BTreeMap.last_key_value
        core.core.clone.CloneGlobal core.cmp.OrdU64 m
    let out1 ← pair_at out o
    ok (m, out1)
  | 9#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.pop_first
        core.core.clone.CloneGlobal core.cmp.OrdU64 m
    let out1 ← pair out o
    ok (m1, out1)
  | 10#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.pop_last core.core.clone.CloneGlobal
        core.cmp.OrdU64 m
    let out1 ← pair out o
    ok (m1, out1)
  | 11#uscalar =>
    let (e, entry_back) ←
      alloc.collections.btree.map.BTreeMap.entry core.core.clone.CloneGlobal
        core.cmp.OrdU64 m k
    let (i3, or_default_back) ←
      alloc.collections.btree.map.entry.Entry.or_default core.cmp.OrdU64
        core.default.DefaultU64 core.core.clone.CloneGlobal e
    let i4 ← i3 + v
    let e1 := or_default_back i4
    let m1 := entry_back e1
    ok (m1, out)
  | 12#uscalar =>
    let (e, entry_back) ←
      alloc.collections.btree.map.BTreeMap.entry core.core.clone.CloneGlobal
        core.cmp.OrdU64 m k
    let (i3, or_insert_with_back) ←
      alloc.collections.btree.map.entry.Entry.or_insert_with core.cmp.OrdU64
        core.core.clone.CloneGlobal
        map_ends_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64 e v
    let i4 ← i3 + 1#u64
    let e1 := or_insert_with_back i4
    let m1 := entry_back e1
    ok (m1, out)
  | 13#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.remove_entry
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U64)
        core.cmp.OrdU64 core.cmp.OrdU64 m k
    let out1 ← pair out o
    ok (m1, out1)
  | _ =>
    let o ←
      alloc.collections.btree.map.BTreeMap.get_key_value
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U64)
        core.cmp.OrdU64 core.cmp.OrdU64 m k
    let out1 ← pair_at out o
    ok (m, out1)

/-- [chain_model_test::c_map_ends]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_map_ends_loop.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global) ×
    (alloc.vec.Vec Std.U64)) ((alloc.collections.btree.map.BTreeMap Std.U64
    Std.U64 Global) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, out))
  | some i =>
    let i1 ← Slice.index_usize a i
    let (m1, out1) ← map_ends_step m out i1
    ok (cont (iter1, m1, out1))

/-- [chain_model_test::c_map_ends]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_map_ends_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result ((alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global) ×
    (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, m1, out1) => c_map_ends_loop.body a iter1 m1 out1)
    (iter, m, out)

/-- [chain_model_test::c_map_ends]:
    Source: 'model-test/src/lib.rs' -/
def c_map_ends (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ← alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U64 Std.U64
  let i := Slice.len a
  let (m1, out) ←
    c_map_ends_loop { start := 0#usize, «end» := i } a m (alloc.vec.Vec.new
      Std.U64)
  entries out m1

/-- [chain_model_test::c_map_keys]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_map_keys_loop0.body
  (iter : alloc.collections.btree.map.Keys Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Keys Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next
      iter
  match o with
  | none => ok (done out)
  | some k => let out1 ← alloc.vec.Vec.push out k
              ok (cont (iter1, out1))

/-- [chain_model_test::c_map_keys]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_map_keys_loop0
  (iter : alloc.collections.btree.map.Keys Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_map_keys_loop0.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_map_keys]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_map_keys_loop1.body
  (iter : alloc.collections.btree.map.Values Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Values Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some v => let out1 ← alloc.vec.Vec.push out v
              ok (cont (iter1, out1))

/-- [chain_model_test::c_map_keys]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_map_keys_loop1
  (iter : alloc.collections.btree.map.Values Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_map_keys_loop1.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_map_keys]: loop body 2:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_map_keys_loop2.body
  (iter : alloc.collections.btree.map.Iter Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let i ← k + v
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [chain_model_test::c_map_keys]: loop 2:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_map_keys_loop2
  (iter : alloc.collections.btree.map.Iter Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_map_keys_loop2.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_map_keys]:
    Source: 'model-test/src/lib.rs' -/
def c_map_keys (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ← map_of a
  let iter ←
    alloc.collections.btree.map.BTreeMap.keys core.core.clone.CloneGlobal m
  let out ← c_map_keys_loop0 iter (alloc.vec.Vec.new Std.U64)
  let iter1 ←
    alloc.collections.btree.map.BTreeMap.values core.core.clone.CloneGlobal m
  let out1 ← c_map_keys_loop1 iter1 out
  let iter2 ←
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
      core.core.clone.CloneGlobal m
  c_map_keys_loop2 iter2 out1

/-- [chain_model_test::c_map_into]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_map_into_loop0.body
  (iter : alloc.collections.btree.map.IntoIter Std.U64 Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.IntoIter Std.U64 Std.U64
    Global) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next
      core.core.clone.CloneGlobal iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let out1 ← alloc.vec.Vec.push out k
    let out2 ← alloc.vec.Vec.push out1 v
    ok (cont (iter1, out2))

/-- [chain_model_test::c_map_into]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_map_into_loop0
  (iter : alloc.collections.btree.map.IntoIter Std.U64 Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_map_into_loop0.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_map_into]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_map_into_loop1.body
  (iter : alloc.collections.btree.map.IntoKeys Std.U64 Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.IntoKeys Std.U64 Std.U64
    Global) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.IntoKeys.Insts.CoreIterTraitsIteratorIterator.next
      core.core.clone.CloneGlobal iter
  match o with
  | none => ok (done out)
  | some k => let out1 ← alloc.vec.Vec.push out k
              ok (cont (iter1, out1))

/-- [chain_model_test::c_map_into]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_map_into_loop1
  (iter : alloc.collections.btree.map.IntoKeys Std.U64 Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_map_into_loop1.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_map_into]: loop body 2:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_map_into_loop2.body
  (iter : alloc.collections.btree.map.IntoValues Std.U64 Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.IntoValues Std.U64 Std.U64
    Global) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next
      core.core.clone.CloneGlobal iter
  match o with
  | none => ok (done out)
  | some v => let out1 ← alloc.vec.Vec.push out v
              ok (cont (iter1, out1))

/-- [chain_model_test::c_map_into]: loop 2:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_map_into_loop2
  (iter : alloc.collections.btree.map.IntoValues Std.U64 Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_map_into_loop2.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_map_into]:
    Source: 'model-test/src/lib.rs' -/
def c_map_into (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let bm ← map_of a
  let iter ←
    alloc.collections.btree.map.BTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter
      core.core.clone.CloneGlobal bm
  let out ← c_map_into_loop0 iter (alloc.vec.Vec.new Std.U64)
  let bm1 ← map_of a
  let iter1 ←
    alloc.collections.btree.map.BTreeMap.into_keys core.core.clone.CloneGlobal
      bm1
  let out1 ← c_map_into_loop1 iter1 out
  let bm2 ← map_of a
  let iter2 ←
    alloc.collections.btree.map.BTreeMap.into_values
      core.core.clone.CloneGlobal bm2
  c_map_into_loop2 iter2 out1

/-- [chain_model_test::c_map_values_mut]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_map_values_mut_loop.body
  (iter : alloc.collections.btree.map.ValuesMut Std.U64 Std.U64)
  (back : alloc.collections.btree.map.ValuesMut Std.U64 Std.U64 →
  alloc.collections.btree.map.ValuesMut Std.U64 Std.U64) (sum : Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.ValuesMut Std.U64 Std.U64)
    × (alloc.collections.btree.map.ValuesMut Std.U64 Std.U64 →
    alloc.collections.btree.map.ValuesMut Std.U64 Std.U64) × Std.U64)
    (alloc.collections.btree.map.ValuesMut Std.U64 Std.U64))
  := do
  let (o, iter1, next_back) ←
    alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next
      iter
  match o with
  | none => ok (done (let vm := next_back iter1 none
                      back vm))
  | some v =>
    let sum1 ← sum + v
    ok (cont (iter1, fun vm => let vm1 := next_back vm (some sum1)
                               back vm1, sum1))

/-- [chain_model_test::c_map_values_mut]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_map_values_mut_loop
  (iter : alloc.collections.btree.map.ValuesMut Std.U64 Std.U64)
  (back : alloc.collections.btree.map.ValuesMut Std.U64 Std.U64 →
  alloc.collections.btree.map.ValuesMut Std.U64 Std.U64) (sum : Std.U64) :
  Result (alloc.collections.btree.map.ValuesMut Std.U64 Std.U64)
  := do
  loop
    (fun (iter1, back1, sum1) => c_map_values_mut_loop.body iter1 back1 sum1)
    (iter, back, sum)

/-- [chain_model_test::c_map_values_mut]:
    Source: 'model-test/src/lib.rs' -/
def c_map_values_mut (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ← map_of a
  let (iter, values_mut_back) ←
    alloc.collections.btree.map.BTreeMap.values_mut core.core.clone.CloneGlobal
      m
  let back ← c_map_values_mut_loop iter (fun vm => vm) 0#u64
  let m1 := values_mut_back back
  entries (alloc.vec.Vec.new Std.U64) m1

/-- [chain_model_test::c_map_iter_mut]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_map_iter_mut_loop.body
  (iter : alloc.collections.btree.map.IterMut Std.U64 Std.U64)
  (back : alloc.collections.btree.map.IterMut Std.U64 Std.U64 →
  alloc.collections.btree.map.IterMut Std.U64 Std.U64) (sum : Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.IterMut Std.U64 Std.U64) ×
    (alloc.collections.btree.map.IterMut Std.U64 Std.U64 →
    alloc.collections.btree.map.IterMut Std.U64 Std.U64) × Std.U64)
    (alloc.collections.btree.map.IterMut Std.U64 Std.U64))
  := do
  let (o, iter1, next_back) ←
    alloc.collections.btree.map.IterMut.Insts.CoreIterTraitsIteratorIteratorPairSharedAKMutAV.next
      iter
  match o with
  | none => ok (done (let im := next_back iter1 none
                      back im))
  | some p =>
    let (k, v) := p
    let i ← v + k
    let sum1 ← sum + i
    ok (cont (iter1,
      fun im => let im1 := next_back im (some (k, sum1))
                back im1, sum1))

/-- [chain_model_test::c_map_iter_mut]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_map_iter_mut_loop
  (iter : alloc.collections.btree.map.IterMut Std.U64 Std.U64)
  (back : alloc.collections.btree.map.IterMut Std.U64 Std.U64 →
  alloc.collections.btree.map.IterMut Std.U64 Std.U64) (sum : Std.U64) :
  Result (alloc.collections.btree.map.IterMut Std.U64 Std.U64)
  := do
  loop
    (fun (iter1, back1, sum1) => c_map_iter_mut_loop.body iter1 back1 sum1)
    (iter, back, sum)

/-- [chain_model_test::c_map_iter_mut]:
    Source: 'model-test/src/lib.rs' -/
def c_map_iter_mut (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ← map_of a
  let (iter, iter_mut_back) ←
    alloc.collections.btree.map.BTreeMap.iter_mut core.core.clone.CloneGlobal m
  let back ← c_map_iter_mut_loop iter (fun im => im) 0#u64
  let m1 := iter_mut_back back
  entries (alloc.vec.Vec.new Std.U64) m1

/-- [chain_model_test::map_from]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.map_from_loop.body
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Range Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let i ← 16#u64 * v
    let i1 ← k + i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_model_test::map_from]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def map_from_loop
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => map_from_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::map_from]:
    Source: 'model-test/src/lib.rs' -/
def map_from
  (out : alloc.vec.Vec Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (x : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.U64) m
      { start := x }
  let out1 ← map_from_loop iter out
  alloc.vec.Vec.push out1 NONE

/-- [chain_model_test::map_below]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.map_below_loop.body
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Range Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let i ← 16#u64 * v
    let i1 ← k + i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_model_test::map_below]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def map_below_loop
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => map_below_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::map_below]:
    Source: 'model-test/src/lib.rs' -/
def map_below
  (out : alloc.vec.Vec Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (x : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.U64) m
      { «end» := x }
  let out1 ← map_below_loop iter out
  alloc.vec.Vec.push out1 NONE

/-- [chain_model_test::map_to]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.map_to_loop.body
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Range Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let i ← 16#u64 * v
    let i1 ← k + i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_model_test::map_to]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def map_to_loop
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => map_to_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::map_to]:
    Source: 'model-test/src/lib.rs' -/
def map_to
  (out : alloc.vec.Vec Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (x : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeToInclusive.Insts.CoreOpsRangeRangeBounds Std.U64) m
      { «end» := x }
  let out1 ← map_to_loop iter out
  alloc.vec.Vec.push out1 NONE

/-- [chain_model_test::map_between]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.map_between_loop.body
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Range Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let i ← 16#u64 * v
    let i1 ← k + i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_model_test::map_between]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def map_between_loop
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => map_between_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::map_between]:
    Source: 'model-test/src/lib.rs' -/
def map_between
  (out : alloc.vec.Vec Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (x : Std.U64) (y : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.U64) m
      { start := x, «end» := y }
  let out1 ← map_between_loop iter out
  alloc.vec.Vec.push out1 NONE

/-- [chain_model_test::map_within]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.map_within_loop.body
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Range Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let i ← 16#u64 * v
    let i1 ← k + i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_model_test::map_within]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def map_within_loop
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => map_within_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::map_within]:
    Source: 'model-test/src/lib.rs' -/
def map_within
  (out : alloc.vec.Vec Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (x : Std.U64) (y : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let ri ← core.ops.range.RangeInclusive.new x y
  let iter ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds Std.U64) m
      ri
  let out1 ← map_within_loop iter out
  alloc.vec.Vec.push out1 NONE

/-- [chain_model_test::c_map_range]:
    Source: 'model-test/src/lib.rs' -/
def c_map_range (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 2#usize }
  let m ← map_of s
  let i ← Slice.index_usize a 0#usize
  let x ← lift (i &&& 15#u64)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (i1 &&& 15#u64)
  let out ← map_from (alloc.vec.Vec.new Std.U64) m x
  let out1 ← map_below out m x
  let out2 ← map_to out1 m x
  let r ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.U64) m
      { start := x }
  let (o, _) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      r
  let out3 ← pair_at out2 o
  let r1 ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.U64) m
      { «end» := x }
  let (o1, _) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back
      r1
  let out4 ← pair_at out3 o1
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← lift (i2 &&& 16#u64)
  if i3 = 0#u64
  then map_between out4 m x y
  else map_within out4 m x y

/-- [chain_model_test::c_map_split]:
    Source: 'model-test/src/lib.rs' -/
def c_map_split (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let m ← map_of s
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 15#u64)
  let (high, m1) ←
    alloc.collections.btree.map.BTreeMap.split_off core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      core.core.clone.CloneGlobal m i1
  let out ← entries (alloc.vec.Vec.new Std.U64) m1
  let out1 ← alloc.vec.Vec.push out NONE
  let out2 ← entries out1 high
  let i2 := Slice.len a
  let i3 ← i2 / 2#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := i3 }
  let other ← map_of s1
  let (high1, other1) ←
    alloc.collections.btree.map.BTreeMap.append core.core.clone.CloneGlobal
      core.cmp.OrdU64 core.core.clone.CloneGlobal high other
  let out3 ← alloc.vec.Vec.push out2 NONE
  let out4 ← entries out3 high1
  let i4 ←
    alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal other1
  let i5 ← lift (UScalar.cast .U64 i4)
  alloc.vec.Vec.push out4 i5

/-- [chain_model_test::c_map_back]:
    Source: 'model-test/src/lib.rs' -/
def c_map_back (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ← map_of a
  let it ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m
  let (o, it1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back
      it
  let out ← pair_at (alloc.vec.Vec.new Std.U64) o
  let (o1, it2) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      it1
  let out1 ← pair_at out o1
  let (o2, _) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back
      it2
  let out2 ← pair_at out1 o2
  let k ←
    alloc.collections.btree.map.BTreeMap.keys core.core.clone.CloneGlobal m
  let (o3, _) ←
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedK.next_back
      k
  let i ← «at» o3
  let out3 ← alloc.vec.Vec.push out2 i
  let v ←
    alloc.collections.btree.map.BTreeMap.values core.core.clone.CloneGlobal m
  let (o4, _) ←
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedV.next_back
      v
  let i1 ← «at» o4
  alloc.vec.Vec.push out3 i1

/-- [chain_model_test::set_step::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::set_step::{closure}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.set_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : set_step.closure) (tupled_args : Std.U64) :
  Result (Bool × set_step.closure)
  := do
  if tupled_args != c
  then let i ← c + 2#u64
       ok (tupled_args != i, c)
  else ok (false, c)

/-- [chain_model_test::set_step::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::set_step::{closure}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.set_step.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : set_step.closure) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    set_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c i
  ok b

/-- Trait implementation: [chain_model_test::set_step::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::set_step::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.set_step.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce set_step.closure Std.U64 Bool := {
  call_once :=
    set_step.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::set_step::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::set_step::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.set_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut set_step.closure Std.U64 Bool := {
  FnOnceInst := set_step.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    set_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::set_step]:
    Source: 'model-test/src/lib.rs' -/
def set_step
  (s : alloc.collections.btree.set.BTreeSet Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) (x : Std.U64) :
  Result ((alloc.collections.btree.set.BTreeSet Std.U64 Global) ×
    (alloc.vec.Vec Std.U64))
  := do
  let i ← x >>> 4#i32
  let k ← lift (i &&& 7#u64)
  let i1 ← lift (x &&& 15#u64)
  match i1 with
  | 0#uscalar =>
    let (b, s1) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 s k
    let i2 ← flag b
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)
  | 1#uscalar =>
    let (b, s1) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 s k
    let i2 ← flag b
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)
  | 2#uscalar =>
    let (b, s1) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 s k
    let i2 ← flag b
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)
  | 3#uscalar =>
    let (b, s1) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 s k
    let i2 ← flag b
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)
  | 4#uscalar =>
    let (b, s1) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 s k
    let i2 ← flag b
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)
  | 5#uscalar =>
    let (b, s1) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 s k
    let i2 ← flag b
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)
  | 6#uscalar =>
    let (b, s1) ←
      alloc.collections.btree.set.BTreeSet.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64 s
        k
    let i2 ← flag b
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)
  | 7#uscalar =>
    let b ←
      alloc.collections.btree.set.BTreeSet.contains core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64 s
        k
    let i2 ← flag b
    let out1 ← alloc.vec.Vec.push out i2
    ok (s, out1)
  | 8#uscalar =>
    let i2 ←
      alloc.collections.btree.set.BTreeSet.len core.core.clone.CloneGlobal s
    let i3 ← lift (UScalar.cast .U64 i2)
    let out1 ← alloc.vec.Vec.push out i3
    ok (s, out1)
  | 9#uscalar =>
    let o ←
      alloc.collections.btree.set.BTreeSet.first core.core.clone.CloneGlobal
        core.cmp.OrdU64 s
    let i2 ← «at» o
    let out1 ← alloc.vec.Vec.push out i2
    ok (s, out1)
  | 10#uscalar =>
    let o ←
      alloc.collections.btree.set.BTreeSet.last core.core.clone.CloneGlobal
        core.cmp.OrdU64 s
    let i2 ← «at» o
    let out1 ← alloc.vec.Vec.push out i2
    ok (s, out1)
  | 11#uscalar =>
    let (o, s1) ←
      alloc.collections.btree.set.BTreeSet.pop_first
        core.core.clone.CloneGlobal core.cmp.OrdU64 s
    let i2 ← or_none o
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)
  | 12#uscalar =>
    let (o, s1) ←
      alloc.collections.btree.set.BTreeSet.pop_last core.core.clone.CloneGlobal
        core.cmp.OrdU64 s
    let i2 ← or_none o
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)
  | 13#uscalar =>
    let s1 ←
      alloc.collections.btree.set.BTreeSet.retain core.core.clone.CloneGlobal
        core.cmp.OrdU64
        set_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool s k
    ok (s1, out)
  | 14#uscalar =>
    let o ←
      alloc.collections.btree.set.BTreeSet.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64 core.cmp.OrdU64 s
        k
    let i2 ← «at» o
    let out1 ← alloc.vec.Vec.push out i2
    ok (s, out1)
  | _ =>
    let s1 ←
      if k < 2#u64
      then
        alloc.collections.btree.set.BTreeSet.clear core.core.clone.CloneGlobal
          core.core.clone.CloneGlobal s
      else ok s
    let b ←
      alloc.collections.btree.set.BTreeSet.is_empty core.core.clone.CloneGlobal
        s1
    let i2 ← flag b
    let out1 ← alloc.vec.Vec.push out i2
    ok (s1, out1)

/-- [chain_model_test::c_set_calls]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_set_calls_loop.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (s : alloc.collections.btree.set.BTreeSet Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.set.BTreeSet Std.U64 Global) × (alloc.vec.Vec
    Std.U64)) ((alloc.collections.btree.set.BTreeSet Std.U64 Global) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some i =>
    let i1 ← Slice.index_usize a i
    let (s1, out1) ← set_step s out i1
    ok (cont (iter1, s1, out1))

/-- [chain_model_test::c_set_calls]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_set_calls_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (s : alloc.collections.btree.set.BTreeSet Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result ((alloc.collections.btree.set.BTreeSet Std.U64 Global) ×
    (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, s1, out1) => c_set_calls_loop.body a iter1 s1 out1)
    (iter, s, out)

/-- [chain_model_test::c_set_calls]:
    Source: 'model-test/src/lib.rs' -/
def c_set_calls (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ← alloc.collections.btree.set.BTreeSetTGlobal.new Std.U64
  let i := Slice.len a
  let (s1, out) ←
    c_set_calls_loop { start := 0#usize, «end» := i } a s (alloc.vec.Vec.new
      Std.U64)
  members out s1

/-- [chain_model_test::c_set_whole]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_set_whole_loop0.body
  (iter : alloc.collections.btree.set.Iter Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.set.Iter Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [chain_model_test::c_set_whole]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_set_whole_loop0
  (iter : alloc.collections.btree.set.Iter Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_set_whole_loop0.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_set_whole]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_set_whole_loop1.body
  (iter : alloc.collections.btree.set.IntoIter Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.set.IntoIter Std.U64 Global) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      core.core.clone.CloneGlobal iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [chain_model_test::c_set_whole]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_set_whole_loop1
  (iter : alloc.collections.btree.set.IntoIter Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_set_whole_loop1.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_set_whole]:
    Source: 'model-test/src/lib.rs' -/
def c_set_whole (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let h ← i / 2#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := h }
  let s1 ← set_of s
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a { start := h }
  let t ← set_of s2
  let empty ←
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default
      Std.U64
  let b ←
    alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
      core.cmp.PartialEqU64 core.core.clone.CloneGlobal s1 t
  let i1 ← flag b
  let bs ←
    alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone
      core.clone.CloneU64 core.core.clone.CloneGlobal s1
  let b1 ←
    alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
      core.cmp.PartialEqU64 core.core.clone.CloneGlobal s1 bs
  let i2 ← flag b1
  let b2 ←
    core.cmp.PartialEq.ne.trait_default
      (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
      core.cmp.PartialEqU64 core.core.clone.CloneGlobal) s1 t
  let i3 ← flag b2
  let i4 ←
    alloc.collections.btree.set.BTreeSet.len core.core.clone.CloneGlobal empty
  let i5 ← lift (UScalar.cast .U64 i4)
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i1, i2, i3, i5 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i6 ← Slice.index_usize a 0#usize
  let i7 ← lift (i6 &&& 1#u64)
  let i8 ← lift (UScalar.cast .Usize i7)
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := i8 }
  let bs1 ← set_of s3
  let b3 ←
    alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
      core.cmp.PartialEqU64 core.core.clone.CloneGlobal bs1 empty
  let i9 ← flag b3
  let ret1 ← alloc.vec.Vec.push ret i9
  let b4 ←
    alloc.collections.btree.set.BTreeSet.is_subset core.core.clone.CloneGlobal
      core.cmp.OrdU64 s1 t
  let i10 ← flag b4
  let ret2 ← alloc.vec.Vec.push ret1 i10
  let i11 ← h / 2#usize
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := i11 }
  let bs2 ← set_of s4
  let b5 ←
    alloc.collections.btree.set.BTreeSet.is_subset core.core.clone.CloneGlobal
      core.cmp.OrdU64 bs2 s1
  let i12 ← flag b5
  let ret3 ← alloc.vec.Vec.push ret2 i12
  let iter ←
    SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      core.core.clone.CloneGlobal s1
  let out ← c_set_whole_loop0 iter ret3
  let iter1 ←
    alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      core.core.clone.CloneGlobal t
  let out1 ← c_set_whole_loop1 iter1 out
  let i13 ←
    alloc.collections.btree.set.BTreeSet.iter core.core.clone.CloneGlobal s1
  let (o, _) ←
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
      i13
  let i14 ← «at» o
  alloc.vec.Vec.push out1 i14

/-- [chain_model_test::c_set_range]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_set_range_loop0.body
  (iter : alloc.collections.btree.set.Range Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.set.Range Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      iter
  match o with
  | none => ok (done out)
  | some k => let out1 ← alloc.vec.Vec.push out k
              ok (cont (iter1, out1))

/-- [chain_model_test::c_set_range]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_set_range_loop0
  (iter : alloc.collections.btree.set.Range Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_set_range_loop0.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_set_range]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_set_range_loop1.body
  (iter : alloc.collections.btree.set.Range Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.set.Range Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      iter
  match o with
  | none => ok (done out)
  | some k => let out1 ← alloc.vec.Vec.push out k
              ok (cont (iter1, out1))

/-- [chain_model_test::c_set_range]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_set_range_loop1
  (iter : alloc.collections.btree.set.Range Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_set_range_loop1.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_set_range]:
    Source: 'model-test/src/lib.rs' -/
def c_set_range (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 2#usize }
  let s1 ← set_of s
  let i ← Slice.index_usize a 0#usize
  let x ← lift (i &&& 15#u64)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (i1 &&& 15#u64)
  let iter ←
    alloc.collections.btree.set.BTreeSet.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.U64) s1
      { start := x }
  let out ← c_set_range_loop0 iter (alloc.vec.Vec.new Std.U64)
  let out1 ← alloc.vec.Vec.push out NONE
  let iter1 ←
    alloc.collections.btree.set.BTreeSet.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.U64) s1
      { «end» := x }
  let out2 ← c_set_range_loop1 iter1 out1
  let r ←
    alloc.collections.btree.set.BTreeSet.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeToInclusive.Insts.CoreOpsRangeRangeBounds Std.U64)
      s1 { «end» := x }
  let (o, _) ←
    alloc.collections.btree.set.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
      r
  let i2 ← «at» o
  let out3 ← alloc.vec.Vec.push out2 i2
  let (high, s2) ←
    alloc.collections.btree.set.BTreeSet.split_off core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      core.core.clone.CloneGlobal s1 y
  let out4 ← members out3 s2
  let out5 ← alloc.vec.Vec.push out4 NONE
  let out6 ← members out5 high
  let i3 := Slice.len a
  let i4 ← i3 / 2#usize
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := i4 }
  let other ← set_of s3
  let (high1, other1) ←
    alloc.collections.btree.set.BTreeSet.append core.core.clone.CloneGlobal
      core.cmp.OrdU64 core.core.clone.CloneGlobal high other
  let out7 ← alloc.vec.Vec.push out6 NONE
  let out8 ← members out7 high1
  let i5 ←
    alloc.collections.btree.set.BTreeSet.len core.core.clone.CloneGlobal other1
  let i6 ← lift (UScalar.cast .U64 i5)
  alloc.vec.Vec.push out8 i6

/-- [chain_model_test::deque_step::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::deque_step::{closure}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.deque_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : deque_step.closure) (tupled_args : Std.U64) :
  Result (Bool × deque_step.closure)
  := do
  ok (tupled_args != c, c)

/-- [chain_model_test::deque_step::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::deque_step::{closure}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.deque_step.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : deque_step.closure) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    deque_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [chain_model_test::deque_step::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::deque_step::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.deque_step.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce deque_step.closure Std.U64 Bool := {
  call_once :=
    deque_step.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::deque_step::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::deque_step::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.deque_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut deque_step.closure Std.U64 Bool := {
  FnOnceInst :=
    deque_step.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    deque_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::deque_step]:
    Source: 'model-test/src/lib.rs' -/
def deque_step
  (d : alloc.collections.vec_deque.VecDeque Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) (x : Std.U64) :
  Result ((alloc.collections.vec_deque.VecDeque Std.U64 Global) ×
    (alloc.vec.Vec Std.U64))
  := do
  let i ← x >>> 5#i32
  let v ← lift (i &&& 7#u64)
  let i1 ← x >>> 8#i32
  let i2 ← lift (i1 &&& 7#u64)
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← lift (x &&& 31#u64)
  match i4 with
  | 0#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_back d v
    ok (d1, out)
  | 1#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_back d v
    ok (d1, out)
  | 2#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_back d v
    ok (d1, out)
  | 3#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_back d v
    ok (d1, out)
  | 4#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_back d v
    ok (d1, out)
  | 5#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_back d v
    ok (d1, out)
  | 6#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_back d v
    ok (d1, out)
  | 7#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_back d v
    ok (d1, out)
  | 8#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_back d v
    ok (d1, out)
  | 9#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_front d v
    ok (d1, out)
  | 10#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_front d v
    ok (d1, out)
  | 11#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_front d v
    ok (d1, out)
  | 12#uscalar =>
    let d1 ← alloc.collections.vec_deque.VecDeque.push_front d v
    ok (d1, out)
  | 13#uscalar =>
    let (o, d1) ← alloc.collections.vec_deque.VecDeque.pop_front d
    let i5 ← or_none o
    let out1 ← alloc.vec.Vec.push out i5
    ok (d1, out1)
  | 14#uscalar =>
    let (o, d1) ← alloc.collections.vec_deque.VecDeque.pop_back d
    let i5 ← or_none o
    let out1 ← alloc.vec.Vec.push out i5
    ok (d1, out1)
  | 15#uscalar =>
    let o ← alloc.collections.vec_deque.VecDeque.front d
    let i5 ← «at» o
    let out1 ← alloc.vec.Vec.push out i5
    ok (d, out1)
  | 16#uscalar =>
    let o ← alloc.collections.vec_deque.VecDeque.back d
    let i5 ← «at» o
    let out1 ← alloc.vec.Vec.push out i5
    ok (d, out1)
  | 17#uscalar =>
    let i5 ← alloc.collections.vec_deque.VecDeque.len d
    let i6 ← lift (UScalar.cast .U64 i5)
    let out1 ← alloc.vec.Vec.push out i6
    ok (d, out1)
  | 18#uscalar =>
    let o ← alloc.collections.vec_deque.VecDeque.get d i3
    let i5 ← «at» o
    let out1 ← alloc.vec.Vec.push out i5
    ok (d, out1)
  | 19#uscalar =>
    let (o, d1) ← alloc.collections.vec_deque.VecDeque.remove d i3
    let i5 ← or_none o
    let out1 ← alloc.vec.Vec.push out i5
    ok (d1, out1)
  | 20#uscalar =>
    let (o, front_mut_back) ← alloc.collections.vec_deque.VecDeque.front_mut d
    match o with
    | none => let d1 := front_mut_back none
              ok (d1, out)
    | some y => let y1 ← y + v
                let d1 := front_mut_back (some y1)
                ok (d1, out)
  | 21#uscalar =>
    let (o, back_mut_back) ← alloc.collections.vec_deque.VecDeque.back_mut d
    match o with
    | none => let d1 := back_mut_back none
              ok (d1, out)
    | some y => let y1 ← y + v
                let d1 := back_mut_back (some y1)
                ok (d1, out)
  | 22#uscalar =>
    let (o, get_mut_back) ← alloc.collections.vec_deque.VecDeque.get_mut d i3
    match o with
    | none => let d1 := get_mut_back none
              ok (d1, out)
    | some y => let y1 ← y + v
                let d1 := get_mut_back (some y1)
                ok (d1, out)
  | 23#uscalar =>
    let i5 ← alloc.collections.vec_deque.VecDeque.len d
    if i3 < i5
    then
      let i6 ←
        alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
          d i3
      let out1 ← alloc.vec.Vec.push out i6
      ok (d, out1)
    else
      if v = 0#u64
      then
        let i6 ←
          alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index
            d i3
        let out1 ← alloc.vec.Vec.push out i6
        ok (d, out1)
      else ok (d, out)
  | 24#uscalar =>
    let i5 ← alloc.collections.vec_deque.VecDeque.len d
    if i3 < i5
    then
      let (_, index_mut_back) ←
        alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexMutUsizeT.index_mut
          d i3
      let d1 := index_mut_back v
      ok (d1, out)
    else
      if v = 0#u64
      then
        let (_, index_mut_back) ←
          alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexMutUsizeT.index_mut
            d i3
        let d1 := index_mut_back v
        ok (d1, out)
      else ok (d, out)
  | 25#uscalar =>
    let d1 ←
      alloc.collections.vec_deque.VecDeque.retain
        deque_step.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool d v
    ok (d1, out)
  | 26#uscalar =>
    let i5 ← i3 + 2#usize
    let d1 ← alloc.collections.vec_deque.VecDeque.truncate d i5
    ok (d1, out)
  | 27#uscalar =>
    let b ←
      alloc.collections.vec_deque.VecDeque.contains core.cmp.PartialEqU64 d v
    let i5 ← flag b
    let out1 ← alloc.vec.Vec.push out i5
    ok (d, out1)
  | 28#uscalar =>
    let i5 ← alloc.collections.vec_deque.VecDeque.len d
    if i3 <= i5
    then
      let d1 ← alloc.collections.vec_deque.VecDeque.insert d i3 v
      ok (d1, out)
    else
      if v = 0#u64
      then
        let d1 ← alloc.collections.vec_deque.VecDeque.insert d i3 v
        ok (d1, out)
      else ok (d, out)
  | _ =>
    let d1 ←
      if v < 1#u64
      then alloc.collections.vec_deque.VecDeque.clear d
      else ok d
    let b ← alloc.collections.vec_deque.VecDeque.is_empty d1
    let i5 ← flag b
    let out1 ← alloc.vec.Vec.push out i5
    ok (d1, out1)

/-- [chain_model_test::c_deque_calls]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_deque_calls_loop.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (d : alloc.collections.vec_deque.VecDeque Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.vec_deque.VecDeque Std.U64 Global) × (alloc.vec.Vec
    Std.U64)) ((alloc.collections.vec_deque.VecDeque Std.U64 Global) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out))
  | some i =>
    let i1 ← Slice.index_usize a i
    let (d1, out1) ← deque_step d out i1
    ok (cont (iter1, d1, out1))

/-- [chain_model_test::c_deque_calls]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_deque_calls_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (d : alloc.collections.vec_deque.VecDeque Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result ((alloc.collections.vec_deque.VecDeque Std.U64 Global) ×
    (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, d1, out1) => c_deque_calls_loop.body a iter1 d1 out1)
    (iter, d, out)

/-- [chain_model_test::c_deque_calls]:
    Source: 'model-test/src/lib.rs' -/
def c_deque_calls (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let d ← alloc.collections.vec_deque.VecDequeTGlobal.new Std.U64
  let i := Slice.len a
  let (d1, out) ←
    c_deque_calls_loop { start := 0#usize, «end» := i } a d (alloc.vec.Vec.new
      Std.U64)
  items out d1

/-- [chain_model_test::c_deque_whole]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_deque_whole_loop0.body
  (iter : alloc.collections.vec_deque.iter.Iter Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.vec_deque.iter.Iter Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [chain_model_test::c_deque_whole]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_deque_whole_loop0
  (iter : alloc.collections.vec_deque.iter.Iter Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_deque_whole_loop0.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_deque_whole]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_deque_whole_loop1.body
  (iter : alloc.collections.vec_deque.into_iter.IntoIter Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.vec_deque.into_iter.IntoIter Std.U64
    Global) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [chain_model_test::c_deque_whole]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_deque_whole_loop1
  (iter : alloc.collections.vec_deque.into_iter.IntoIter Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_deque_whole_loop1.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_deque_whole]:
    Source: 'model-test/src/lib.rs' -/
def c_deque_whole (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let h ← i / 2#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := h }
  let d ← deque_of s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a { start := h }
  let e ← deque_of s1
  let empty ←
    alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default
      Std.U64
  let sized ←
    alloc.collections.vec_deque.VecDequeTGlobal.with_capacity Std.U64 h
  let b ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreCmpPartialEqVecDeque.eq
      core.cmp.PartialEqU64 d e
  let i1 ← flag b
  let vd ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone
      core.clone.CloneU64 core.core.clone.CloneGlobal d
  let b1 ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreCmpPartialEqVecDeque.eq
      core.cmp.PartialEqU64 d vd
  let i2 ← flag b1
  let b2 ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreCmpPartialEqVecDeque.eq
      core.cmp.PartialEqU64 d empty
  let i3 ← flag b2
  let b3 ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreCmpPartialEqVecDeque.eq
      core.cmp.PartialEqU64 sized empty
  let i4 ← flag b3
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i1, i2, i3, i4 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let iter ←
    SharedAVecDeque.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
      d
  let out ← c_deque_whole_loop0 iter ret
  let iter1 ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      e
  c_deque_whole_loop1 iter1 out

/-- [chain_model_test::c_deque_iter_mut]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_deque_iter_mut_loop.body
  (iter : alloc.collections.vec_deque.iter_mut.IterMut Std.U64)
  (back : alloc.collections.vec_deque.iter_mut.IterMut Std.U64 →
  alloc.collections.vec_deque.iter_mut.IterMut Std.U64) (sum : Std.U64) :
  Result (ControlFlow ((alloc.collections.vec_deque.iter_mut.IterMut Std.U64) ×
    (alloc.collections.vec_deque.iter_mut.IterMut Std.U64 →
    alloc.collections.vec_deque.iter_mut.IterMut Std.U64) × Std.U64)
    (alloc.collections.vec_deque.iter_mut.IterMut Std.U64))
  := do
  let (o, iter1, next_back) ←
    alloc.collections.vec_deque.iter_mut.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next
      iter
  match o with
  | none => ok (done (let im := next_back iter1 none
                      back im))
  | some v =>
    let sum1 ← sum + v
    ok (cont (iter1, fun im => let im1 := next_back im (some sum1)
                               back im1, sum1))

/-- [chain_model_test::c_deque_iter_mut]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_deque_iter_mut_loop
  (iter : alloc.collections.vec_deque.iter_mut.IterMut Std.U64)
  (back : alloc.collections.vec_deque.iter_mut.IterMut Std.U64 →
  alloc.collections.vec_deque.iter_mut.IterMut Std.U64) (sum : Std.U64) :
  Result (alloc.collections.vec_deque.iter_mut.IterMut Std.U64)
  := do
  loop
    (fun (iter1, back1, sum1) => c_deque_iter_mut_loop.body iter1 back1 sum1)
    (iter, back, sum)

/-- [chain_model_test::c_deque_iter_mut]:
    Source: 'model-test/src/lib.rs' -/
def c_deque_iter_mut (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let d ← deque_of a
  let (iter, iter_mut_back) ← alloc.collections.vec_deque.VecDeque.iter_mut d
  let back ← c_deque_iter_mut_loop iter (fun im => im) 0#u64
  let d1 := iter_mut_back back
  items (alloc.vec.Vec.new Std.U64) d1

/-- [chain_model_test::c_bytes_make]:
    Source: 'model-test/src/lib.rs' -/
def c_bytes_make (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let s := alloc.vec.Vec.deref v
  let x ← bytes.bytes.Bytes.copy_from_slice s
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
  let y ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v1
  let z ←
    core.convert.IntoFrom.into bytes.bytes.Bytes.Insts.CoreConvertFromVecU8 v
  let empty ← bytes.bytes.Bytes.Insts.CoreDefaultDefault.default
  let i ← bytes.bytes.Bytes.len x
  let i1 ← lift (UScalar.cast .U64 i)
  let b ← bytes.bytes.Bytes.is_empty y
  let i2 ← flag b
  let b1 ← bytes.bytes.Bytes.new
  let i3 ← bytes.bytes.Bytes.len b1
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← bytes.bytes.Bytes.len empty
  let i6 ← lift (UScalar.cast .U64 i5)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i1, i2, i4, i6 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref x
  let ret1 ← widen ret s1
  let s2 ← bytes.bytes.Bytes.Insts.CoreConvertAsRefSliceU8.as_ref y
  let ret2 ← widen ret1 s2
  let b2 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone z
  let s3 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b2
  let ret3 ← widen ret2 s3
  let s4 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref z
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
  let s5 := alloc.vec.Vec.deref v2
  let ret4 ← widen ret3 s5
  let v3 ← alloc.vec.VecU8.Insts.CoreConvertFromBytes.from z
  let s6 := alloc.vec.Vec.deref v3
  widen ret4 s6

/-- [chain_model_test::c_bytes_slice]:
    Source: 'model-test/src/lib.rs' -/
def c_bytes_slice (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let x ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 7#u64)
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (i3 &&& 7#u64)
  let j ← lift (UScalar.cast .Usize i4)
  let i5 ← Slice.index_usize a 2#usize
  let i6 ← lift (i5 &&& 7#u64)
  match i6 with
  | 0#uscalar =>
    let b ←
      bytes.bytes.Bytes.slice
        (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize) x
        { start := i2, «end» := j }
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    widen (alloc.vec.Vec.new Std.U64) s
  | 1#uscalar =>
    let b ←
      bytes.bytes.Bytes.slice
        (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize) x
        { start := i2, «end» := j }
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    widen (alloc.vec.Vec.new Std.U64) s
  | 2#uscalar =>
    let b ←
      bytes.bytes.Bytes.slice
        (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.Usize) x
        { start := i2 }
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    widen (alloc.vec.Vec.new Std.U64) s
  | 3#uscalar =>
    let b ←
      bytes.bytes.Bytes.slice
        (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.Usize) x
        { «end» := j }
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    widen (alloc.vec.Vec.new Std.U64) s
  | 4#uscalar =>
    let b ←
      bytes.bytes.Bytes.slice
        (core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds Std.Usize) x ()
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    widen (alloc.vec.Vec.new Std.U64) s
  | 5#uscalar =>
    let ri ← core.ops.range.RangeInclusive.new i2 j
    let b ←
      bytes.bytes.Bytes.slice
        (core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds Std.Usize)
        x ri
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    widen (alloc.vec.Vec.new Std.U64) s
  | 6#uscalar =>
    let b ←
      bytes.bytes.Bytes.slice
        (core.ops.range.RangeToInclusive.Insts.CoreOpsRangeRangeBounds
        Std.Usize) x { «end» := j }
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    widen (alloc.vec.Vec.new Std.U64) s
  | _ =>
    let i7 ← Slice.index_usize a 0#usize
    let i8 ← lift (UScalar.cast .Usize i7)
    let i9 ← Slice.index_usize a 1#usize
    let i10 ← lift (UScalar.cast .Usize i9)
    let ri ← core.ops.range.RangeInclusive.new i8 i10
    let b ←
      bytes.bytes.Bytes.slice
        (core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds Std.Usize)
        x ri
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    widen (alloc.vec.Vec.new Std.U64) s

/-- [chain_model_test::c_bytes_split]:
    Source: 'model-test/src/lib.rs' -/
def c_bytes_split (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let x ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 7#u64)
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← Slice.index_usize a 2#usize
  let i4 ← lift (i3 &&& 3#u64)
  let (x1, out) ←
    match i4 with
    | 0#uscalar =>
      do
      let (b, x2) ← bytes.bytes.Bytes.split_to x i2
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
      let out1 ← widen (alloc.vec.Vec.new Std.U64) s
      ok (x2, out1)
    | 1#uscalar =>
      do
      let (b, x2) ← bytes.bytes.Bytes.split_off x i2
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
      let out1 ← widen (alloc.vec.Vec.new Std.U64) s
      ok (x2, out1)
    | 2#uscalar =>
      do
      let x2 ← bytes.bytes.Bytes.truncate x i2
      ok (x2, alloc.vec.Vec.new Std.U64)
    | _ =>
      do
      let x2 ← bytes.bytes.Bytes.clear x
      ok (x2, alloc.vec.Vec.new Std.U64)
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref x1
  widen out s

/-- [chain_model_test::c_bytes_order]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_bytes_order_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (i1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        i
    let i2 ← i1 * 85#u8
    let v1 := index_mut_back i2
    ok (cont (iter1, v1))

/-- [chain_model_test::c_bytes_order]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_bytes_order_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, v1) => c_bytes_order_loop.body iter1 v1)
    (iter, v)

/-- [chain_model_test::c_bytes_order]:
    Source: 'model-test/src/lib.rs' -/
def c_bytes_order (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let i := alloc.vec.Vec.len v
  let v1 ← c_bytes_order_loop { start := 0#usize, «end» := i } v
  let i1 := alloc.vec.Vec.len v1
  let h ← i1 / 2#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      v1 { «end» := h }
  let x ← bytes.bytes.Bytes.copy_from_slice s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v1 { start := h }
  let y ← bytes.bytes.Bytes.copy_from_slice s1
  let b ← bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq x y
  let i2 ← flag b
  let b1 ←
    core.cmp.PartialEq.ne.trait_default
      bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes x y
  let i3 ← flag b1
  let o ← bytes.bytes.Bytes.Insts.CoreCmpOrd.cmp x y
  let i4 ← order o
  let b2 ←
    core.cmp.PartialOrd.lt.trait_default
      bytes.bytes.Bytes.Insts.CoreCmpPartialOrdBytes x y
  let i5 ← flag b2
  let b3 ←
    core.cmp.PartialOrd.ge.trait_default
      bytes.bytes.Bytes.Insts.CoreCmpPartialOrdBytes x y
  let i6 ← flag b3
  let y1 ←
    lift (Std.Array.to_slice (Array.make 5#usize [ i2, i3, i4, i5, i6 ] : Array
      Std.U64 5#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v1 { start := h }
  let b4 ← bytes.bytes.Bytes.Insts.CoreCmpPartialEqSliceU8.eq x s2
  let i7 ← flag b4
  let ret1 ← alloc.vec.Vec.push ret i7
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v1 { start := h }
  let b5 ←
    core.cmp.PartialEq.ne.trait_default
      bytes.bytes.Bytes.Insts.CoreCmpPartialEqSliceU8 x s3
  let i8 ← flag b5
  let ret2 ← alloc.vec.Vec.push ret1 i8
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v1 { start := h }
  let b6 ← SliceU8.Insts.CoreCmpPartialEqBytes.eq s4 x
  let i9 ← flag b6
  let ret3 ← alloc.vec.Vec.push ret2 i9
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v1 { start := h }
  let b7 ←
    bytes.bytes.Bytes.Insts.CoreCmpPartialEqSharedAT.eq
      bytes.bytes.Bytes.Insts.CoreCmpPartialEqSliceU8 x s5
  let i10 ← flag b7
  let ret4 ← alloc.vec.Vec.push ret3 i10
  let b8 ← bytes.bytes.Bytes.Insts.CoreCmpPartialEqVecU8.eq x v1
  let i11 ← flag b8
  let ret5 ← alloc.vec.Vec.push ret4 i11
  let b9 ← alloc.vec.VecU8.Insts.CoreCmpPartialEqBytes.eq v1 x
  let i12 ← flag b9
  alloc.vec.Vec.push ret5 i12

/-- [chain_model_test::c_bytes_keys]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_bytes_keys_loop0.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (m : alloc.collections.btree.map.BTreeMap bytes.bytes.Bytes Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap bytes.bytes.Bytes Std.U64 Global) ×
    (alloc.vec.Vec Std.U64)) ((alloc.collections.btree.map.BTreeMap
    bytes.bytes.Bytes Std.U64 Global) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, out))
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (i1 &&& 1#u64)
    let i3 ← lift (UScalar.cast .U8 i2)
    let i4 ← Slice.index_usize a i
    let i5 ← i4 >>> 1#i32
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← lift (UScalar.cast .U8 i6)
    let i8 ← Slice.index_usize a i
    let i9 ← i8 >>> 2#i32
    let i10 ← lift (i9 &&& 3#u64)
    let i11 ← lift (UScalar.cast .Usize i10)
    let i12 ← i11 % 3#usize
    let part ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
        (Array.make 2#usize [ i3, i7 ]) { «end» := i12 }
    let o1 ←
      alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        bytes.bytes.Bytes.Insts.CoreBorrowBorrowSliceU8
        bytes.bytes.Bytes.Insts.CoreCmpOrd (Slice.Insts.CoreCmpOrd
        core.cmp.OrdU8) m part
    let i13 ← «at» o1
    let out1 ← alloc.vec.Vec.push out i13
    let b ← bytes.bytes.Bytes.copy_from_slice part
    let i14 ← Slice.index_usize a i
    let i15 ← i14 >>> 4#i32
    let i16 ← lift (i15 &&& 7#u64)
    let (o2, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        bytes.bytes.Bytes.Insts.CoreCmpOrd m b i16
    let i17 ← or_none o2
    let out2 ← alloc.vec.Vec.push out1 i17
    ok (cont (iter1, m1, out2))

/-- [chain_model_test::c_bytes_keys]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_bytes_keys_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (m : alloc.collections.btree.map.BTreeMap bytes.bytes.Bytes Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result ((alloc.collections.btree.map.BTreeMap bytes.bytes.Bytes Std.U64
    Global) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, m1, out1) => c_bytes_keys_loop0.body a iter1 m1 out1)
    (iter, m, out)

/-- [chain_model_test::c_bytes_keys]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_bytes_keys_loop1.body
  (iter : alloc.collections.btree.map.Iter bytes.bytes.Bytes Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter bytes.bytes.Bytes
    Std.U64) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref k
    let out1 ← widen out s
    let out2 ← alloc.vec.Vec.push out1 v
    ok (cont (iter1, out2))

/-- [chain_model_test::c_bytes_keys]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_bytes_keys_loop1
  (iter : alloc.collections.btree.map.Iter bytes.bytes.Bytes Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_bytes_keys_loop1.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_bytes_keys]:
    Source: 'model-test/src/lib.rs' -/
def c_bytes_keys (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new bytes.bytes.Bytes Std.U64
  let i := Slice.len a
  let (m1, out) ←
    c_bytes_keys_loop0 { start := 0#usize, «end» := i } a m (alloc.vec.Vec.new
      Std.U64)
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m1
  c_bytes_keys_loop1 iter out

/-- [chain_model_test::c_bytes_mut]:
    Source: 'model-test/src/lib.rs' -/
def c_bytes_mut (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let x ← bytes.bytes_mut.BytesMut.new
  let s := alloc.vec.Vec.deref v
  let x1 ← bytes.bytes_mut.BytesMut.extend_from_slice x s
  let i := alloc.vec.Vec.len v
  let y ← bytes.bytes_mut.BytesMut.with_capacity i
  let i1 := alloc.vec.Vec.len v
  let i2 ← i1 / 2#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := i2 }
  let y1 ← bytes.bytes_mut.BytesMut.extend_from_slice y s1
  let s2 ← bytes.bytes_mut.BytesMut.Insts.CoreOpsDerefDerefSliceU8.deref x1
  let y2 ← bytes.bytes_mut.BytesMut.extend_from_slice y1 s2
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v ()
  let z ← bytes.bytes_mut.BytesMut.Insts.CoreConvertFromSharedASliceU8.from s3
  let i3 ← bytes.bytes_mut.BytesMut.len x1
  let i4 ← lift (UScalar.cast .U64 i3)
  let b ← bytes.bytes_mut.BytesMut.is_empty y2
  let i5 ← flag b
  let y3 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i4, i5 ] : Array Std.U64
      2#usize))
  let ret := alloc.slice.Slice.into_vec y3
  let b1 ← bytes.bytes_mut.BytesMut.freeze x1
  let s4 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b1
  let ret1 ← widen ret s4
  let b2 ← bytes.bytes_mut.BytesMut.freeze y2
  let s5 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b2
  let ret2 ← widen ret1 s5
  let s6 ← bytes.bytes_mut.BytesMut.Insts.CoreOpsDerefDerefSliceU8.deref z
  widen ret2 s6

/-- [chain_model_test::c_time_make]:
    Source: 'model-test/src/lib.rs' -/
def c_time_make (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← core.time.Duration.from_millis i
  let i1 ← Slice.index_usize a 1#usize
  let y ← core.time.Duration.from_secs i1
  let i2 ← Slice.index_usize a 2#usize
  let z ← core.time.Duration.from_nanos i2
  let i3 ← Slice.index_usize a 3#usize
  let w ← core.time.Duration.from_micros i3
  let zero ← core.time.Duration.Insts.CoreDefaultDefault.default
  let i4 ← core.time.Duration.as_secs x
  let i5 ← core.time.Duration.as_secs y
  let i6 ← core.time.Duration.as_secs z
  let i7 ← core.time.Duration.as_secs w
  let d ← core.time.Duration.ZERO
  let b ← core.time.Duration.Insts.CoreCmpPartialEqDuration.eq zero d
  let i8 ← flag b
  let y1 ←
    lift (Std.Array.to_slice (Array.make 5#usize [ i4, i5, i6, i7, i8 ] : Array
      Std.U64 5#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let i9 ← core.time.Duration.as_millis x
  let i10 ← lift (UScalar.cast .U64 i9)
  let ret1 ← alloc.vec.Vec.push ret i10
  let i11 ← core.time.Duration.as_millis z
  let i12 ← lift (UScalar.cast .U64 i11)
  let ret2 ← alloc.vec.Vec.push ret1 i12
  let i13 ← core.time.Duration.as_millis y
  let i14 ← i13 >>> 64#i32
  let i15 ← lift (UScalar.cast .U64 i14)
  let ret3 ← alloc.vec.Vec.push ret2 i15
  let i16 ← core.time.Duration.as_micros w
  let i17 ← lift (UScalar.cast .U64 i16)
  let ret4 ← alloc.vec.Vec.push ret3 i17
  let i18 ← core.time.Duration.as_micros z
  let i19 ← lift (UScalar.cast .U64 i18)
  let ret5 ← alloc.vec.Vec.push ret4 i19
  let i20 ← core.time.Duration.as_micros y
  let i21 ← i20 >>> 64#i32
  let i22 ← lift (UScalar.cast .U64 i21)
  let ret6 ← alloc.vec.Vec.push ret5 i22
  let d1 ← core.time.Duration.Insts.CoreCloneClone.clone z
  let i23 ← core.time.Duration.as_nanos d1
  let i24 ← lift (UScalar.cast .U64 i23)
  alloc.vec.Vec.push ret6 i24

/-- [chain_model_test::span]:
    Source: 'model-test/src/lib.rs' -/
def span (s : Std.U64) (n : Std.U64) : Result core.time.Duration := do
  let i ← n % 1000000000#u64
  let i1 ← lift (UScalar.cast .U32 i)
  core.time.Duration.new s i1

/-- [chain_model_test::shown]:
    Source: 'model-test/src/lib.rs' -/
def shown
  (out : alloc.vec.Vec Std.U64) (d : Option core.time.Duration) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match d with
  | none => alloc.vec.Vec.push out NONE
  | some d1 =>
    let i ← core.time.Duration.as_secs d1
    let out1 ← alloc.vec.Vec.push out i
    let i1 ← core.time.Duration.subsec_nanos d1
    let i2 ← lift (UScalar.cast .U64 i1)
    alloc.vec.Vec.push out1 i2

/-- [chain_model_test::c_time_add]:
    Source: 'model-test/src/lib.rs' -/
def c_time_add (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let x ← span i i1
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← Slice.index_usize a 3#usize
  let y ← span i2 i3
  let i4 := Slice.len a
  let i5 ← i4 % 4#usize
  match i5.val with
  | 0 =>
    let d ← core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add x y
    shown (alloc.vec.Vec.new Std.U64) (some d)
  | 1 =>
    let d ← core.time.Duration.Insts.CoreOpsArithSubDurationDuration.sub x x
    let out ← shown (alloc.vec.Vec.new Std.U64) (some d)
    let d1 ← core.time.Duration.Insts.CoreOpsArithSubDurationDuration.sub x y
    shown out (some d1)
  | 2 =>
    let i6 ← Slice.index_usize a 3#usize
    let i7 ← lift (UScalar.cast .U32 i6)
    let d ← core.time.Duration.Insts.CoreOpsArithDivU32Duration.div x i7
    shown (alloc.vec.Vec.new Std.U64) (some d)
  | _ =>
    let o ← core.time.Duration.checked_add x y
    let out ← shown (alloc.vec.Vec.new Std.U64) o
    let d ← core.time.Duration.saturating_add x y
    let out1 ← shown out (some d)
    let d1 ← core.time.Duration.saturating_sub x y
    let out2 ← shown out1 (some d1)
    let i6 ← Slice.index_usize a 3#usize
    let i7 ← lift (UScalar.cast .U32 i6)
    let d2 ← core.time.Duration.saturating_mul x i7
    let out3 ← shown out2 (some d2)
    let i8 ← Slice.index_usize a 3#usize
    let i9 ← lift (UScalar.cast .U32 i8)
    let o1 ← core.time.Duration.checked_mul x i9
    shown out3 o1

/-- [chain_model_test::c_time_new]:
    Source: 'model-test/src/lib.rs' -/
def c_time_new (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← lift (UScalar.cast .U32 i1)
  let d ← core.time.Duration.new i i2
  let out ← shown (alloc.vec.Vec.new Std.U64) (some d)
  let d1 ← core.time.Duration.MAX
  shown out (some d1)

/-- [chain_model_test::c_time_compare]:
    Source: 'model-test/src/lib.rs' -/
def c_time_compare (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let x ← span i i1
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← Slice.index_usize a 3#usize
  let y ← span i2 i3
  let b ←
    core.cmp.PartialOrd.lt.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration x y
  let i4 ← flag b
  let b1 ←
    core.cmp.PartialOrd.le.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration x y
  let i5 ← flag b1
  let b2 ←
    core.cmp.PartialOrd.gt.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration x y
  let i6 ← flag b2
  let b3 ←
    core.cmp.PartialOrd.ge.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration x y
  let i7 ← flag b3
  let b4 ←
    core.cmp.PartialEq.ne.trait_default
      core.time.Duration.Insts.CoreCmpPartialEqDuration x y
  let i8 ← flag b4
  let y1 ←
    lift (Std.Array.to_slice (Array.make 5#usize [ i4, i5, i6, i7, i8 ] : Array
      Std.U64 5#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let d ←
    core.cmp.Ord.min.trait_default core.time.Duration.Insts.CoreCmpOrd x y
  let ret1 ← shown ret (some d)
  let d1 ← core.cmp.Ord.max.trait_default core.time.Duration.Insts.CoreCmpOrd x y
  shown ret1 (some d1)

/-- [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_option_more::{closure#2}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_option_more.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_option_more.closure_2) (tupled_args : Std.U64) : Result Std.U64 := do
  tupled_args + 1#u64

/-- Trait implementation: [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_option_more::{closure#2}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_option_more.closure_2 Std.U64 Std.U64 := {
  call_once :=
    c_option_more.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_option_more::{closure#1}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_option_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_option_more.closure_1) (_ : Unit) : Result Std.U64 := do
  ok 51#u64

/-- Trait implementation: [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_option_more::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_option_more.closure_1 Unit Std.U64 := {
  call_once :=
    c_option_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_option_more::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_option_more.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_option_more.closure) (_ : Unit) : Result Std.U64 := do
  ok 50#u64

/-- Trait implementation: [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_option_more::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_option_more.closure Unit Std.U64 := {
  call_once :=
    c_option_more.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(), core::option::Option<u64>> for chain_model_test::c_option_more::{closure#4}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_option_more.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once
  (c : c_option_more.closure_4) (_ : Unit) : Result (Option Std.U64) := do
  ok c

/-- Trait implementation: [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(), core::option::Option<u64>> for chain_model_test::c_option_more::{closure#4}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionU64 :
  core.ops.function.FnOnce c_option_more.closure_4 Unit (Option Std.U64) := {
  call_once :=
    c_option_more.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once
}

/-- [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(u64,), bool> for chain_model_test::c_option_more::{closure#3}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_option_more.closure_3.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once
  (c : c_option_more.closure_3) (tupled_args : Std.U64) : Result Bool := do
  ok (tupled_args < 4#u64)

/-- Trait implementation: [chain_model_test::c_option_more::{impl core::ops::function::FnOnce<(u64,), bool> for chain_model_test::c_option_more::{closure#3}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_more.closure_3.Insts.CoreOpsFunctionFnOnceTupleU64Bool :
  core.ops.function.FnOnce c_option_more.closure_3 Std.U64 Bool := {
  call_once :=
    c_option_more.closure_3.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once
}

/-- [chain_model_test::c_option_more]:
    Source: 'model-test/src/lib.rs' -/
def c_option_more (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← maybe i
  let i1 ← Slice.index_usize a 1#usize
  let y ← maybe i1
  let b ←
    core.option.Option.is_none_or
      c_option_more.closure_3.Insts.CoreOpsFunctionFnOnceTupleU64Bool x ()
  let i2 ← flag b
  let o ← core.option.Option.or x y
  let i3 ← or_none o
  let o1 ←
    core.option.Option.or_else
      c_option_more.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionU64 x y
  let i4 ← or_none o1
  let o2 ← core.option.Option.xor x y
  let i5 ← or_none o2
  let y1 ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i2, i3, i4, i5 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let i6 ←
    core.option.Option.unwrap_or_else
      c_option_more.closure.Insts.CoreOpsFunctionFnOnceTupleU64 x ()
  let ret1 ← alloc.vec.Vec.push ret i6
  let i7 ←
    core.option.Option.map_or_else
      c_option_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64
      c_option_more.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64 x () ()
  let ret2 ← alloc.vec.Vec.push ret1 i7
  let o3 ← core.option.Option.as_ref x
  let i8 ← «at» o3
  let ret3 ← alloc.vec.Vec.push ret2 i8
  let o4 ← core.option.Option.as_ref x
  let o5 ← core.option.OptionShared0T.copied core.marker.CopyU64 o4
  let i9 ← or_none o5
  let ret4 ← alloc.vec.Vec.push ret3 i9
  let o6 ← core.option.Option.as_ref y
  let o7 ← core.option.OptionShared0T.cloned core.clone.CloneU64 o6
  let i10 ← or_none o7
  let ret5 ← alloc.vec.Vec.push ret4 i10
  let o8 ← core.option.Option.and x y
  let i11 ← or_none o8
  let ret6 ← alloc.vec.Vec.push ret5 i11
  let o9 ← core.option.Option.zip x y
  let ret7 ← pair ret6 o9
  let i12 ← Slice.index_usize a 2#usize
  let i13 ← lift (i12 &&& 1#u64)
  let nested ← if i13 = 1#u64
               then ok (some x)
               else ok none
  let o10 ← core.option.OptionOption.flatten nested
  let i14 ← or_none o10
  let ret8 ← alloc.vec.Vec.push ret7 i14
  let r ← core.option.Option.ok_or x 7#u64
  match r with
  | core.result.Result.Ok v => alloc.vec.Vec.push ret8 v
  | core.result.Result.Err e =>
    let i15 ← e + 60#u64
    alloc.vec.Vec.push ret8 i15

/-- [chain_model_test::c_option_mut::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_option_mut::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_option_mut.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_option_mut.closure) (_ : Unit) : Result Std.U64 := do
  ok 30#u64

/-- Trait implementation: [chain_model_test::c_option_mut::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_option_mut::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_option_mut.closure.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_option_mut.closure Unit Std.U64 := {
  call_once :=
    c_option_mut.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [chain_model_test::c_option_mut]:
    Source: 'model-test/src/lib.rs' -/
def c_option_mut (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 1#usize
  let x ← maybe i
  let (i1, get_or_insert_back) ← core.option.Option.get_or_insert x 20#u64
  let i2 ← i1 + 1#u64
  let x1 := get_or_insert_back i2
  let i3 ← or_none x1
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i3
  let i4 ← Slice.index_usize a 2#usize
  let x2 ← maybe i4
  let (i5, get_or_insert_with_back) ←
    core.option.Option.get_or_insert_with
      c_option_mut.closure.Insts.CoreOpsFunctionFnOnceTupleU64 x2 ()
  let i6 ← i5 + 1#u64
  let x3 := get_or_insert_with_back i6
  let i7 ← or_none x3
  let out1 ← alloc.vec.Vec.push out i7
  let i8 ← Slice.index_usize a 3#usize
  let x4 ← maybe i8
  let (i9, insert_back) ← core.option.Option.insert x4 40#u64
  let i10 ← i9 + 1#u64
  let x5 := insert_back i10
  let i11 ← or_none x5
  let out2 ← alloc.vec.Vec.push out1 i11
  let i12 ← Slice.index_usize a 0#usize
  let x6 ← maybe i12
  let (o, x7) ← core.option.Option.replace x6 41#u64
  let i13 ← or_none o
  let out3 ← alloc.vec.Vec.push out2 i13
  let (o1, x8) := core.option.Option.take x7
  let i14 ← or_none o1
  let out4 ← alloc.vec.Vec.push out3 i14
  let i15 ← or_none x8
  alloc.vec.Vec.push out4 i15

/-- [chain_model_test::c_option_order]:
    Source: 'model-test/src/lib.rs' -/
def c_option_order (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← maybe i
  let i1 ← Slice.index_usize a 1#usize
  let y ← maybe i1
  let b ←
    core.cmp.PartialOrd.lt.trait_default
      (core.option.Option.Insts.CoreCmpPartialOrdOption core.cmp.PartialOrdU64)
      x y
  let i2 ← flag b
  let b1 ←
    core.cmp.PartialOrd.le.trait_default
      (core.option.Option.Insts.CoreCmpPartialOrdOption core.cmp.PartialOrdU64)
      x y
  let i3 ← flag b1
  let b2 ←
    core.cmp.PartialOrd.gt.trait_default
      (core.option.Option.Insts.CoreCmpPartialOrdOption core.cmp.PartialOrdU64)
      x y
  let i4 ← flag b2
  let b3 ←
    core.cmp.PartialOrd.ge.trait_default
      (core.option.Option.Insts.CoreCmpPartialOrdOption core.cmp.PartialOrdU64)
      x y
  let i5 ← flag b3
  let b4 ←
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64) x
      y
  let i6 ← flag b4
  let y1 ←
    lift (Std.Array.to_slice (Array.make 5#usize [ i2, i3, i4, i5, i6 ] : Array
      Std.U64 5#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let o ←
    core.cmp.Ord.max.trait_default (core.option.Option.Insts.CoreCmpOrd
      core.cmp.OrdU64) x y
  let i7 ← or_none o
  let ret1 ← alloc.vec.Vec.push ret i7
  let o1 ←
    core.cmp.Ord.min.trait_default (core.option.Option.Insts.CoreCmpOrd
      core.cmp.OrdU64) x y
  let i8 ← or_none o1
  let ret2 ← alloc.vec.Vec.push ret1 i8
  let o2 ←
    core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
      core.cmp.PartialOrdU64 x y
  match o2 with
  | none => alloc.vec.Vec.push ret2 NONE
  | some o3 => let i9 ← order o3
               alloc.vec.Vec.push ret2 i9

/-- [chain_model_test::c_option_deref]:
    Source: 'model-test/src/lib.rs' -/
def c_option_deref (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let x ←
    if i1 = 1#u64
    then do
         let i2 ← Slice.index_usize a 1#usize
         ok (some i2)
    else ok none
  let o ← core.option.Option.as_deref (core.ops.deref.DerefBoxInst Std.U64) x
  let i2 ← «at» o
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [chain_model_test::c_result_more::{impl core::ops::function::FnOnce<(u64,), core::result::Result<u64, u64>> for chain_model_test::c_result_more::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_result_more.closure.Insts.CoreOpsFunctionFnOnceTupleU64ResultU64U64.call_once
  (c : c_result_more.closure) (tupled_args : Std.U64) :
  Result (core.result.Result Std.U64 Std.U64)
  := do
  if tupled_args < 4#u64
  then ok (core.result.Result.Ok tupled_args)
  else let i ← tupled_args + 20#u64
       ok (core.result.Result.Err i)

/-- Trait implementation: [chain_model_test::c_result_more::{impl core::ops::function::FnOnce<(u64,), core::result::Result<u64, u64>> for chain_model_test::c_result_more::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_result_more.closure.Insts.CoreOpsFunctionFnOnceTupleU64ResultU64U64 :
  core.ops.function.FnOnce c_result_more.closure Std.U64 (core.result.Result
  Std.U64 Std.U64) := {
  call_once :=
    c_result_more.closure.Insts.CoreOpsFunctionFnOnceTupleU64ResultU64U64.call_once
}

/-- [chain_model_test::c_result_more::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_result_more::{closure#2}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_result_more.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_result_more.closure_2) (tupled_args : Std.U64) : Result Std.U64 := do
  tupled_args + 1#u64

/-- Trait implementation: [chain_model_test::c_result_more::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_result_more::{closure#2}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_result_more.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_result_more.closure_2 Std.U64 Std.U64 := {
  call_once :=
    c_result_more.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [chain_model_test::c_result_more::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_result_more::{closure#1}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_result_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_result_more.closure_1) (tupled_args : Std.U64) : Result Std.U64 := do
  tupled_args + 10#u64

/-- Trait implementation: [chain_model_test::c_result_more::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_result_more::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_result_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_result_more.closure_1 Std.U64 Std.U64 := {
  call_once :=
    c_result_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [chain_model_test::c_result_more]:
    Source: 'model-test/src/lib.rs' -/
def c_result_more (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let r ←
    if i1 = 1#u64
    then
      do
      let i2 ← Slice.index_usize a 1#usize
      let i3 ← lift (i2 &&& 7#u64)
      ok (core.result.Result.Ok i3)
    else
      do
      let i2 ← Slice.index_usize a 2#usize
      let i3 ← lift (i2 &&& 7#u64)
      ok (core.result.Result.Err i3)
  let b ← core.result.Result.is_ok r
  let i2 ← flag b
  let i3 ← core.result.Result.unwrap_or_default core.default.DefaultU64 r
  let i4 ←
    core.result.Result.unwrap_or_else
      c_result_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64 r ()
  let i5 ←
    core.result.Result.map_or
      c_result_more.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64 r 30#u64
      ()
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i2, i3, i4, i5 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let r1 ←
    core.result.Result.and_then
      c_result_more.closure.Insts.CoreOpsFunctionFnOnceTupleU64ResultU64U64 r
      ()
  match r1 with
  | core.result.Result.Ok v => alloc.vec.Vec.push ret v
  | core.result.Result.Err e => let i6 ← e + 40#u64
                                alloc.vec.Vec.push ret i6

/-- [chain_model_test::c_non_zero]:
    Source: 'model-test/src/lib.rs' -/
def c_non_zero (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let o ←
    core.num.nonzero.NonZero.new
      U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner i
  let out ←
    match o with
    | none => alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) NONE
    | some x =>
      do
      let i1 ←
        core.num.nonzero.NonZero.get
          U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner x
      let out1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i1
      let i2 ← Slice.index_usize a 3#usize
      let i3 ← U64.Insts.CoreOpsArithDivNonZeroU64NonZeroU64InnerU64.div i2 x
      alloc.vec.Vec.push out1 i3
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← lift (UScalar.cast .U32 i1)
  let o1 ←
    core.num.nonzero.NonZero.new
      U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner i2
  let out1 ←
    match o1 with
    | none => alloc.vec.Vec.push out NONE
    | some x =>
      do
      let nz ←
        core.num.nonzero.NonZero.Insts.CoreCloneClone.clone
          U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner x
      let i3 ←
        core.num.nonzero.NonZero.get
          U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner nz
      let i4 ← lift (UScalar.cast .U64 i3)
      alloc.vec.Vec.push out i4
  let i3 ← Slice.index_usize a 2#usize
  let i4 ← lift (UScalar.cast .Usize i3)
  let o2 ←
    core.num.nonzero.NonZero.new
      Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner i4
  match o2 with
  | none => alloc.vec.Vec.push out1 NONE
  | some x =>
    let i5 ←
      core.num.nonzero.NonZero.get
        Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner x
    let i6 ← lift (UScalar.cast .U64 i5)
    alloc.vec.Vec.push out1 i6

/-- [chain_model_test::c_numbers]:
    Source: 'model-test/src/lib.rs' -/
def c_numbers (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ← Slice.index_usize a 0#usize
  let y ← Slice.index_usize a 1#usize
  let i ← core.num.U64.abs_diff x y
  let i1 ← core.num.U64.saturating_mul x y
  let b ← core.num.U64.is_multiple_of x y
  let i2 ← flag b
  let y1 ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i, i1, i2 ] : Array Std.U64
      3#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let i3 ← lift (UScalar.cast .Usize x)
  let i4 ← lift (UScalar.cast .Usize y)
  let i5 ← core.num.Usize.abs_diff i3 i4
  let i6 ← lift (UScalar.cast .U64 i5)
  let ret1 ← alloc.vec.Vec.push ret i6
  let i7 ← lift (UScalar.cast .Usize x)
  let i8 ← lift (UScalar.cast .Usize y)
  let i9 ← core.num.Usize.saturating_mul i7 i8
  let i10 ← lift (UScalar.cast .U64 i9)
  let ret2 ← alloc.vec.Vec.push ret1 i10
  let i11 ← lift (UScalar.cast .U32 x)
  let i12 ← lift (UScalar.cast .U32 y)
  let i13 ← core.num.U32.saturating_mul i11 i12
  let i14 ← lift (UScalar.cast .U64 i13)
  let ret3 ← alloc.vec.Vec.push ret2 i14
  let i15 ← lift (UScalar.cast .Usize x)
  let i16 ← lift (UScalar.cast .Usize y)
  let b1 ← core.num.Usize.is_multiple_of i15 i16
  let i17 ← flag b1
  let ret4 ← alloc.vec.Vec.push ret3 i17
  let i18 ← lift (UScalar.cast .U16 x)
  let i19 ← core.num.U16.count_ones i18
  let i20 ← lift (UScalar.cast .U64 i19)
  let ret5 ← alloc.vec.Vec.push ret4 i20
  let i21 ← lift (UScalar.cast .U8 x)
  let i22 ← core.num.U8.count_ones i21
  let i23 ← lift (UScalar.cast .U64 i22)
  let ret6 ← alloc.vec.Vec.push ret5 i23
  let i24 ← lift (x &&& 1#u64)
  let i25 ← lift (core.convert.num.FromU64Bool.from (i24 = 1#u64))
  let ret7 ← alloc.vec.Vec.push ret6 i25
  let i26 ← lift (y &&& 1#u64)
  let i27 ← lift (core.convert.num.FromU32Bool.from (i26 = 1#u64))
  let i28 ← lift (UScalar.cast .U64 i27)
  let ret8 ← alloc.vec.Vec.push ret7 i28
  let i29 ← lift (y &&& 2#u64)
  let i30 ← lift (core.convert.num.FromU16Bool.from (i29 = 2#u64))
  let i31 ← lift (UScalar.cast .U64 i30)
  let ret9 ← alloc.vec.Vec.push ret8 i31
  let i32 ← lift (x &&& 2#u64)
  let i33 ← lift (core.convert.num.FromU128Bool.from (i32 = 2#u64))
  let i34 ← lift (UScalar.cast .U64 i33)
  alloc.vec.Vec.push ret9 i34

/-- [chain_model_test::c_div_ceil_u64]:
    Source: 'model-test/src/lib.rs' -/
def c_div_ceil_u64 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← core.num.U64.div_ceil i i1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u8,), u64> for chain_model_test::c_narrowing::{closure#8}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_narrowing.closure_8.Insts.CoreOpsFunctionFnOnceTupleU8U64.call_once
  (c : c_narrowing.closure_8) (tupled_args : Std.U8) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u8,), u64> for chain_model_test::c_narrowing::{closure#8}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_8.Insts.CoreOpsFunctionFnOnceTupleU8U64 :
  core.ops.function.FnOnce c_narrowing.closure_8 Std.U8 Std.U64 := {
  call_once :=
    c_narrowing.closure_8.Insts.CoreOpsFunctionFnOnceTupleU8U64.call_once
}

/-- [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u8,), u64> for chain_model_test::c_narrowing::{closure#7}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_narrowing.closure_7.Insts.CoreOpsFunctionFnOnceTupleU8U64.call_once
  (c : c_narrowing.closure_7) (tupled_args : Std.U8) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u8,), u64> for chain_model_test::c_narrowing::{closure#7}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_7.Insts.CoreOpsFunctionFnOnceTupleU8U64 :
  core.ops.function.FnOnce c_narrowing.closure_7 Std.U8 Std.U64 := {
  call_once :=
    c_narrowing.closure_7.Insts.CoreOpsFunctionFnOnceTupleU8U64.call_once
}

/-- [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u16,), u64> for chain_model_test::c_narrowing::{closure#6}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_narrowing.closure_6.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once
  (c : c_narrowing.closure_6) (tupled_args : Std.U16) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u16,), u64> for chain_model_test::c_narrowing::{closure#6}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_6.Insts.CoreOpsFunctionFnOnceTupleU16U64 :
  core.ops.function.FnOnce c_narrowing.closure_6 Std.U16 Std.U64 := {
  call_once :=
    c_narrowing.closure_6.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once
}

/-- [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u16,), u64> for chain_model_test::c_narrowing::{closure#5}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_narrowing.closure_5.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once
  (c : c_narrowing.closure_5) (tupled_args : Std.U16) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u16,), u64> for chain_model_test::c_narrowing::{closure#5}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_5.Insts.CoreOpsFunctionFnOnceTupleU16U64 :
  core.ops.function.FnOnce c_narrowing.closure_5 Std.U16 Std.U64 := {
  call_once :=
    c_narrowing.closure_5.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once
}

/-- [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u32,), u64> for chain_model_test::c_narrowing::{closure#4}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_narrowing.closure_4.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once
  (c : c_narrowing.closure_4) (tupled_args : Std.U32) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u32,), u64> for chain_model_test::c_narrowing::{closure#4}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_4.Insts.CoreOpsFunctionFnOnceTupleU32U64 :
  core.ops.function.FnOnce c_narrowing.closure_4 Std.U32 Std.U64 := {
  call_once :=
    c_narrowing.closure_4.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once
}

/-- [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u8,), u64> for chain_model_test::c_narrowing::{closure#3}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_narrowing.closure_3.Insts.CoreOpsFunctionFnOnceTupleU8U64.call_once
  (c : c_narrowing.closure_3) (tupled_args : Std.U8) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u8,), u64> for chain_model_test::c_narrowing::{closure#3}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_3.Insts.CoreOpsFunctionFnOnceTupleU8U64 :
  core.ops.function.FnOnce c_narrowing.closure_3 Std.U8 Std.U64 := {
  call_once :=
    c_narrowing.closure_3.Insts.CoreOpsFunctionFnOnceTupleU8U64.call_once
}

/-- [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u16,), u64> for chain_model_test::c_narrowing::{closure#2}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_narrowing.closure_2.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once
  (c : c_narrowing.closure_2) (tupled_args : Std.U16) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u16,), u64> for chain_model_test::c_narrowing::{closure#2}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_2.Insts.CoreOpsFunctionFnOnceTupleU16U64 :
  core.ops.function.FnOnce c_narrowing.closure_2 Std.U16 Std.U64 := {
  call_once :=
    c_narrowing.closure_2.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once
}

/-- [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u32,), u64> for chain_model_test::c_narrowing::{closure#1}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_narrowing.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once
  (c : c_narrowing.closure_1) (tupled_args : Std.U32) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(u32,), u64> for chain_model_test::c_narrowing::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64 :
  core.ops.function.FnOnce c_narrowing.closure_1 Std.U32 Std.U64 := {
  call_once :=
    c_narrowing.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once
}

/-- [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(usize,), u64> for chain_model_test::c_narrowing::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_narrowing.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
  (c : c_narrowing.closure) (tupled_args : Std.Usize) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [chain_model_test::c_narrowing::{impl core::ops::function::FnOnce<(usize,), u64> for chain_model_test::c_narrowing::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_narrowing.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 :
  core.ops.function.FnOnce c_narrowing.closure Std.Usize Std.U64 := {
  call_once :=
    c_narrowing.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
}

/-- [chain_model_test::c_narrowing]:
    Source: 'model-test/src/lib.rs' -/
def c_narrowing (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ← Slice.index_usize a 0#usize
  let r ← Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x
  let o ← core.result.Result.ok r
  let o1 ←
    core.option.Option.map
      c_narrowing.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 o ()
  let i ← or_none o1
  let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i
  let r1 ← U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from x
  let o2 ← core.result.Result.ok r1
  let o3 ←
    core.option.Option.map
      c_narrowing.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64 o2 ()
  let i1 ← or_none o3
  let out1 ← alloc.vec.Vec.push out i1
  let r2 ← U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from x
  let o4 ← core.result.Result.ok r2
  let o5 ←
    core.option.Option.map
      c_narrowing.closure_2.Insts.CoreOpsFunctionFnOnceTupleU16U64 o4 ()
  let i2 ← or_none o5
  let out2 ← alloc.vec.Vec.push out1 i2
  let r3 ← U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from x
  let o6 ← core.result.Result.ok r3
  let o7 ←
    core.option.Option.map
      c_narrowing.closure_3.Insts.CoreOpsFunctionFnOnceTupleU8U64 o6 ()
  let i3 ← or_none o7
  let out3 ← alloc.vec.Vec.push out2 i3
  let i4 ← lift (UScalar.cast .Usize x)
  let r4 ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i4
  let o8 ← core.result.Result.ok r4
  let o9 ←
    core.option.Option.map
      c_narrowing.closure_4.Insts.CoreOpsFunctionFnOnceTupleU32U64 o8 ()
  let i5 ← or_none o9
  let out4 ← alloc.vec.Vec.push out3 i5
  let i6 ← lift (UScalar.cast .Usize x)
  let r5 ← U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i6
  let o10 ← core.result.Result.ok r5
  let o11 ←
    core.option.Option.map
      c_narrowing.closure_5.Insts.CoreOpsFunctionFnOnceTupleU16U64 o10 ()
  let i7 ← or_none o11
  let out5 ← alloc.vec.Vec.push out4 i7
  let i8 ← lift (UScalar.cast .Usize x)
  let r6 ← U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i8
  let o12 ← core.result.Result.ok r6
  let i9 ← or_none o12
  let out6 ← alloc.vec.Vec.push out5 i9
  let i10 ← lift (UScalar.cast .U128 x)
  let i11 ← Slice.index_usize a 1#usize
  let i12 ← lift (i11 &&& 7#u64)
  let i13 ← i10 <<< i12
  let r7 ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from i13
  let o13 ← core.result.Result.ok r7
  let i14 ← or_none o13
  let out7 ← alloc.vec.Vec.push out6 i14
  let i15 ← lift (UScalar.cast .U32 x)
  let r8 ← U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from i15
  let o14 ← core.result.Result.ok r8
  let o15 ←
    core.option.Option.map
      c_narrowing.closure_6.Insts.CoreOpsFunctionFnOnceTupleU16U64 o14 ()
  let i16 ← or_none o15
  let out8 ← alloc.vec.Vec.push out7 i16
  let i17 ← lift (UScalar.cast .U32 x)
  let r9 ← U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from i17
  let o16 ← core.result.Result.ok r9
  let o17 ←
    core.option.Option.map
      c_narrowing.closure_7.Insts.CoreOpsFunctionFnOnceTupleU8U64 o16 ()
  let i18 ← or_none o17
  let out9 ← alloc.vec.Vec.push out8 i18
  let i19 ← lift (UScalar.cast .U16 x)
  let r10 ← U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from i19
  let o18 ← core.result.Result.ok r10
  let o19 ←
    core.option.Option.map
      c_narrowing.closure_8.Insts.CoreOpsFunctionFnOnceTupleU8U64 o18 ()
  let i20 ← or_none o19
  alloc.vec.Vec.push out9 i20

/-- [chain_model_test::c_slice_ends]:
    Source: 'model-test/src/lib.rs' -/
def c_slice_ends (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let s := alloc.vec.Vec.deref v
  let o ← core.slice.Slice.first_chunk 2#usize s
  let out ←
    match o with
    | none => ok (alloc.vec.Vec.new Std.U64)
    | some x =>
      do
      let s1 ← lift (Array.to_slice x)
      widen (alloc.vec.Vec.new Std.U64) s1
  let s1 := alloc.vec.Vec.deref v
  let o1 ← core.slice.Slice.last_chunk 3#usize s1
  let out1 ←
    match o1 with
    | none => ok out
    | some x => do
                let s2 ← lift (Array.to_slice x)
                widen out s2
  let s2 := alloc.vec.Vec.deref v
  let o2 ← core.slice.Slice.split_last_chunk 2#usize s2
  let out2 ←
    match o2 with
    | none => ok out1
    | some p =>
      do
      let (x, y) := p
      let out3 ← widen out1 x
      let s3 ← lift (Array.to_slice y)
      widen out3 s3
  let s3 := alloc.vec.Vec.deref v
  let o3 ← core.slice.Slice.split_last s3
  let out3 ←
    match o3 with
    | none => ok out2
    | some p =>
      do
      let (x, y) := p
      let i ← lift (UScalar.cast .U64 x)
      let out4 ← alloc.vec.Vec.push out2 i
      widen out4 y
  let i := alloc.vec.Vec.len v
  let h ← i / 2#usize
  let s4 := alloc.vec.Vec.deref v
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := h }
  let b ← core.slice.Slice.starts_with core.cmp.PartialEqU8 s4 s5
  let i1 ← flag b
  let out4 ← alloc.vec.Vec.push out3 i1
  let s6 := alloc.vec.Vec.deref v
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := h }
  let b1 ← core.slice.Slice.ends_with core.cmp.PartialEqU8 s6 s7
  let i2 ← flag b1
  let out5 ← alloc.vec.Vec.push out4 i2
  let s8 := alloc.vec.Vec.deref v
  let s9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := h }
  let b2 ← core.slice.Slice.starts_with core.cmp.PartialEqU8 s8 s9
  let i3 ← flag b2
  let out6 ← alloc.vec.Vec.push out5 i3
  let s10 := alloc.vec.Vec.deref v
  let i4 ← h / 2#usize
  let i5 ← h + i4
  let s11 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := h, «end» := i5 }
  let o4 ←
    core.slice.Slice.strip_prefix (Slice.Insts.CoreSliceSlicePattern Std.U8)
      core.cmp.PartialEqU8 s10 s11
  match o4 with
  | none => ok out6
  | some x => widen out6 x

/-- [chain_model_test::c_slice_order]:
    Source: 'model-test/src/lib.rs' -/
def c_slice_order (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let i := alloc.vec.Vec.len v
  let h ← i / 2#usize
  let x ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := h }
  let y ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := h }
  let o ← Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 x y
  let i1 ← order o
  let b ←
    Shared1A.Insts.CoreCmpPartialOrdShared0B.lt
      (Slice.Insts.CoreCmpPartialOrdSlice core.cmp.PartialOrdU8) x y
  let i2 ← flag b
  let b1 ←
    Shared1A.Insts.CoreCmpPartialOrdShared0B.le
      (Slice.Insts.CoreCmpPartialOrdSlice core.cmp.PartialOrdU8) x y
  let i3 ← flag b1
  let b2 ←
    Shared1A.Insts.CoreCmpPartialOrdShared0B.gt
      (Slice.Insts.CoreCmpPartialOrdSlice core.cmp.PartialOrdU8) x y
  let i4 ← flag b2
  let b3 ←
    Shared1A.Insts.CoreCmpPartialOrdShared0B.ge
      (Slice.Insts.CoreCmpPartialOrdSlice core.cmp.PartialOrdU8) x y
  let i5 ← flag b3
  let o1 ←
    Shared1A.Insts.CoreCmpPartialOrdShared0B.partial_cmp
      (Slice.Insts.CoreCmpPartialOrdSlice core.cmp.PartialOrdU8) x y
  let b4 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering o1 (some Ordering.lt)
  let i6 ← flag b4
  let o2 ←
    Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp core.cmp.PartialOrdU8 x y
  let b5 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering o2 (some Ordering.gt)
  let i7 ← flag b5
  let y1 ←
    lift (Std.Array.to_slice (Array.make 7#usize [ i1, i2, i3, i4, i5, i6, i7 ]
      : Array Std.U64 7#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [chain_model_test::c_concat]:
    Source: 'model-test/src/lib.rs' -/
def c_concat (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let i := alloc.vec.Vec.len v
  let h ← i / 2#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := h }
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := h }
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8))
      (Array.make 1#usize [ 9#u8 ]) ()
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let v1 ←
    alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec
      core.clone.CloneU8 (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8))) s3
  let s4 := alloc.vec.Vec.deref v1
  let out ← widen (alloc.vec.Vec.new Std.U64) s4
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := h }
  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
  let s6 ← lift (Array.to_slice (Array.make 2#usize [ v2, v3 ]))
  let v4 ←
    alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec
      core.clone.CloneU8 (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8
      Global)) s6
  let s7 := alloc.vec.Vec.deref v4
  let out1 ← widen out s7
  let i1 ← Slice.index_usize a 0#usize
  let i2 ← lift (UScalar.cast .U8 i1)
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (UScalar.cast .U8 i3)
  let s8 ←
    lift (Array.to_slice
      (Array.make 2#usize [
        (Array.make 2#usize [ i2, 1#u8 ] : Array Std.U8 2#usize),
        (Array.make 2#usize [ i4, 2#u8 ] : Array Std.U8 2#usize)
        ]))
  let v5 ←
    alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec
      core.clone.CloneU8 (Array.Insts.CoreBorrowBorrowSlice Std.U8 2#usize)) s8
  let s9 := alloc.vec.Vec.deref v5
  widen out1 s9

/-- [chain_model_test::c_search]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_search_loop.body
  (iter : alloc.collections.btree.set.Iter Std.U64) (v : alloc.vec.Vec Std.U64)
  :
  Result (ControlFlow ((alloc.collections.btree.set.Iter Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      iter
  match o with
  | none => ok (done v)
  | some x => let v1 ← alloc.vec.Vec.push v x
              ok (cont (iter1, v1))

/-- [chain_model_test::c_search]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_search_loop
  (iter : alloc.collections.btree.set.Iter Std.U64) (v : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => c_search_loop.body iter1 v1)
    (iter, v)

/-- [chain_model_test::c_search]:
    Source: 'model-test/src/lib.rs' -/
def c_search (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let bs ← set_of s
  let iter ←
    alloc.collections.btree.set.BTreeSet.iter core.core.clone.CloneGlobal bs
  let v ← c_search_loop iter (alloc.vec.Vec.new Std.U64)
  let s1 := alloc.vec.Vec.deref v
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 15#u64)
  let r ← core.slice.Slice.binary_search core.cmp.OrdU64 s1 i1
  match r with
  | core.result.Result.Ok i2 =>
    let i3 ← lift (UScalar.cast .U64 i2)
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 1#u64, i3 ] : Array
        Std.U64 2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | core.result.Result.Err i2 =>
    let i3 ← lift (UScalar.cast .U64 i2)
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 0#u64, i3 ] : Array
        Std.U64 2#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [chain_model_test::c_vec_more::{impl core::ops::function::FnMut<(), u64> for chain_model_test::c_vec_more::{closure#1}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_vec_more.closure_1.Insts.CoreOpsFunctionFnMutTupleU64.call_mut
  (c : c_vec_more.closure_1) (_ : Unit) :
  Result (Std.U64 × c_vec_more.closure_1)
  := do
  ok (8#u64, c)

/-- [chain_model_test::c_vec_more::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_vec_more::{closure#1}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_vec_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_vec_more.closure_1) (_ : Unit) : Result Std.U64 := do
  let (i, _) ←
    c_vec_more.closure_1.Insts.CoreOpsFunctionFnMutTupleU64.call_mut c ()
  ok i

/-- Trait implementation: [chain_model_test::c_vec_more::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_vec_more::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_vec_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_vec_more.closure_1 Unit Std.U64 := {
  call_once :=
    c_vec_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- Trait implementation: [chain_model_test::c_vec_more::{impl core::ops::function::FnMut<(), u64> for chain_model_test::c_vec_more::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_vec_more.closure_1.Insts.CoreOpsFunctionFnMutTupleU64 :
  core.ops.function.FnMut c_vec_more.closure_1 Unit Std.U64 := {
  FnOnceInst := c_vec_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64
  call_mut := c_vec_more.closure_1.Insts.CoreOpsFunctionFnMutTupleU64.call_mut
}

/-- [chain_model_test::c_vec_more::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_vec_more::{closure}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_vec_more.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_vec_more.closure) (tupled_args : Std.U64) :
  Result (Bool × c_vec_more.closure)
  := do
  let i ← lift (tupled_args &&& 3#u64)
  ok (i != c, c)

/-- [chain_model_test::c_vec_more::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_vec_more::{closure}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_vec_more.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_vec_more.closure) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_vec_more.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [chain_model_test::c_vec_more::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_vec_more::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_vec_more.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_vec_more.closure Std.U64 Bool := {
  call_once :=
    c_vec_more.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_vec_more::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_vec_more::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_vec_more.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_vec_more.closure Std.U64 Bool := {
  FnOnceInst :=
    c_vec_more.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_vec_more.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::c_vec_more]:
    Source: 'model-test/src/lib.rs' -/
def c_vec_more (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let i ← Slice.index_usize a 0#usize
  let k ← lift (i &&& 3#u64)
  let v1 ←
    alloc.vec.Vec.retain Global
      c_vec_more.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool v k
  let out ← alloc.vec.CloneVec.clone core.clone.CloneU64 v1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let (o, last_mut_back) ← core.slice.Slice.last_mut s
  let v2 ←
    match o with
    | none => let s1 := last_mut_back none
              ok (deref_mut_back s1)
    | some _ => let s1 := last_mut_back (some 5#u64)
                ok (deref_mut_back s1)
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (o1, first_mut_back) ← core.slice.Slice.first_mut s1
  let v3 ←
    match o1 with
    | none => let s2 := first_mut_back none
              ok (deref_mut_back1 s2)
    | some _ => let s2 := first_mut_back (some 6#u64)
                ok (deref_mut_back1 s2)
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← lift (i1 &&& 3#u64)
  let i3 ← lift (UScalar.cast .Usize i2)
  let (w, v4) ← alloc.vec.Vec.split_off core.core.clone.CloneGlobal v3 i3
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← lift (i4 &&& 7#u64)
  let i6 ← lift (UScalar.cast .Usize i5)
  let w1 ←
    alloc.vec.Vec.resize_with Global
      c_vec_more.closure_1.Insts.CoreOpsFunctionFnMutTupleU64 w i6 ()
  let s2 := alloc.vec.Vec.deref v4
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s2
  let out2 ← alloc.vec.Vec.push out1 NONE
  let s3 := alloc.vec.Vec.deref w1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out2 s3

/-- [chain_model_test::c_sort::{impl core::ops::function::FnMut<(&'_ (u64, u64),), u64> for chain_model_test::c_sort::{closure}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_sort.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU64U64U64.call_mut
  (c : c_sort.closure) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Std.U64 × c_sort.closure)
  := do
  let (i, _) := tupled_args
  ok (i, c)

/-- [chain_model_test::c_sort::{impl core::ops::function::FnOnce<(&'_ (u64, u64),), u64> for chain_model_test::c_sort::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_sort.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU64U64U64.call_once
  (c : c_sort.closure) (p : (Std.U64 × Std.U64)) : Result Std.U64 := do
  let (i, _) ←
    c_sort.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU64U64U64.call_mut
      c p
  ok i

/-- Trait implementation: [chain_model_test::c_sort::{impl core::ops::function::FnOnce<(&'_ (u64, u64),), u64> for chain_model_test::c_sort::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_sort.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU64U64U64 :
  core.ops.function.FnOnce c_sort.closure (Std.U64 × Std.U64) Std.U64 := {
  call_once :=
    c_sort.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU64U64U64.call_once
}

/-- Trait implementation: [chain_model_test::c_sort::{impl core::ops::function::FnMut<(&'_ (u64, u64),), u64> for chain_model_test::c_sort::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_sort.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU64U64U64 :
  core.ops.function.FnMut c_sort.closure (Std.U64 × Std.U64) Std.U64 := {
  FnOnceInst :=
    c_sort.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU64U64U64
  call_mut :=
    c_sort.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU64U64U64.call_mut
}

/-- [chain_model_test::c_sort]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_sort_loop0.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U64 × Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × Std.U64))) (alloc.vec.Vec (Std.U64 × Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (i1 &&& 7#u64)
    let i3 ← Slice.index_usize a i
    let i4 ← i3 >>> 3#i32
    let i5 ← lift (i4 &&& 7#u64)
    let v1 ← alloc.vec.Vec.push v (i2, i5)
    ok (cont (iter1, v1))

/-- [chain_model_test::c_sort]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_sort_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (v : alloc.vec.Vec (Std.U64 × Std.U64)) :
  Result (alloc.vec.Vec (Std.U64 × Std.U64))
  := do
  loop
    (fun (iter1, v1) => c_sort_loop0.body a iter1 v1)
    (iter, v)

/-- [chain_model_test::c_sort]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_sort_loop1.body
  (v : alloc.vec.Vec (Std.U64 × Std.U64))
  (w : alloc.vec.Vec (Std.U64 × Std.U64))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.U64)) v i
    let i2 ← i1 * 8#u64
    let (_, i3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.U64)) v i
    let i4 ← i2 + i3
    let out1 ← alloc.vec.Vec.push out i4
    let (i5, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.U64)) w i
    let i6 ← i5 * 8#u64
    let (_, i7) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        Std.U64)) w i
    let i8 ← i6 + i7
    let out2 ← alloc.vec.Vec.push out1 i8
    ok (cont (iter1, out2))

/-- [chain_model_test::c_sort]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_sort_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U64 × Std.U64))
  (w : alloc.vec.Vec (Std.U64 × Std.U64)) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_sort_loop1.body v w iter1 out1)
    (iter, out)

/-- [chain_model_test::c_sort]:
    Source: 'model-test/src/lib.rs' -/
def c_sort (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let v ←
    c_sort_loop0 { start := 0#usize, «end» := i } a (alloc.vec.Vec.new (Std.U64
      × Std.U64))
  let w ← alloc.vec.CloneVec.clone (BuiltinClone (Std.U64 × Std.U64)) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s1 ←
    alloc.slice.Slice.sort (Pair.Insts.CoreCmpOrd core.cmp.OrdU64
      core.cmp.OrdU64) s
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut w)
  let s3 ←
    alloc.slice.Slice.sort_by_key
      c_sort.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU64U64U64
      core.cmp.OrdU64 s2 ()
  let v1 := deref_mut_back s1
  let i1 := alloc.vec.Vec.len v1
  let w1 := deref_mut_back1 s3
  c_sort_loop1 { start := 0#usize, «end» := i1 } v1 w1 (alloc.vec.Vec.new
    Std.U64)

/-- [chain_model_test::c_tuple_order]:
    Source: 'model-test/src/lib.rs' -/
def c_tuple_order (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (i2 &&& 1#u64)
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← lift (i4 &&& 1#u64)
  let i6 ← Slice.index_usize a 0#usize
  let i7 ← i6 >>> 1#i32
  let i8 ← lift (i7 &&& 1#u64)
  let i9 ← Slice.index_usize a 1#usize
  let i10 ← i9 >>> 1#i32
  let i11 ← lift (i10 &&& 1#u64)
  let i12 ← Slice.index_usize a 3#usize
  let i13 ← lift (i12 &&& 1#u64)
  let o ←
    TupleVUT.Insts.CoreCmpOrd.cmp core.cmp.OrdU64 core.cmp.OrdU64
      core.cmp.OrdU64 (i1, i3, i5) (i8, i11, i13)
  let i14 ← order o
  let b ←
    TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.lt core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 (i1, i3, i5) (i8, i11, i13)
  let i15 ← flag b
  let b1 ←
    TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.le core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 (i1, i3, i5) (i8, i11, i13)
  let i16 ← flag b1
  let b2 ←
    TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.gt core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 (i1, i3, i5) (i8, i11, i13)
  let i17 ← flag b2
  let b3 ←
    TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.ge core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 (i1, i3, i5) (i8, i11, i13)
  let i18 ← flag b3
  let y ←
    lift (Std.Array.to_slice (Array.make 5#usize [ i14, i15, i16, i17, i18 ] :
      Array Std.U64 5#usize))
  let ret := alloc.slice.Slice.into_vec y
  let o1 ←
    TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.partial_cmp core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 (i1, i3, i5) (i8, i11, i13)
  let b4 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering o1 (some Ordering.lt)
  let i19 ← flag b4
  let ret1 ← alloc.vec.Vec.push ret i19
  let b5 ←
    Pair.Insts.CoreCmpPartialOrdPair.le core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 (i1, i3) (i8, i11)
  let i20 ← flag b5
  let ret2 ← alloc.vec.Vec.push ret1 i20
  let b6 ←
    Pair.Insts.CoreCmpPartialOrdPair.gt core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 (i1, i3) (i8, i11)
  let i21 ← flag b6
  let ret3 ← alloc.vec.Vec.push ret2 i21
  let o2 ← Bool.Insts.CoreCmpOrd.cmp (i1 = 1#u64) (i8 = 1#u64)
  let i22 ← order o2
  alloc.vec.Vec.push ret3 i22

/-- [chain_model_test::c_arc_more]:
    Source: 'model-test/src/lib.rs' -/
def c_arc_more (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
  let x ← alloc.sync.Arc.Insts.CoreConvertFrom.from v1
  let i := alloc.vec.Vec.len v
  let i1 ← i / 2#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := i1 }
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let y ← alloc.sync.Arc.new v2
  let o ←
    alloc.sync.Arc.Insts.CoreCmpOrd.cmp Global (alloc.vec.Vec.Insts.CoreCmpOrd
      Global core.cmp.OrdU8) x y
  let i2 ← order o
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.U64
      1#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let o1 ←
    alloc.sync.Arc.Insts.CoreCmpPartialOrdArc.partial_cmp Global
      (alloc.vec.Vec.Insts.CoreCmpPartialOrdVec Global Global
      core.cmp.PartialOrdU8) x y
  let out ←
    match o1 with
    | none => alloc.vec.Vec.push ret NONE
    | some o2 => do
                 let i3 ← order o2
                 alloc.vec.Vec.push ret i3
  let v3 ← alloc.sync.Arc.Insts.CoreConvertAsRef.as_ref Global x
  let s1 := alloc.vec.Vec.deref v3
  let out1 ← widen out s1
  let z ←
    core.convert.IntoFrom.into (alloc.sync.ArcSlice.Insts.CoreConvertFromVec
      Std.U8 alloc.alloc.Global.Insts.CoreAllocAllocatorClone) v
  let s2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global z
  widen out1 s2

/-- [chain_model_test::c_iter_more::{impl core::ops::function::FnMut<(u64, &'_ u64), u64> for chain_model_test::c_iter_more::{closure}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_iter_more.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
  (c : c_iter_more.closure) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Std.U64 × c_iter_more.closure)
  := do
  let (s, x) := tupled_args
  let i ← lift (s ^^^ x)
  ok (i, c)

/-- [chain_model_test::c_iter_more::{impl core::ops::function::FnOnce<(u64, &'_ u64), u64> for chain_model_test::c_iter_more::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_iter_more.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64.call_once
  (c : c_iter_more.closure) (p : (Std.U64 × Std.U64)) : Result Std.U64 := do
  let (i, _) ←
    c_iter_more.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
      c p
  ok i

/-- Trait implementation: [chain_model_test::c_iter_more::{impl core::ops::function::FnOnce<(u64, &'_ u64), u64> for chain_model_test::c_iter_more::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_iter_more.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64 :
  core.ops.function.FnOnce c_iter_more.closure (Std.U64 × Std.U64) Std.U64 := {
  call_once :=
    c_iter_more.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64.call_once
}

/-- Trait implementation: [chain_model_test::c_iter_more::{impl core::ops::function::FnMut<(u64, &'_ u64), u64> for chain_model_test::c_iter_more::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_iter_more.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64 :
  core.ops.function.FnMut c_iter_more.closure (Std.U64 × Std.U64) Std.U64 := {
  FnOnceInst :=
    c_iter_more.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64
  call_mut :=
    c_iter_more.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
}

/-- [chain_model_test::c_iter_more::{impl core::ops::function::FnMut<(&'_ &'_ u64,), bool> for chain_model_test::c_iter_more::{closure#1}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_iter_more.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
  (c : c_iter_more.closure_1) (tupled_args : Std.U64) :
  Result (Bool × c_iter_more.closure_1)
  := do
  let i ← lift (tupled_args &&& 3#u64)
  ok (decide (i = c), c)

/-- [chain_model_test::c_iter_more::{impl core::ops::function::FnOnce<(&'_ &'_ u64,), bool> for chain_model_test::c_iter_more::{closure#1}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_iter_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool.call_once
  (c : c_iter_more.closure_1) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_iter_more.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
      c i
  ok b

/-- Trait implementation: [chain_model_test::c_iter_more::{impl core::ops::function::FnOnce<(&'_ &'_ u64,), bool> for chain_model_test::c_iter_more::{closure#1}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_iter_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool :
  core.ops.function.FnOnce c_iter_more.closure_1 Std.U64 Bool := {
  call_once :=
    c_iter_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_iter_more::{impl core::ops::function::FnMut<(&'_ &'_ u64,), bool> for chain_model_test::c_iter_more::{closure#1}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_iter_more.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool :
  core.ops.function.FnMut c_iter_more.closure_1 Std.U64 Bool := {
  FnOnceInst :=
    c_iter_more.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool
  call_mut :=
    c_iter_more.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
}

/-- [chain_model_test::c_iter_more]:
    Source: 'model-test/src/lib.rs' -/
def c_iter_more (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let k ← lift (i &&& 3#u64)
  let i1 ← core.slice.Slice.iter a
  let f ←
    core.iter.traits.iterator.Iterator.filter.default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      c_iter_more.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool
      i1 k
  let i2 ←
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      c_iter_more.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool
      f
  let i3 ← lift (UScalar.cast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i4 ← core.slice.Slice.iter s
  let o ←
    core.iter.traits.iterator.Iterator.max.default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) i4
  let i5 ← «at» o
  let ret1 ← alloc.vec.Vec.push ret i5
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i6 ← core.slice.Slice.iter s1
  let o1 ←
    core.iter.traits.iterator.Iterator.min.default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) i6
  let i7 ← «at» o1
  let ret2 ← alloc.vec.Vec.push ret1 i7
  let i8 ← core.slice.Slice.iter a
  let i9 ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.count i8
  let i10 ← lift (UScalar.cast .U64 i9)
  let ret3 ← alloc.vec.Vec.push ret2 i10
  let i11 ← core.slice.Slice.iter a
  let i12 ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
      c_iter_more.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64 i11
      0#u64 ()
  alloc.vec.Vec.push ret3 i12

/-- [chain_model_test::ordered]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.ordered_loop.body
  (v : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (seen : alloc.collections.btree.set.BTreeSet Std.U64 Global)
  (distinct : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.set.BTreeSet Std.U64 Global) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done distinct)
  | some i =>
    let i1 ← Slice.index_usize v i
    let (b, seen1) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 seen i1
    if b
    then
      let i2 ← Slice.index_usize v i
      let distinct1 ← alloc.vec.Vec.push distinct i2
      ok (cont (iter1, seen1, distinct1))
    else ok (cont (iter1, seen1, distinct))

/-- [chain_model_test::ordered]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def ordered_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U64)
  (seen : alloc.collections.btree.set.BTreeSet Std.U64 Global)
  (distinct : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, seen1, distinct1) => ordered_loop.body v iter1 seen1
      distinct1)
    (iter, seen, distinct)

/-- [chain_model_test::ordered]:
    Source: 'model-test/src/lib.rs' -/
def ordered
  (v : Slice Std.U64) : Result (commonware_utils.ordered.Set Std.U64) := do
  let seen ← alloc.collections.btree.set.BTreeSetTGlobal.new Std.U64
  let i := Slice.len v
  let distinct ←
    ordered_loop { start := 0#usize, «end» := i } v seen (alloc.vec.Vec.new
      Std.U64)
  let r ←
    commonware_utils.ordered.Set.Insts.CoreConvertTryFromVecError.try_from
      core.cmp.OrdU64 distinct
  match r with
  | core.result.Result.Ok s => ok s
  | core.result.Result.Err _ => fail panic

/-- [chain_model_test::c_ordered_set]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_ordered_set_loop0.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (i1 &&& 31#u64)
    let v1 ← alloc.vec.Vec.push v i2
    ok (cont (iter1, v1))

/-- [chain_model_test::c_ordered_set]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_ordered_set_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (v : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => c_ordered_set_loop0.body a iter1 v1)
    (iter, v)

/-- [chain_model_test::c_ordered_set]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_ordered_set_loop1.body
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done out)
  | some y => let out1 ← alloc.vec.Vec.push out y
              ok (cont (iter1, out1))

/-- [chain_model_test::c_ordered_set]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_ordered_set_loop1
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_ordered_set_loop1.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_ordered_set]:
    Source: 'model-test/src/lib.rs' -/
def c_ordered_set (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let v ←
    c_ordered_set_loop0 { start := 2#usize, «end» := i } a (alloc.vec.Vec.new
      Std.U64)
  let i1 ← Slice.index_usize a 0#usize
  let x ← lift (i1 &&& 31#u64)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (i2 &&& 7#u64)
  let i4 ← lift (UScalar.cast .Usize i3)
  let s := alloc.vec.Vec.deref v
  let s1 ← ordered s
  let i5 ← commonware_utils.ordered.Set.len s1
  let i6 ← lift (UScalar.cast .U64 i5)
  let b ← commonware_utils.ordered.Set.is_empty s1
  let i7 ← flag b
  let o ← commonware_utils.ordered.Set.get s1 i4
  let i8 ← «at» o
  let o1 ← commonware_utils.ordered.Set.position core.cmp.OrdU64 s1 x
  let i9 ← place o1
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i6, i7, i8, i9 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let iter ← commonware_utils.ordered.Set.iter s1
  let out ← c_ordered_set_loop1 iter ret
  let whole ←
    commonware_utils.ordered.Set.Insts.CoreConvertAsRefSlice.as_ref s1
  let i10 := Slice.len whole
  let i11 ← lift (UScalar.cast .U64 i10)
  let out1 ← alloc.vec.Vec.push out i11
  let r ←
    commonware_utils.ordered.Set.Insts.CoreConvertTryFromVecError.try_from
      core.cmp.OrdU64 v
  let out2 ←
    match r with
    | core.result.Result.Ok t =>
      do
      let s2 ←
        commonware_utils.ordered.Set.Insts.CoreCloneClone.clone
          core.clone.CloneU64 s1
      let b1 ←
        commonware_utils.ordered.Set.Insts.CoreCmpPartialEqSet.eq
          core.cmp.PartialEqU64 t s2
      let i12 ← flag b1
      alloc.vec.Vec.push out1 i12
    | core.result.Result.Err _ => alloc.vec.Vec.push out1 NONE
  let empty ←
    commonware_utils.ordered.Set.Insts.CoreDefaultDefault.default Std.U64
  let i12 ← commonware_utils.ordered.Set.len empty
  let i13 ← lift (UScalar.cast .U64 i12)
  let out3 ← alloc.vec.Vec.push out2 i13
  let i14 ← Slice.index_usize a 0#usize
  let i15 ← lift (i14 &&& 1#u64)
  let i16 ← lift (UScalar.cast .Usize i15)
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := i16 }
  let s3 ← ordered s2
  let b1 ←
    commonware_utils.ordered.Set.Insts.CoreCmpPartialEqSet.eq
      core.cmp.PartialEqU64 s3 empty
  let i17 ← flag b1
  let out4 ← alloc.vec.Vec.push out3 i17
  let i18 ← commonware_utils.ordered.Set.len s1
  let out5 ←
    if i4 < i18
    then
      do
      let i19 ←
        commonware_utils.ordered.Set.Insts.CoreOpsIndexIndexUsizeT.index s1 i4
      alloc.vec.Vec.push out4 i19
    else
      if x = 0#u64
      then
        do
        let i19 ←
          commonware_utils.ordered.Set.Insts.CoreOpsIndexIndexUsizeT.index s1
            i4
        alloc.vec.Vec.push out4 i19
      else ok out4
  let v1 ← alloc.vec.Vec.Insts.CoreConvertFromSet.from s1
  let s4 := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out5 s4

/-- [chain_model_test::paired]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.paired_loop.body
  (v : Slice (Std.U64 × Std.U64)) (iter : core.ops.range.Range Std.Usize)
  (seen : alloc.collections.btree.set.BTreeSet Std.U64 Global)
  (distinct : alloc.vec.Vec (Std.U64 × Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.set.BTreeSet Std.U64 Global) × (alloc.vec.Vec
    (Std.U64 × Std.U64))) (alloc.vec.Vec (Std.U64 × Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done distinct)
  | some i =>
    let (i1, _) ← Slice.index_usize v i
    let (b, seen1) ←
      alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 seen i1
    if b
    then
      let p ← Slice.index_usize v i
      let distinct1 ← alloc.vec.Vec.push distinct p
      ok (cont (iter1, seen1, distinct1))
    else ok (cont (iter1, seen1, distinct))

/-- [chain_model_test::paired]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def paired_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Std.U64 × Std.U64))
  (seen : alloc.collections.btree.set.BTreeSet Std.U64 Global)
  (distinct : alloc.vec.Vec (Std.U64 × Std.U64)) :
  Result (alloc.vec.Vec (Std.U64 × Std.U64))
  := do
  loop
    (fun (iter1, seen1, distinct1) => paired_loop.body v iter1 seen1 distinct1)
    (iter, seen, distinct)

/-- [chain_model_test::paired]:
    Source: 'model-test/src/lib.rs' -/
def paired
  (v : Slice (Std.U64 × Std.U64)) :
  Result (commonware_utils.ordered.Map Std.U64 Std.U64)
  := do
  let seen ← alloc.collections.btree.set.BTreeSetTGlobal.new Std.U64
  let i := Slice.len v
  let distinct ←
    paired_loop { start := 0#usize, «end» := i } v seen (alloc.vec.Vec.new
      (Std.U64 × Std.U64))
  let r ←
    commonware_utils.ordered.Map.Insts.CoreConvertTryFromVecPairError.try_from
      core.cmp.OrdU64 distinct
  match r with
  | core.result.Result.Ok m => ok m
  | core.result.Result.Err _ => fail panic

/-- [chain_model_test::c_ordered_map::{impl core::ops::function::FnMut<(&'_ u64, &'_ u64), u64> for chain_model_test::c_ordered_map::{closure}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_ordered_map.closure.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64.call_mut
  (c : c_ordered_map.closure) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Std.U64 × c_ordered_map.closure)
  := do
  let (k, y) := tupled_args
  let i ← k + y
  ok (i, c)

/-- [chain_model_test::c_ordered_map::{impl core::ops::function::FnOnce<(&'_ u64, &'_ u64), u64> for chain_model_test::c_ordered_map::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_ordered_map.closure.Insts.CoreOpsFunctionFnOncePairSharedU64SharedU64U64.call_once
  (c : c_ordered_map.closure) (p : (Std.U64 × Std.U64)) : Result Std.U64 := do
  let (i, _) ←
    c_ordered_map.closure.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64.call_mut
      c p
  ok i

/-- Trait implementation: [chain_model_test::c_ordered_map::{impl core::ops::function::FnOnce<(&'_ u64, &'_ u64), u64> for chain_model_test::c_ordered_map::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_ordered_map.closure.Insts.CoreOpsFunctionFnOncePairSharedU64SharedU64U64
  : core.ops.function.FnOnce c_ordered_map.closure (Std.U64 × Std.U64) Std.U64
  := {
  call_once :=
    c_ordered_map.closure.Insts.CoreOpsFunctionFnOncePairSharedU64SharedU64U64.call_once
}

/-- Trait implementation: [chain_model_test::c_ordered_map::{impl core::ops::function::FnMut<(&'_ u64, &'_ u64), u64> for chain_model_test::c_ordered_map::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_ordered_map.closure.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64 :
  core.ops.function.FnMut c_ordered_map.closure (Std.U64 × Std.U64) Std.U64
  := {
  FnOnceInst :=
    c_ordered_map.closure.Insts.CoreOpsFunctionFnOncePairSharedU64SharedU64U64
  call_mut :=
    c_ordered_map.closure.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64.call_mut
}

/-- [chain_model_test::c_ordered_map]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_ordered_map_loop0.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U64 × Std.U64)) (values : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U64 × Std.U64)) × (alloc.vec.Vec Std.U64)) ((alloc.vec.Vec (Std.U64 ×
    Std.U64)) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, values))
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (i1 &&& 31#u64)
    let i3 ← Slice.index_usize a i
    let i4 ← i3 >>> 5#i32
    let i5 ← lift (i4 &&& 7#u64)
    let v1 ← alloc.vec.Vec.push v (i2, i5)
    let i6 ← Slice.index_usize a i
    let i7 ← i6 >>> 8#i32
    let i8 ← lift (i7 &&& 7#u64)
    let values1 ← alloc.vec.Vec.push values i8
    ok (cont (iter1, v1, values1))

/-- [chain_model_test::c_ordered_map]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_ordered_map_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (v : alloc.vec.Vec (Std.U64 × Std.U64)) (values : alloc.vec.Vec Std.U64) :
  Result ((alloc.vec.Vec (Std.U64 × Std.U64)) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v1, values1) => c_ordered_map_loop0.body a iter1 v1 values1)
    (iter, v, values)

/-- [chain_model_test::c_ordered_map]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_ordered_map_loop1.body
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done out)
  | some y => let out1 ← alloc.vec.Vec.push out y
              ok (cont (iter1, out1))

/-- [chain_model_test::c_ordered_map]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_ordered_map_loop1
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_ordered_map_loop1.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_ordered_map]:
    Source: 'model-test/src/lib.rs' -/
def c_ordered_map (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let (v, values) ←
    c_ordered_map_loop0 { start := 3#usize, «end» := i } a (alloc.vec.Vec.new
      (Std.U64 × Std.U64)) (alloc.vec.Vec.new Std.U64)
  let i1 ← Slice.index_usize a 0#usize
  let x ← lift (i1 &&& 31#u64)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (i2 &&& 7#u64)
  let i4 ← lift (UScalar.cast .Usize i3)
  let s := alloc.vec.Vec.deref v
  let m ← paired s
  let i5 ← commonware_utils.ordered.Map.len m
  let i6 ← lift (UScalar.cast .U64 i5)
  let b ← commonware_utils.ordered.Map.is_empty m
  let i7 ← flag b
  let o ← commonware_utils.ordered.Map.get m i4
  let i8 ← «at» o
  let o1 ← commonware_utils.ordered.Map.position core.cmp.OrdU64 m x
  let i9 ← place o1
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i6, i7, i8, i9 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let o2 ← commonware_utils.ordered.Map.value m i4
  let i10 ← «at» o2
  let ret1 ← alloc.vec.Vec.push ret i10
  let o3 ← commonware_utils.ordered.Map.get_value core.cmp.OrdU64 m x
  let i11 ← «at» o3
  let ret2 ← alloc.vec.Vec.push ret1 i11
  let iter ← commonware_utils.ordered.Map.iter m
  let out ← c_ordered_map_loop1 iter ret2
  let s1 ← commonware_utils.ordered.Map.values m
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1
  let s2 ← commonware_utils.ordered.Map.keys m
  let i12 ← commonware_utils.ordered.Set.len s2
  let i13 ← lift (UScalar.cast .U64 i12)
  let out2 ← alloc.vec.Vec.push out1 i13
  let names ← commonware_utils.ordered.Map.Insts.CoreConvertAsRefSlice.as_ref m
  let set ← commonware_utils.ordered.Map.Insts.CoreOpsDerefDerefSet.deref m
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out2 names
  let i14 ← commonware_utils.ordered.Set.len set
  let i15 ← lift (UScalar.cast .U64 i14)
  let out4 ← alloc.vec.Vec.push out3 i15
  let r ←
    commonware_utils.ordered.Map.Insts.CoreConvertTryFromVecPairError.try_from
      core.cmp.OrdU64 v
  let out5 ←
    match r with
    | core.result.Result.Ok t =>
      do
      let m1 ←
        commonware_utils.ordered.Map.Insts.CoreCloneClone.clone
          core.clone.CloneU64 core.clone.CloneU64 m
      let b1 ←
        commonware_utils.ordered.Map.Insts.CoreCmpPartialEqMap.eq
          core.cmp.PartialEqU64 core.cmp.PartialEqU64 t m1
      let i16 ← flag b1
      alloc.vec.Vec.push out4 i16
    | core.result.Result.Err _ => alloc.vec.Vec.push out4 NONE
  let sums ←
    commonware_utils.ordered.Map.map_values core.clone.CloneU64
      c_ordered_map.closure.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64
      m ()
  let s3 ← commonware_utils.ordered.Map.values sums
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out5 s3
  let (o4, get_value_mut_back) ←
    commonware_utils.ordered.Map.get_value_mut core.cmp.OrdU64 m x
  let m1 ←
    match o4 with
    | none => ok (get_value_mut_back none)
    | some y1 => do
                 let y2 ← y1 + 100#u64
                 ok (get_value_mut_back (some y2))
  let i16 ← commonware_utils.ordered.Map.len m1
  let m2 ←
    if i4 < i16
    then
      do
      let (s4, values_mut_back) ← commonware_utils.ordered.Map.values_mut m1
      let i17 ← Slice.index_usize s4 i4
      let i18 ← i17 + 200#u64
      let s5 ← Slice.update s4 i4 i18
      ok (values_mut_back s5)
    else ok m1
  let s4 ← commonware_utils.ordered.Map.values m2
  let out7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out6 s4
  let empty ←
    commonware_utils.ordered.Map.Insts.CoreDefaultDefault.default Std.U64
      Std.U64
  let i17 ← commonware_utils.ordered.Map.len empty
  let i18 ← lift (UScalar.cast .U64 i17)
  let out8 ← alloc.vec.Vec.push out7 i18
  let s5 ← commonware_utils.ordered.Map.values empty
  let i19 := Slice.len s5
  let i20 ← lift (UScalar.cast .U64 i19)
  let out9 ← alloc.vec.Vec.push out8 i20
  let i21 ← Slice.index_usize a 0#usize
  let i22 ← lift (i21 &&& 1#u64)
  let i23 ← lift (UScalar.cast .Usize i22)
  let s6 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Std.U64 × Std.U64)))
      (Array.make 1#usize [ (1#u64, 2#u64) ]) { «end» := i23 }
  let m3 ← paired s6
  let b1 ←
    commonware_utils.ordered.Map.Insts.CoreCmpPartialEqMap.eq
      core.cmp.PartialEqU64 core.cmp.PartialEqU64 m3 empty
  let i24 ← flag b1
  let out10 ← alloc.vec.Vec.push out9 i24
  let i25 := alloc.vec.Vec.len values
  let i26 ← Slice.index_usize a 2#usize
  let i27 ← lift (i26 &&& 1#u64)
  let i28 ← lift (UScalar.cast .Usize i27)
  let i29 := alloc.vec.Vec.len values
  let i30 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i29 1#usize
  let i31 ← i28 * i30
  let i32 ← i25 - i31
  let values1 ← alloc.vec.Vec.truncate Global values i32
  let s7 ← commonware_utils.ordered.Map.into_keys m2
  let o5 ← commonware_utils.ordered.Map.from_parts s7 values1
  match o5 with
  | none => alloc.vec.Vec.push out10 NONE
  | some t =>
    let s8 ← commonware_utils.ordered.Map.values t
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out10 s8

/-- [chain_model_test::arranged]:
    Source: 'model-test/src/lib.rs' -/
def arranged
  (v : Slice Std.U8) (copy : Bool) :
  Result (alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8))
  := do
  if copy
  then
    let i := Slice.len v
    let i1 ← i / 2#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) v
        { start := i1 }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (alloc.borrow.Cow.Owned v1)
  else ok (alloc.borrow.Cow.Borrowed v)

/-- [chain_model_test::c_cow]:
    Source: 'model-test/src/lib.rs' -/
def c_cow (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 4#usize
  let s := alloc.vec.Vec.deref v
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let x ← arranged s (i1 = 1#u64)
  let s1 ←
    alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref
      (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) x
  let out ← widen (alloc.vec.Vec.new Std.U64) s1
  let s2 := alloc.vec.Vec.deref v
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (i2 &&& 1#u64)
  let c ← arranged s2 (i3 = 1#u64)
  let out1 ←
    match c with
    | alloc.borrow.Cow.Borrowed b => widen out b
    | alloc.borrow.Cow.Owned b =>
      do
      let i4 := alloc.vec.Vec.len b
      let i5 ← lift (UScalar.cast .U64 i4)
      alloc.vec.Vec.push out i5
  let v1 ←
    alloc.borrow.Cow.into_owned (Slice.Insts.AllocBorrowToOwnedVec
      core.clone.CloneU8) x
  let s3 := alloc.vec.Vec.deref v1
  let out2 ← widen out1 s3
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v ()
  let v2 ← Slice.Insts.AllocBorrowToOwnedVec.to_owned core.clone.CloneU8 s4
  let s5 := alloc.vec.Vec.deref v2
  widen out2 s5

/-- [chain_model_test::{impl core::clone::Clone for chain_model_test::Holder}::clone]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.Holder.Insts.CoreCloneClone.clone (self : Holder) : Result Holder := do
  let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone self.data
  let bs ←
    alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone
      core.clone.CloneU64 core.core.clone.CloneGlobal self.set
  let vd ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone
      core.clone.CloneU64 core.core.clone.CloneGlobal self.queue
  let bm ←
    alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone
      core.clone.CloneU64 core.clone.CloneU64 core.core.clone.CloneGlobal
      self.map
  let d ← core.time.Duration.Insts.CoreCloneClone.clone self.time
  let s ←
    commonware_utils.ordered.Set.Insts.CoreCloneClone.clone core.clone.CloneU64
      self.names
  let m ←
    commonware_utils.ordered.Map.Insts.CoreCloneClone.clone core.clone.CloneU64
      core.clone.CloneU64 self.pairs
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      (core.num.nonzero.NonZero.Insts.CoreCloneClone
      U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner) self.limit
  ok
    {
      data := b,
      set := bs,
      queue := vd,
      map := bm,
      time := d,
      names := s,
      pairs := m,
      limit := o
    }

/-- [chain_model_test::{impl core::default::Default for chain_model_test::Holder}::default]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.Holder.Insts.CoreDefaultDefault.default : Result Holder := do
  let b ← bytes.bytes.Bytes.Insts.CoreDefaultDefault.default
  let bs ←
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default
      Std.U64
  let vd ←
    alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default
      Std.U64
  let bm ←
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
      Std.U64 Std.U64
  let d ← core.time.Duration.Insts.CoreDefaultDefault.default
  let s ← commonware_utils.ordered.Set.Insts.CoreDefaultDefault.default Std.U64
  let m ←
    commonware_utils.ordered.Map.Insts.CoreDefaultDefault.default Std.U64
      Std.U64
  let o ←
    core.option.Option.Insts.CoreDefaultDefault.default
      (core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner)
  ok
    {
      data := b,
      set := bs,
      queue := vd,
      map := bm,
      time := d,
      names := s,
      pairs := m,
      limit := o
    }

/-- [chain_model_test::{impl core::cmp::PartialEq<chain_model_test::Holder> for chain_model_test::Holder}::eq]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.Holder.Insts.CoreCmpPartialEqHolder.eq
  (self : Holder) (other : Holder) : Result Bool := do
  let b ← bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq self.data other.data
  if b
  then
    let b1 ←
      alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq
        core.cmp.PartialEqU64 core.core.clone.CloneGlobal self.set other.set
    if b1
    then
      let b2 ←
        alloc.collections.vec_deque.VecDeque.Insts.CoreCmpPartialEqVecDeque.eq
          core.cmp.PartialEqU64 self.queue other.queue
      if b2
      then
        let b3 ←
          alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
            core.cmp.PartialEqU64 core.cmp.PartialEqU64
            core.core.clone.CloneGlobal self.map other.map
        if b3
        then
          let b4 ←
            core.time.Duration.Insts.CoreCmpPartialEqDuration.eq self.time
              other.time
          if b4
          then
            let b5 ←
              commonware_utils.ordered.Set.Insts.CoreCmpPartialEqSet.eq
                core.cmp.PartialEqU64 self.names other.names
            if b5
            then
              let b6 ←
                commonware_utils.ordered.Map.Insts.CoreCmpPartialEqMap.eq
                  core.cmp.PartialEqU64 core.cmp.PartialEqU64 self.pairs
                  other.pairs
              if b6
              then
                core.option.Option.Insts.CoreCmpPartialEqOption.eq
                  (core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero
                  U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner
                  core.cmp.PartialEqU32) self.limit other.limit
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [chain_model_test::{impl core::cmp::PartialEq<chain_model_test::Holder> for chain_model_test::Holder}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
impl_def Holder.Insts.CoreCmpPartialEqHolder : core.cmp.PartialEq Holder Holder
  := {
  eq := Holder.Insts.CoreCmpPartialEqHolder.eq
  ne := core.cmp.PartialEq.ne.trait_default Holder.Insts.CoreCmpPartialEqHolder
}

/-- [chain_model_test::holder]:
    Source: 'model-test/src/lib.rs' -/
def holder (a : Slice Std.U64) : Result Holder := do
  let v ← narrow a 1#usize
  let b ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let bs ← set_of s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let vd ← deque_of s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let bm ← map_of s2
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let d ← core.time.Duration.from_nanos i1
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let s4 ← ordered s3
  let i2 := Slice.len a
  let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 2#usize
  let i4 ← i3 - 1#usize
  let s5 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Std.U64 × Std.U64)))
      (Array.make 1#usize [ (1#u64, 2#u64) ]) { «end» := i4 }
  let m ← paired s5
  let i5 ← Slice.index_usize a 0#usize
  let i6 ← lift (UScalar.cast .U32 i5)
  let i7 ← i6 >>> 1#i32
  let i8 ← lift (i7 &&& 1#u32)
  let o ←
    core.num.nonzero.NonZero.new
      U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner i8
  ok
    {
      data := b,
      set := bs,
      queue := vd,
      map := bm,
      time := d,
      names := s4,
      pairs := m,
      limit := o
    }

/-- [chain_model_test::c_derived]:
    Source: 'model-test/src/lib.rs' -/
def c_derived (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let i1 ← i / 2#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := i1 }
  let x ← holder s
  let i2 := Slice.len a
  let i3 ← i2 / 2#usize
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := i3 }
  let y ← holder s1
  let empty ← Holder.Insts.CoreDefaultDefault.default
  let b ← Holder.Insts.CoreCmpPartialEqHolder.eq x y
  let i4 ← flag b
  let h ← Holder.Insts.CoreCloneClone.clone x
  let b1 ← Holder.Insts.CoreCmpPartialEqHolder.eq x h
  let i5 ← flag b1
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 1#usize }
  let h1 ← holder s2
  let b2 ←
    core.cmp.PartialEq.ne.trait_default Holder.Insts.CoreCmpPartialEqHolder h1
      empty
  let i6 ← flag b2
  let i7 ← alloc.collections.vec_deque.VecDeque.len y.queue
  let i8 ← lift (UScalar.cast .U64 i7)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i4, i5, i6, i8 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ &'_ u64,), bool> for chain_model_test::c_chains::{closure#7}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_7.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
  (c : c_chains.closure_7) (tupled_args : Std.U64) :
  Result (Bool × c_chains.closure_7)
  := do
  ok (decide (tupled_args < c), c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ &'_ u64,), bool> for chain_model_test::c_chains::{closure#7}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_7.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool.call_once
  (c : c_chains.closure_7) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_chains.closure_7.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
      c i
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ &'_ u64,), bool> for chain_model_test::c_chains::{closure#7}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_7.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool :
  core.ops.function.FnOnce c_chains.closure_7 Std.U64 Bool := {
  call_once :=
    c_chains.closure_7.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ &'_ u64,), bool> for chain_model_test::c_chains::{closure#7}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_7.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool :
  core.ops.function.FnMut c_chains.closure_7 Std.U64 Bool := {
  FnOnceInst :=
    c_chains.closure_7.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool
  call_mut :=
    c_chains.closure_7.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ &'_ u64,), bool> for chain_model_test::c_chains::{closure#6}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_6.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
  (c : c_chains.closure_6) (tupled_args : Std.U64) :
  Result (Bool × c_chains.closure_6)
  := do
  ok (decide (tupled_args < c), c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ &'_ u64,), bool> for chain_model_test::c_chains::{closure#6}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_6.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool.call_once
  (c : c_chains.closure_6) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_chains.closure_6.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
      c i
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ &'_ u64,), bool> for chain_model_test::c_chains::{closure#6}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_6.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool :
  core.ops.function.FnOnce c_chains.closure_6 Std.U64 Bool := {
  call_once :=
    c_chains.closure_6.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ &'_ u64,), bool> for chain_model_test::c_chains::{closure#6}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_6.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool :
  core.ops.function.FnMut c_chains.closure_6 Std.U64 Bool := {
  FnOnceInst :=
    c_chains.closure_6.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool
  call_mut :=
    c_chains.closure_6.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#5}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_5.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_chains.closure_5) (tupled_args : Std.U64) :
  Result (Bool × c_chains.closure_5)
  := do
  ok (decide (tupled_args = c), c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#5}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_5.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_chains.closure_5) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_chains.closure_5.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#5}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_5.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_chains.closure_5 Std.U64 Bool := {
  call_once :=
    c_chains.closure_5.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#5}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_5.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_chains.closure_5 Std.U64 Bool := {
  FnOnceInst :=
    c_chains.closure_5.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_chains.closure_5.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#4}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_4.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_chains.closure_4) (tupled_args : Std.U64) :
  Result (Bool × c_chains.closure_4)
  := do
  ok (tupled_args != c, c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#4}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_4.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_chains.closure_4) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_chains.closure_4.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#4}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_4.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_chains.closure_4 Std.U64 Bool := {
  call_once :=
    c_chains.closure_4.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#4}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_4.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_chains.closure_4 Std.U64 Bool := {
  FnOnceInst :=
    c_chains.closure_4.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_chains.closure_4.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#3}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_3.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_chains.closure_3) (tupled_args : Std.U64) :
  Result (Bool × c_chains.closure_3)
  := do
  ok (decide (tupled_args = c), c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#3}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_3.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_chains.closure_3) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_chains.closure_3.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#3}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_3.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_chains.closure_3 Std.U64 Bool := {
  call_once :=
    c_chains.closure_3.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#3}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_3.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_chains.closure_3 Std.U64 Bool := {
  FnOnceInst :=
    c_chains.closure_3.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_chains.closure_3.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#2}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_chains.closure_2) (tupled_args : Std.U64) :
  Result (Bool × c_chains.closure_2)
  := do
  ok (decide (tupled_args <= c), c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#2}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_chains.closure_2) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_chains.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#2}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_chains.closure_2 Std.U64 Bool := {
  call_once :=
    c_chains.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#2}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_chains.closure_2 Std.U64 Bool := {
  FnOnceInst :=
    c_chains.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_chains.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#1}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_chains.closure_1) (tupled_args : Std.U64) :
  Result (Bool × c_chains.closure_1)
  := do
  ok (decide (tupled_args = c), c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#1}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_chains.closure_1) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_chains.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#1}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_chains.closure_1 Std.U64 Bool := {
  call_once :=
    c_chains.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#1}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_chains.closure_1 Std.U64 Bool := {
  FnOnceInst :=
    c_chains.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_chains.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<((&'_ u64, &'_ u64),), bool> for chain_model_test::c_chains::{closure}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure.Insts.CoreOpsFunctionFnMutTuplePairSharedU64SharedU64Bool.call_mut
  (c : c_chains.closure) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Bool × c_chains.closure)
  := do
  let (x, v) := tupled_args
  let i ← x + v
  ok (decide (i = c), c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<((&'_ u64, &'_ u64),), bool> for chain_model_test::c_chains::{closure}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure.Insts.CoreOpsFunctionFnOnceTuplePairSharedU64SharedU64Bool.call_once
  (c : c_chains.closure) (p : (Std.U64 × Std.U64)) : Result Bool := do
  let (b, _) ←
    c_chains.closure.Insts.CoreOpsFunctionFnMutTuplePairSharedU64SharedU64Bool.call_mut
      c p
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<((&'_ u64, &'_ u64),), bool> for chain_model_test::c_chains::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure.Insts.CoreOpsFunctionFnOnceTuplePairSharedU64SharedU64Bool
  : core.ops.function.FnOnce c_chains.closure (Std.U64 × Std.U64) Bool := {
  call_once :=
    c_chains.closure.Insts.CoreOpsFunctionFnOnceTuplePairSharedU64SharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<((&'_ u64, &'_ u64),), bool> for chain_model_test::c_chains::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure.Insts.CoreOpsFunctionFnMutTuplePairSharedU64SharedU64Bool
  : core.ops.function.FnMut c_chains.closure (Std.U64 × Std.U64) Bool := {
  FnOnceInst :=
    c_chains.closure.Insts.CoreOpsFunctionFnOnceTuplePairSharedU64SharedU64Bool
  call_mut :=
    c_chains.closure.Insts.CoreOpsFunctionFnMutTuplePairSharedU64SharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#9}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_9.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_chains.closure_9) (tupled_args : Std.U64) :
  Result (Bool × c_chains.closure_9)
  := do
  ok (tupled_args != c, c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#9}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_9.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_chains.closure_9) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_chains.closure_9.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#9}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_9.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_chains.closure_9 Std.U64 Bool := {
  call_once :=
    c_chains.closure_9.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#9}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_9.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_chains.closure_9 Std.U64 Bool := {
  FnOnceInst :=
    c_chains.closure_9.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_chains.closure_9.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#8}<'_0>}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_8.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_chains.closure_8) (tupled_args : Std.U64) :
  Result (Bool × c_chains.closure_8)
  := do
  ok (decide (tupled_args = c), c)

/-- [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#8}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_chains.closure_8.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_chains.closure_8) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_chains.closure_8.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#8}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_8.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_chains.closure_8 Std.U64 Bool := {
  call_once :=
    c_chains.closure_8.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_chains::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_chains::{closure#8}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_chains.closure_8.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_chains.closure_8 Std.U64 Bool := {
  FnOnceInst :=
    c_chains.closure_8.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_chains.closure_8.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::c_chains]:
    Source: 'model-test/src/lib.rs' -/
def c_chains (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let m ← map_of s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let s2 ← set_of s1
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let d ← deque_of s3
  let i ← Slice.index_usize a 0#usize
  let k ← lift (i &&& 15#u64)
  let v ←
    alloc.collections.btree.map.BTreeMap.values core.core.clone.CloneGlobal m
  let (b, _) ←
    core.iter.traits.iterator.Iterator.any.default
      (alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV
      Std.U64 Std.U64)
      c_chains.closure_8.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool v k
  let i1 ← flag b
  let k1 ←
    alloc.collections.btree.map.BTreeMap.keys core.core.clone.CloneGlobal m
  let (b1, _) ←
    core.iter.traits.iterator.Iterator.all.default
      (alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK
      Std.U64 Std.U64)
      c_chains.closure_9.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool k1 k
  let i2 ← flag b1
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i1, i2 ] : Array Std.U64
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i3 ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m
  let (b2, _) ←
    core.iter.traits.iterator.Iterator.any.default
      (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
      Std.U64 Std.U64)
      c_chains.closure.Insts.CoreOpsFunctionFnMutTuplePairSharedU64SharedU64Bool
      i3 k
  let i4 ← flag b2
  let ret1 ← alloc.vec.Vec.push ret i4
  let i5 ←
    alloc.collections.btree.set.BTreeSet.iter core.core.clone.CloneGlobal s2
  let (b3, _) ←
    core.iter.traits.iterator.Iterator.any.default
      (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U64) c_chains.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool
      i5 k
  let i6 ← flag b3
  let ret2 ← alloc.vec.Vec.push ret1 i6
  let i7 ←
    alloc.collections.btree.set.BTreeSet.iter core.core.clone.CloneGlobal s2
  let (b4, _) ←
    core.iter.traits.iterator.Iterator.all.default
      (alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U64) c_chains.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool
      i7 k
  let i8 ← flag b4
  let ret3 ← alloc.vec.Vec.push ret2 i8
  let i9 ← alloc.collections.vec_deque.VecDeque.iter d
  let (b5, _) ←
    core.iter.traits.iterator.Iterator.any.default
      (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U64) c_chains.closure_3.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool
      i9 k
  let i10 ← flag b5
  let ret4 ← alloc.vec.Vec.push ret3 i10
  let i11 ← alloc.collections.vec_deque.VecDeque.iter d
  let (b6, _) ←
    core.iter.traits.iterator.Iterator.all.default
      (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U64) c_chains.closure_4.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool
      i11 k
  let i12 ← flag b6
  let ret5 ← alloc.vec.Vec.push ret4 i12
  let i13 ← alloc.collections.vec_deque.VecDeque.iter d
  let (o, _) ←
    core.iter.traits.iterator.Iterator.position.default
      (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U64) c_chains.closure_5.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool
      i13 k
  let i14 ← place o
  let ret6 ← alloc.vec.Vec.push ret5 i14
  let v1 ←
    alloc.collections.btree.map.BTreeMap.values core.core.clone.CloneGlobal m
  let f ←
    core.iter.traits.iterator.Iterator.filter.default
      (alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV
      Std.U64 Std.U64)
      c_chains.closure_6.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool v1
      k
  let i15 ←
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
      (alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV
      Std.U64 Std.U64)
      c_chains.closure_6.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool f
  let i16 ← lift (UScalar.cast .U64 i15)
  let ret7 ← alloc.vec.Vec.push ret6 i16
  let i17 ← alloc.collections.vec_deque.VecDeque.iter d
  let f1 ←
    core.iter.traits.iterator.Iterator.filter.default
      (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U64)
      c_chains.closure_7.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool i17
      k
  let i18 ←
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
      (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U64)
      c_chains.closure_7.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool f1
  let i19 ← lift (UScalar.cast .U64 i18)
  let ret8 ← alloc.vec.Vec.push ret7 i19
  let v2 ←
    alloc.collections.btree.map.BTreeMap.values core.core.clone.CloneGlobal m
  let i20 ←
    core.iter.traits.iterator.Iterator.sum.default
      (alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV
      Std.U64 Std.U64) U64.Insts.CoreIterTraitsAccumSumSharedAU64 v2
  let ret9 ← alloc.vec.Vec.push ret8 i20
  let v3 ←
    alloc.collections.btree.map.BTreeMap.values core.core.clone.CloneGlobal m
  let o1 ←
    core.iter.traits.iterator.Iterator.max.default
      (alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV
      Std.U64 Std.U64) (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) v3
  let i21 ← «at» o1
  let ret10 ← alloc.vec.Vec.push ret9 i21
  let i22 ← alloc.collections.vec_deque.VecDeque.iter d
  let o2 ←
    core.iter.traits.iterator.Iterator.min.default
      (alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT
      Std.U64) (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) i22
  let i23 ← «at» o2
  alloc.vec.Vec.push ret10 i23

/-- [chain_model_test::c_extend]:
    Source: 'model-test/src/lib.rs' -/
def c_extend (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 2#usize }
  let s1 ← set_of s
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 2#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s2
  let s3 ←
    alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectExtend.extend
      core.cmp.OrdU64 core.core.clone.CloneGlobal
      (core.iter.traits.collect.IntoIteratorVec Std.U64) s1 v
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 2#usize }
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s4
  let s5 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 2#usize }
  let bs ← set_of s5
  let v2 ←
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend Global
      (alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter
      Std.U64 core.core.clone.CloneGlobal) v1 bs
  let s6 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 2#usize }
  let d ← deque_of s6
  let s7 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 2#usize }
  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s7
  let d1 ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreIterTraitsCollectExtend.extend
      (core.iter.traits.collect.IntoIteratorVec Std.U64) d v3
  let vd ← deque_of a
  let ii ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      vd
  let w ←
    core.iter.traits.iterator.Iterator.collect.default
      (alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator
      Std.U64 Global) (core.iter.traits.collect.FromIteratorVec Std.U64) ii
  let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let ii1 ← alloc.vec.IntoIteratorVec.into_iter v4
  let t ←
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.traits.iterator.IteratorVecIntoIter Std.U64)
      (alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
      core.cmp.OrdU64) ii1
  let v5 ← members v2 s3
  let v6 ← items v5 d1
  let s8 := alloc.vec.Vec.deref w
  let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v6 s8
  members v7 t

/-- [chain_model_test::c_drain]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_drain_loop0.body
  (iter : alloc.vec.drain.Drain Std.U64 Global) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.vec.drain.Drain Std.U64 Global) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [chain_model_test::c_drain]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_drain_loop0
  (iter : alloc.vec.drain.Drain Std.U64 Global) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_drain_loop0.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_drain]: loop body 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_drain_loop1.body
  (iter : alloc.collections.vec_deque.drain.Drain Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.vec_deque.drain.Drain Std.U64 Global)
    × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.vec_deque.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next
      iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [chain_model_test::c_drain]: loop 1:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_drain_loop1
  (iter : alloc.collections.vec_deque.drain.Drain Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_drain_loop1.body iter1 out1)
    (iter, out)

/-- [chain_model_test::c_drain]:
    Source: 'model-test/src/lib.rs' -/
def c_drain (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 7#u64)
  let i2 ← lift (UScalar.cast .Usize i1)
  let (iter, v1) ←
    alloc.vec.Vec.drain Global
      (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.Usize) v
      { «end» := i2 }
  let out ← c_drain_loop0 iter (alloc.vec.Vec.new Std.U64)
  let out1 ← alloc.vec.Vec.push out NONE
  let s := alloc.vec.Vec.deref v1
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out1 s
  let d ← deque_of a
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (i3 &&& 3#u64)
  let i5 ← lift (UScalar.cast .Usize i4)
  let (iter1, d1) ←
    alloc.collections.vec_deque.VecDeque.drain
      (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.Usize) d
      { start := i5 }
  let out3 ← c_drain_loop1 iter1 out2
  items out3 d1

/-- [chain_model_test::c_overrides::{impl core::ops::function::FnMut<(u64, u64), u64> for chain_model_test::c_overrides::{closure#1}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_overrides.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64.call_mut
  (c : c_overrides.closure_1) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Std.U64 × c_overrides.closure_1)
  := do
  let (t, x) := tupled_args
  let i ← t * 5#u64
  let i1 ← i + x
  let i2 ← lift (i1 &&& 1023#u64)
  ok (i2, c)

/-- [chain_model_test::c_overrides::{impl core::ops::function::FnOnce<(u64, u64), u64> for chain_model_test::c_overrides::{closure#1}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_overrides.closure_1.Insts.CoreOpsFunctionFnOncePairU64U64U64.call_once
  (c : c_overrides.closure_1) (p : (Std.U64 × Std.U64)) : Result Std.U64 := do
  let (i, _) ←
    c_overrides.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64.call_mut c p
  ok i

/-- Trait implementation: [chain_model_test::c_overrides::{impl core::ops::function::FnOnce<(u64, u64), u64> for chain_model_test::c_overrides::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_overrides.closure_1.Insts.CoreOpsFunctionFnOncePairU64U64U64 :
  core.ops.function.FnOnce c_overrides.closure_1 (Std.U64 × Std.U64) Std.U64
  := {
  call_once :=
    c_overrides.closure_1.Insts.CoreOpsFunctionFnOncePairU64U64U64.call_once
}

/-- Trait implementation: [chain_model_test::c_overrides::{impl core::ops::function::FnMut<(u64, u64), u64> for chain_model_test::c_overrides::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_overrides.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64 :
  core.ops.function.FnMut c_overrides.closure_1 (Std.U64 × Std.U64) Std.U64
  := {
  FnOnceInst := c_overrides.closure_1.Insts.CoreOpsFunctionFnOncePairU64U64U64
  call_mut :=
    c_overrides.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64.call_mut
}

/-- [chain_model_test::c_overrides::{impl core::ops::function::FnMut<(u64, &'_ u64), u64> for chain_model_test::c_overrides::{closure}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_overrides.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
  (c : c_overrides.closure) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Std.U64 × c_overrides.closure)
  := do
  let (t, x) := tupled_args
  let i ← t * 3#u64
  let i1 ← i + x
  let i2 ← lift (i1 &&& 1023#u64)
  ok (i2, c)

/-- [chain_model_test::c_overrides::{impl core::ops::function::FnOnce<(u64, &'_ u64), u64> for chain_model_test::c_overrides::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_overrides.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64.call_once
  (c : c_overrides.closure) (p : (Std.U64 × Std.U64)) : Result Std.U64 := do
  let (i, _) ←
    c_overrides.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
      c p
  ok i

/-- Trait implementation: [chain_model_test::c_overrides::{impl core::ops::function::FnOnce<(u64, &'_ u64), u64> for chain_model_test::c_overrides::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_overrides.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64 :
  core.ops.function.FnOnce c_overrides.closure (Std.U64 × Std.U64) Std.U64 := {
  call_once :=
    c_overrides.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64.call_once
}

/-- Trait implementation: [chain_model_test::c_overrides::{impl core::ops::function::FnMut<(u64, &'_ u64), u64> for chain_model_test::c_overrides::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_overrides.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64 :
  core.ops.function.FnMut c_overrides.closure (Std.U64 × Std.U64) Std.U64 := {
  FnOnceInst :=
    c_overrides.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64
  call_mut :=
    c_overrides.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
}

/-- [chain_model_test::c_overrides]:
    Source: 'model-test/src/lib.rs' -/
def c_overrides (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let m ← map_of s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let s2 ← set_of s1
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let d ← deque_of s3
  let k ←
    alloc.collections.btree.map.BTreeMap.keys core.core.clone.CloneGlobal m
  let o ←
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.max
      (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) k
  let i ← «at» o
  let k1 ←
    alloc.collections.btree.map.BTreeMap.keys core.core.clone.CloneGlobal m
  let o1 ←
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.min
      (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) k1
  let i1 ← «at» o1
  let i2 ←
    alloc.collections.btree.set.BTreeSet.iter core.core.clone.CloneGlobal s2
  let o2 ←
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.max
      (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) i2
  let i3 ← «at» o2
  let i4 ←
    alloc.collections.btree.set.BTreeSet.iter core.core.clone.CloneGlobal s2
  let o3 ←
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.min
      (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) i4
  let i5 ← «at» o3
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i, i1, i3, i5 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i6 ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m
  let o4 ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.max
      (Pair.Insts.CoreCmpOrd (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)
      (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)) i6
  let ret1 ← pair_at ret o4
  let i7 ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m
  let o5 ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.min
      (Pair.Insts.CoreCmpOrd (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)
      (Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)) i7
  let ret2 ← pair_at ret1 o5
  let i8 ← alloc.collections.vec_deque.VecDeque.iter d
  let i9 ←
    alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
      c_overrides.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64 i8
      1#u64 ()
  let ret3 ← alloc.vec.Vec.push ret2 i9
  let vd ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone
      core.clone.CloneU64 core.core.clone.CloneGlobal d
  let ii ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      vd
  let i10 ←
    alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold
      c_overrides.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64 ii 1#u64 ()
  let ret4 ← alloc.vec.Vec.push ret3 i10
  let ii1 ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      d
  let i11 ←
    alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count
      ii1
  let i12 ← lift (UScalar.cast .U64 i11)
  alloc.vec.Vec.push ret4 i12

/-- [chain_model_test::{impl core::clone::Clone for chain_model_test::Tag}::clone]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.Tag.Insts.CoreCloneClone.clone (self : Tag) : Result Tag := do
  ok self

/-- Trait implementation: [chain_model_test::{impl core::clone::Clone for chain_model_test::Tag}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.Tag.Insts.CoreCloneClone : core.clone.Clone Tag := {
  clone := Tag.Insts.CoreCloneClone.clone
}

/-- [chain_model_test::{impl core::cmp::PartialEq<chain_model_test::Tag> for chain_model_test::Tag}::eq]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.Tag.Insts.CoreCmpPartialEqTag.eq
  (self : Tag) (other : Tag) : Result Bool := do
  let (i, _) := self
  let (i1, _) := other
  ok (i = i1)

/-- Trait implementation: [chain_model_test::{impl core::cmp::PartialEq<chain_model_test::Tag> for chain_model_test::Tag}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
impl_def Tag.Insts.CoreCmpPartialEqTag : core.cmp.PartialEq Tag Tag := {
  eq := Tag.Insts.CoreCmpPartialEqTag.eq
  ne := core.cmp.PartialEq.ne.trait_default Tag.Insts.CoreCmpPartialEqTag
}

/-- Trait implementation: [chain_model_test::{impl core::cmp::Eq for chain_model_test::Tag}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.Tag.Insts.CoreCmpEq : core.cmp.Eq Tag := {
  partialEqInst := Tag.Insts.CoreCmpPartialEqTag
}

/-- [chain_model_test::{impl core::cmp::PartialOrd<chain_model_test::Tag> for chain_model_test::Tag}::partial_cmp]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.Tag.Insts.CoreCmpPartialOrdTag.partial_cmp
  (self : Tag) (other : Tag) : Result (Option Ordering) := do
  let (i, _) := self
  let (i1, _) := other
  let o ← lift (core.cmp.impls.OrdU64.cmp i i1)
  ok (some o)

/-- Trait implementation: [chain_model_test::{impl core::cmp::PartialOrd<chain_model_test::Tag> for chain_model_test::Tag}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
impl_def Tag.Insts.CoreCmpPartialOrdTag : core.cmp.PartialOrd Tag Tag := {
  partialEqInst := Tag.Insts.CoreCmpPartialEqTag
  partial_cmp := Tag.Insts.CoreCmpPartialOrdTag.partial_cmp
  lt := core.cmp.PartialOrd.lt.trait_default Tag.Insts.CoreCmpPartialOrdTag
  le := core.cmp.PartialOrd.le.trait_default Tag.Insts.CoreCmpPartialOrdTag
  gt := core.cmp.PartialOrd.gt.trait_default Tag.Insts.CoreCmpPartialOrdTag
  ge := core.cmp.PartialOrd.ge.trait_default Tag.Insts.CoreCmpPartialOrdTag
}

/-- [chain_model_test::{impl core::cmp::Ord for chain_model_test::Tag}::cmp]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.Tag.Insts.CoreCmpOrd.cmp (self : Tag) (other : Tag) : Result Ordering := do
  let (i, _) := self
  let (i1, _) := other
  ok (core.cmp.impls.OrdU64.cmp i i1)

/-- Trait implementation: [chain_model_test::{impl core::cmp::Ord for chain_model_test::Tag}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
impl_def Tag.Insts.CoreCmpOrd : core.cmp.Ord Tag := {
  eqInst := Tag.Insts.CoreCmpEq
  partialOrdInst := Tag.Insts.CoreCmpPartialOrdTag
  cmp := Tag.Insts.CoreCmpOrd.cmp
  max := core.cmp.Ord.max.trait_default Tag.Insts.CoreCmpOrd
  min := core.cmp.Ord.min.trait_default Tag.Insts.CoreCmpOrd
}

/-- [chain_model_test::tags]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.tags_loop.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Tag) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Tag))
    (alloc.vec.Vec Tag))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← lift (i1 &&& 7#u64)
    let i3 ← lift (UScalar.cast .U64 i)
    let out1 ← alloc.vec.Vec.push out (i2, i3)
    ok (cont (iter1, out1))

/-- [chain_model_test::tags]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def tags_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (out : alloc.vec.Vec Tag) :
  Result (alloc.vec.Vec Tag)
  := do
  loop
    (fun (iter1, out1) => tags_loop.body a iter1 out1)
    (iter, out)

/-- [chain_model_test::tags]:
    Source: 'model-test/src/lib.rs' -/
def tags (a : Slice Std.U64) : Result (alloc.vec.Vec Tag) := do
  let i := Slice.len a
  tags_loop { start := 0#usize, «end» := i } a (alloc.vec.Vec.new Tag)

/-- [chain_model_test::tag_at]:
    Source: 'model-test/src/lib.rs' -/
def tag_at (o : Option Tag) : Result Std.U64 := do
  match o with
  | none => ok NONE
  | some x => let (_, i) := x
              ok i

/-- [chain_model_test::tagged_entries]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.tagged_entries_loop.body
  (iter : alloc.collections.btree.map.Iter Tag Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Tag Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let (_, i) := k
    let out1 ← alloc.vec.Vec.push out i
    let out2 ← alloc.vec.Vec.push out1 v
    ok (cont (iter1, out2))

/-- [chain_model_test::tagged_entries]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def tagged_entries_loop
  (iter : alloc.collections.btree.map.Iter Tag Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => tagged_entries_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::tagged_entries]:
    Source: 'model-test/src/lib.rs' -/
def tagged_entries
  (out : alloc.vec.Vec Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Tag Std.U64 Global) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m
  tagged_entries_loop iter out

/-- [chain_model_test::tagged_members]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.tagged_members_loop.body
  (iter : alloc.collections.btree.set.Iter Tag) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.set.Iter Tag) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
      iter
  match o with
  | none => ok (done out)
  | some x =>
    let (_, i) := x
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [chain_model_test::tagged_members]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def tagged_members_loop
  (iter : alloc.collections.btree.set.Iter Tag) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => tagged_members_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::tagged_members]:
    Source: 'model-test/src/lib.rs' -/
def tagged_members
  (out : alloc.vec.Vec Std.U64)
  (s : alloc.collections.btree.set.BTreeSet Tag Global) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.set.BTreeSet.iter core.core.clone.CloneGlobal s
  let out1 ← tagged_members_loop iter out
  alloc.vec.Vec.push out1 NONE

/-- [chain_model_test::c_tagged]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_tagged_loop.body
  (v : alloc.vec.Vec Tag) (iter : core.ops.range.Range Std.Usize)
  (m : alloc.collections.btree.map.BTreeMap Tag Std.U64 Global)
  (n : alloc.collections.btree.map.BTreeMap Tag Std.U64 Global)
  (s : alloc.collections.btree.set.BTreeSet Tag Global)
  (t : alloc.collections.btree.set.BTreeSet Tag Global) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (alloc.collections.btree.map.BTreeMap Tag Std.U64 Global) ×
    (alloc.collections.btree.map.BTreeMap Tag Std.U64 Global) ×
    (alloc.collections.btree.set.BTreeSet Tag Global) ×
    (alloc.collections.btree.set.BTreeSet Tag Global))
    ((alloc.collections.btree.map.BTreeMap Tag Std.U64 Global) ×
    (alloc.collections.btree.map.BTreeMap Tag Std.U64 Global) ×
    (alloc.collections.btree.set.BTreeSet Tag Global) ×
    (alloc.collections.btree.set.BTreeSet Tag Global)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, n, s, t))
  | some i =>
    let i1 ← lift (i &&& 1#usize)
    if i1 = 0#usize
    then
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Tag) v i
      let i2 ← lift (UScalar.cast .U64 i)
      let (_, m1) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          Tag.Insts.CoreCmpOrd m t1 i2
      let t2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Tag) v i
      let (_, s1) ←
        alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
          Tag.Insts.CoreCmpOrd s t2
      ok (cont (iter1, m1, n, s1, t))
    else
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Tag) v i
      let i2 ← lift (UScalar.cast .U64 i)
      let (_, n1) ←
        alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
          Tag.Insts.CoreCmpOrd n t1 i2
      let t2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Tag) v i
      let (_, t3) ←
        alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
          Tag.Insts.CoreCmpOrd t t2
      ok (cont (iter1, m, n1, s, t3))

/-- [chain_model_test::c_tagged]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_tagged_loop
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.collections.btree.map.BTreeMap Tag Std.U64 Global)
  (n : alloc.collections.btree.map.BTreeMap Tag Std.U64 Global)
  (s : alloc.collections.btree.set.BTreeSet Tag Global)
  (t : alloc.collections.btree.set.BTreeSet Tag Global) (v : alloc.vec.Vec Tag)
  :
  Result ((alloc.collections.btree.map.BTreeMap Tag Std.U64 Global) ×
    (alloc.collections.btree.map.BTreeMap Tag Std.U64 Global) ×
    (alloc.collections.btree.set.BTreeSet Tag Global) ×
    (alloc.collections.btree.set.BTreeSet Tag Global))
  := do
  loop
    (fun (iter1, m1, n1, s1, t1) => c_tagged_loop.body v iter1 m1 n1 s1 t1)
    (iter, m, n, s, t)

/-- [chain_model_test::c_tagged]:
    Source: 'model-test/src/lib.rs' -/
def c_tagged (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ← alloc.collections.btree.map.BTreeMapKVGlobal.new Tag Std.U64
  let n ← alloc.collections.btree.map.BTreeMapKVGlobal.new Tag Std.U64
  let s ← alloc.collections.btree.set.BTreeSetTGlobal.new Tag
  let t ← alloc.collections.btree.set.BTreeSetTGlobal.new Tag
  let v ← tags a
  let i := alloc.vec.Vec.len v
  let (m1, n1, s1, t1) ←
    c_tagged_loop { start := 0#usize, «end» := i } m n s t v
  let (m2, _) ←
    alloc.collections.btree.map.BTreeMap.append core.core.clone.CloneGlobal
      Tag.Insts.CoreCmpOrd core.core.clone.CloneGlobal m1 n1
  let (s2, _) ←
    alloc.collections.btree.set.BTreeSet.append core.core.clone.CloneGlobal
      Tag.Insts.CoreCmpOrd core.core.clone.CloneGlobal s1 t1
  let out ← tagged_entries (alloc.vec.Vec.new Std.U64) m2
  let out1 ← tagged_members out s2
  let i1 ← Slice.index_usize a 0#usize
  let i2 ← i1 >>> 3#i32
  let i3 ← lift (i2 &&& 7#u64)
  let o ←
    alloc.collections.btree.set.BTreeSet.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Tag) Tag.Insts.CoreCmpOrd
      Tag.Insts.CoreCmpOrd s2 (i3, NONE)
  let i4 ← tag_at o
  let out2 ← alloc.vec.Vec.push out1 i4
  let o1 ←
    alloc.collections.btree.map.BTreeMap.get_key_value
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Tag)
      Tag.Insts.CoreCmpOrd Tag.Insts.CoreCmpOrd m2 (i3, NONE)
  let out3 ←
    match o1 with
    | none => ok out2
    | some p => let (k, _) := p
                let (_, i5) := k
                alloc.vec.Vec.push out2 i5
  let (o2, _) ←
    alloc.collections.btree.map.BTreeMap.remove_entry
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Tag)
      Tag.Insts.CoreCmpOrd Tag.Insts.CoreCmpOrd m2 (i3, NONE)
  let out4 ←
    match o2 with
    | none => ok out3
    | some p => let (k, _) := p
                let (_, i5) := k
                alloc.vec.Vec.push out3 i5
  let v1 ← alloc.vec.CloneVec.clone Tag.Insts.CoreCloneClone v
  let ii ← alloc.vec.IntoIteratorVec.into_iter v1
  let all ←
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.traits.iterator.IteratorVecIntoIter Tag)
      (alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator
      Tag.Insts.CoreCmpOrd) ii
  let out5 ← tagged_members out4 all
  let more ← alloc.collections.btree.set.BTreeSetTGlobal.new Tag
  let more1 ←
    alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectExtend.extend
      Tag.Insts.CoreCmpOrd core.core.clone.CloneGlobal
      (core.iter.traits.collect.IntoIteratorVec Tag) more v
  tagged_members out5 more1

/-- [chain_model_test::c_ties::{impl core::ops::function::FnMut<(u64, u64), u64> for chain_model_test::c_ties::{closure#1}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_ties.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64.call_mut
  (c : c_ties.closure_1) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Std.U64 × c_ties.closure_1)
  := do
  let (t, x) := tupled_args
  let i ← t * 5#u64
  let i1 ← lift (x &&& 7#u64)
  let i2 ← i + i1
  let i3 ← lift (i2 &&& 1023#u64)
  ok (i3, c)

/-- [chain_model_test::c_ties::{impl core::ops::function::FnOnce<(u64, u64), u64> for chain_model_test::c_ties::{closure#1}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_ties.closure_1.Insts.CoreOpsFunctionFnOncePairU64U64U64.call_once
  (c : c_ties.closure_1) (p : (Std.U64 × Std.U64)) : Result Std.U64 := do
  let (i, _) ←
    c_ties.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64.call_mut c p
  ok i

/-- Trait implementation: [chain_model_test::c_ties::{impl core::ops::function::FnOnce<(u64, u64), u64> for chain_model_test::c_ties::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_ties.closure_1.Insts.CoreOpsFunctionFnOncePairU64U64U64 :
  core.ops.function.FnOnce c_ties.closure_1 (Std.U64 × Std.U64) Std.U64 := {
  call_once :=
    c_ties.closure_1.Insts.CoreOpsFunctionFnOncePairU64U64U64.call_once
}

/-- Trait implementation: [chain_model_test::c_ties::{impl core::ops::function::FnMut<(u64, u64), u64> for chain_model_test::c_ties::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_ties.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64 :
  core.ops.function.FnMut c_ties.closure_1 (Std.U64 × Std.U64) Std.U64 := {
  FnOnceInst := c_ties.closure_1.Insts.CoreOpsFunctionFnOncePairU64U64U64
  call_mut := c_ties.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64.call_mut
}

/-- [chain_model_test::c_ties::{impl core::ops::function::FnMut<(u64, &'_ u64), u64> for chain_model_test::c_ties::{closure}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_ties.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
  (c : c_ties.closure) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Std.U64 × c_ties.closure)
  := do
  let (t, x) := tupled_args
  let i ← t * 3#u64
  let i1 ← lift (x &&& 7#u64)
  let i2 ← i + i1
  let i3 ← lift (i2 &&& 1023#u64)
  ok (i3, c)

/-- [chain_model_test::c_ties::{impl core::ops::function::FnOnce<(u64, &'_ u64), u64> for chain_model_test::c_ties::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_ties.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64.call_once
  (c : c_ties.closure) (p : (Std.U64 × Std.U64)) : Result Std.U64 := do
  let (i, _) ←
    c_ties.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut c p
  ok i

/-- Trait implementation: [chain_model_test::c_ties::{impl core::ops::function::FnOnce<(u64, &'_ u64), u64> for chain_model_test::c_ties::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_ties.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64 :
  core.ops.function.FnOnce c_ties.closure (Std.U64 × Std.U64) Std.U64 := {
  call_once :=
    c_ties.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64.call_once
}

/-- Trait implementation: [chain_model_test::c_ties::{impl core::ops::function::FnMut<(u64, &'_ u64), u64> for chain_model_test::c_ties::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_ties.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64 :
  core.ops.function.FnMut c_ties.closure (Std.U64 × Std.U64) Std.U64 := {
  FnOnceInst := c_ties.closure.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64
  call_mut :=
    c_ties.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
}

/-- [chain_model_test::c_ties]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.c_ties_loop.body
  (v : alloc.vec.Vec Tag) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Tag) v i
    let (_, i1) := t
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_model_test::c_ties]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def c_ties_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Tag)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_ties_loop.body v iter1 out1)
    (iter, out)

/-- [chain_model_test::c_ties]:
    Source: 'model-test/src/lib.rs' -/
def c_ties (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← tags a
  let s := alloc.vec.Vec.deref v
  let i ← core.slice.Slice.iter s
  let o ←
    core.iter.traits.iterator.Iterator.max.default
      (core.iter.traits.iterator.IteratorSliceIter Tag)
      (Shared0A.Insts.CoreCmpOrd Tag.Insts.CoreCmpOrd) i
  let i1 ← tag_at o
  let s1 := alloc.vec.Vec.deref v
  let i2 ← core.slice.Slice.iter s1
  let o1 ←
    core.iter.traits.iterator.Iterator.min.default
      (core.iter.traits.iterator.IteratorSliceIter Tag)
      (Shared0A.Insts.CoreCmpOrd Tag.Insts.CoreCmpOrd) i2
  let i3 ← tag_at o1
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i1, i3 ] : Array Std.U64
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i4 ← core.slice.Slice.iter a
  let i5 ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
      c_ties.closure.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64 i4 1#u64 ()
  let ret1 ← alloc.vec.Vec.push ret i5
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let ii ← alloc.vec.IntoIteratorVec.into_iter v1
  let i6 ←
    alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold
      c_ties.closure_1.Insts.CoreOpsFunctionFnMutPairU64U64U64 ii 1#u64 ()
  let ret2 ← alloc.vec.Vec.push ret1 i6
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let ii1 ← alloc.vec.IntoIteratorVec.into_iter v2
  let i7 ←
    alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count ii1
  let i8 ← lift (UScalar.cast .U64 i7)
  let ret3 ← alloc.vec.Vec.push ret2 i8
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s3 ← alloc.slice.Slice.sort Tag.Insts.CoreCmpOrd s2
  let v3 := deref_mut_back s3
  let i9 := alloc.vec.Vec.len v3
  c_ties_loop { start := 0#usize, «end» := i9 } v3 ret3

/-- [chain_model_test::map_after]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.map_after_loop.body
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Range Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let i ← 16#u64 * v
    let i1 ← k + i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_model_test::map_after]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def map_after_loop
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => map_after_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::map_after]:
    Source: 'model-test/src/lib.rs' -/
def map_after
  (out : alloc.vec.Vec Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (x : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (PairBoundBound.Insts.CoreOpsRangeRangeBounds Std.U64) m
      (core.ops.range.Bound.Excluded x, core.ops.range.Bound.Unbounded)
  let out1 ← map_after_loop iter out
  alloc.vec.Vec.push out1 NONE

/-- [chain_model_test::map_inside]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.map_inside_loop.body
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Range Std.U64 Std.U64) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let i ← 16#u64 * v
    let i1 ← k + i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_model_test::map_inside]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def map_inside_loop
  (iter : alloc.collections.btree.map.Range Std.U64 Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => map_inside_loop.body iter1 out1)
    (iter, out)

/-- [chain_model_test::map_inside]:
    Source: 'model-test/src/lib.rs' -/
def map_inside
  (out : alloc.vec.Vec Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (x : Std.U64) (y : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (PairBoundBound.Insts.CoreOpsRangeRangeBounds Std.U64) m
      (core.ops.range.Bound.Excluded x, core.ops.range.Bound.Excluded y)
  map_inside_loop iter out

/-- [chain_model_test::c_bounds]:
    Source: 'model-test/src/lib.rs' -/
def c_bounds (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 2#usize }
  let m ← map_of s
  let i ← Slice.index_usize a 0#usize
  let x ← lift (i &&& 15#u64)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (i1 &&& 15#u64)
  let out ← map_after (alloc.vec.Vec.new Std.U64) m x
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← lift (i2 &&& 16#u64)
  if i3 = 0#u64
  then map_inside out m x y
  else
    let v ← narrow a 2#usize
    let b ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v
    let i4 ← lift (UScalar.cast .Usize x)
    let i5 ← lift (i4 &&& 3#usize)
    let i6 ← lift (UScalar.cast .Usize y)
    let i7 ← lift (i6 &&& 7#usize)
    let b1 ←
      bytes.bytes.Bytes.slice (PairBoundBound.Insts.CoreOpsRangeRangeBounds
        Std.Usize) b (core.ops.range.Bound.Excluded i5,
        core.ops.range.Bound.Included i7)
    let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b1
    widen out s1

/-- [chain_model_test::raise]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.raise_loop.body
  (k : Std.U64) (iter : alloc.collections.btree.map.ValuesMut Std.U64 Std.U64)
  (back : alloc.collections.btree.map.ValuesMut Std.U64 Std.U64 →
  alloc.collections.btree.map.ValuesMut Std.U64 Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.ValuesMut Std.U64 Std.U64)
    × (alloc.collections.btree.map.ValuesMut Std.U64 Std.U64 →
    alloc.collections.btree.map.ValuesMut Std.U64 Std.U64))
    (alloc.collections.btree.map.ValuesMut Std.U64 Std.U64))
  := do
  let (o, iter1, next_back) ←
    alloc.collections.btree.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next
      iter
  match o with
  | none => ok (done (let vm := next_back iter1 none
                      back vm))
  | some v =>
    let v1 ← v + 100#u64
    let i ← k + 100#u64
    if v1 = i
    then ok (done (let vm := next_back iter1 (some v1)
                   back vm))
    else
      ok (cont (iter1, fun vm => let vm1 := next_back vm (some v1)
                                 back vm1))

/-- [chain_model_test::raise]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def raise_loop
  (iter : alloc.collections.btree.map.ValuesMut Std.U64 Std.U64)
  (back : alloc.collections.btree.map.ValuesMut Std.U64 Std.U64 →
  alloc.collections.btree.map.ValuesMut Std.U64 Std.U64) (k : Std.U64) :
  Result (alloc.collections.btree.map.ValuesMut Std.U64 Std.U64)
  := do
  loop
    (fun (iter1, back1) => raise_loop.body k iter1 back1)
    (iter, back)

/-- [chain_model_test::raise]:
    Source: 'model-test/src/lib.rs' -/
def raise
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  (k : Std.U64) :
  Result (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  := do
  let (iter, values_mut_back) ←
    alloc.collections.btree.map.BTreeMap.values_mut core.core.clone.CloneGlobal
      m
  let back ← raise_loop iter (fun vm => vm) k
  ok (values_mut_back back)

/-- [chain_model_test::hoist]: loop body 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.chain_model_test.hoist_loop.body
  (k : Std.U64) (iter : alloc.collections.vec_deque.iter_mut.IterMut Std.U64)
  (back : alloc.collections.vec_deque.iter_mut.IterMut Std.U64 →
  alloc.collections.vec_deque.iter_mut.IterMut Std.U64) :
  Result (ControlFlow ((alloc.collections.vec_deque.iter_mut.IterMut Std.U64) ×
    (alloc.collections.vec_deque.iter_mut.IterMut Std.U64 →
    alloc.collections.vec_deque.iter_mut.IterMut Std.U64))
    (alloc.collections.vec_deque.iter_mut.IterMut Std.U64))
  := do
  let (o, iter1, next_back) ←
    alloc.collections.vec_deque.iter_mut.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next
      iter
  match o with
  | none => ok (done (let im := next_back iter1 none
                      back im))
  | some v =>
    if v = k
    then ok (done (let im := next_back iter1 o
                   back im))
    else
      let v1 ← v + 100#u64
      ok (cont (iter1, fun im => let im1 := next_back im (some v1)
                                 back im1))

/-- [chain_model_test::hoist]: loop 0:
    Source: 'model-test/src/lib.rs' -/
@[rust_loop]
def hoist_loop
  (iter : alloc.collections.vec_deque.iter_mut.IterMut Std.U64)
  (back : alloc.collections.vec_deque.iter_mut.IterMut Std.U64 →
  alloc.collections.vec_deque.iter_mut.IterMut Std.U64) (k : Std.U64) :
  Result (alloc.collections.vec_deque.iter_mut.IterMut Std.U64)
  := do
  loop
    (fun (iter1, back1) => hoist_loop.body k iter1 back1)
    (iter, back)

/-- [chain_model_test::hoist]:
    Source: 'model-test/src/lib.rs' -/
def hoist
  (d : alloc.collections.vec_deque.VecDeque Std.U64 Global) (k : Std.U64) :
  Result (alloc.collections.vec_deque.VecDeque Std.U64 Global)
  := do
  let (iter, iter_mut_back) ← alloc.collections.vec_deque.VecDeque.iter_mut d
  let back ← hoist_loop iter (fun im => im) k
  ok (iter_mut_back back)

/-- [chain_model_test::c_breaks]:
    Source: 'model-test/src/lib.rs' -/
def c_breaks (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let k ← lift (i &&& 15#u64)
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let m ← map_of s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let d ← deque_of s1
  let m1 ← raise m k
  let d1 ← hoist d k
  let out ← entries (alloc.vec.Vec.new Std.U64) m1
  let out1 ← items out d1
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let (d2, v1) ←
    alloc.vec.Vec.drain Global
      (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize) v
      { start := 1#usize, «end» := 3#usize }
  let (o, _) ←
    alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next d2
  let i1 ← or_none o
  let out2 ← alloc.vec.Vec.push out1 i1
  let s2 := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out2 s2

/-- [chain_model_test::{impl core::clone::Clone for chain_model_test::Next}::clone]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.Next.Insts.CoreCloneClone.clone (self : Next) : Result Next := do
  let i ← self + 1#u64
  ok i

/-- Trait implementation: [chain_model_test::{impl core::clone::Clone for chain_model_test::Next}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.Next.Insts.CoreCloneClone : core.clone.Clone Next := {
  clone := Next.Insts.CoreCloneClone.clone
}

/-- [chain_model_test::c_copies]:
    Source: 'model-test/src/lib.rs' -/
def c_copies (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let x ←
    if i1 = 1#u64
    then
      do
      let i2 ← Slice.index_usize a 1#usize
      let i3 ← lift (i2 &&& 7#u64)
      ok (some i3)
    else ok none
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 7#u64)
  let i4 ← Slice.index_usize a 3#usize
  let i5 ← lift (i4 &&& 7#u64)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i3, i5 ] : Array Next
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let o ← core.option.Option.as_ref x
  let o1 ← core.option.OptionShared0T.cloned Next.Insts.CoreCloneClone o
  let out ←
    match o1 with
    | none => alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) NONE
    | some y1 => alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) y1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Next) ret ()
  let w ←
    Slice.Insts.AllocBorrowToOwnedVec.to_owned Next.Insts.CoreCloneClone s
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Next) w 0#usize
  let out1 ← alloc.vec.Vec.push out n
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Next) w 1#usize
  let out2 ← alloc.vec.Vec.push out1 n1
  let d ← alloc.collections.vec_deque.VecDequeTGlobal.new Next
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← lift (i6 &&& 7#u64)
  let d1 ← alloc.collections.vec_deque.VecDeque.push_back d i7
  let vd ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone
      Next.Insts.CoreCloneClone core.core.clone.CloneGlobal d1
  let n2 ←
    alloc.collections.vec_deque.VecDeque.Insts.CoreOpsIndexIndexUsizeT.index vd
      0#usize
  let out3 ← alloc.vec.Vec.push out2 n2
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Next) ret
      { «end» := 1#usize }
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Next)
      ret { start := 1#usize }
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  let v ←
    alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec
      Next.Insts.CoreCloneClone (Shared0T.Insts.CoreBorrowBorrow (Slice Next)))
      s3
  let n3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Next) v 1#usize
  let out4 ← alloc.vec.Vec.push out3 n3
  let i8 ← Slice.index_usize a 0#usize
  let i9 ← lift (UScalar.cast .U32 i8)
  let i10 ← lift (i9 &&& 3#u32)
  let p ←
    core.num.nonzero.NonZero.new
      U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner i10
  let i11 ← Slice.index_usize a 1#usize
  let i12 ← lift (UScalar.cast .U32 i11)
  let i13 ← lift (i12 &&& 3#u32)
  let q ←
    core.num.nonzero.NonZero.new
      U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner i13
  match p with
  | none => ok out4
  | some p1 =>
    match q with
    | none => ok out4
    | some q1 =>
      let b ←
        core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq
          U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner
          core.cmp.PartialEqU32 p1 q1
      let i14 ← flag b
      let out5 ← alloc.vec.Vec.push out4 i14
      let b1 ←
        core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.ne
          U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner
          core.cmp.PartialEqU32 p1 q1
      let i15 ← flag b1
      alloc.vec.Vec.push out5 i15

/-- [chain_model_test::c_capacity]:
    Source: 'model-test/src/lib.rs' -/
def c_capacity (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← i >>> 63#i32
  let n ←
    if i1 = 1#u64
    then Slice.index_usize a 0#usize
    else do
         let i2 ← Slice.index_usize a 0#usize
         ok (i2 &&& 255#u64)
  let i2 ← lift (UScalar.cast .Usize n)
  let bm ← bytes.bytes_mut.BytesMut.with_capacity i2
  let i3 ← bytes.bytes_mut.BytesMut.len bm
  let i4 ← lift (UScalar.cast .U64 i3)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i4 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [chain_model_test::c_spent]:
    Source: 'model-test/src/lib.rs' -/
def c_spent (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 2#usize }
  let m ← map_of s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 2#usize }
  let s2 ← set_of s1
  let i ← Slice.index_usize a 0#usize
  let x ← lift (i &&& 15#u64)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (i1 &&& 15#u64)
  let r ← core.ops.range.RangeInclusive.new x x
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 3#u64)
  let r1 ←
    if i3 = 0#u64
    then
      do
      let (_, r2) ←
        core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
          core.iter.range.StepU64 r
      ok r2
    else ok r
  let r2 ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds Std.U64) m
      r1
  let (o, _) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      r2
  let out ← pair_at (alloc.vec.Vec.new Std.U64) o
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← lift (i4 &&& 1#u64)
  if i5 = 1#u64
  then
    let r3 ←
      alloc.collections.btree.set.BTreeSet.range core.core.clone.CloneGlobal
        core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
        (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.U64) s2
        { start := x, «end» := y }
    let (o1, _) ←
      alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
        r3
    let i6 ← «at» o1
    alloc.vec.Vec.push out i6
  else ok out

/-- [chain_model_test::swap_two]:
    Source: 'model-test/src/lib.rs' -/
def swap_two
  (d : alloc.collections.vec_deque.VecDeque Std.U64 Global) :
  Result (alloc.collections.vec_deque.VecDeque Std.U64 Global)
  := do
  let (it, iter_mut_back) ← alloc.collections.vec_deque.VecDeque.iter_mut d
  let (x, it1, next_back) ←
    alloc.collections.vec_deque.iter_mut.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next
      it
  let (y, it2, next_back1) ←
    alloc.collections.vec_deque.iter_mut.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next
      it1
  match x with
  | none =>
    let it3 := next_back1 it2 y
    let it4 := next_back it3 none
    ok (iter_mut_back it4)
  | some x1 =>
    match y with
    | none =>
      let it3 := next_back1 it2 none
      let it4 := next_back it3 x
      ok (iter_mut_back it4)
    | some y1 =>
      let x2 ← y1 + 100#u64
      let y2 ← x1 + 200#u64
      let it3 := next_back1 it2 (some y2)
      let it4 := next_back it3 (some x2)
      ok (iter_mut_back it4)

/-- [chain_model_test::c_loans]:
    Source: 'model-test/src/lib.rs' -/
def c_loans (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let d ← deque_of a
  let d1 ← swap_two d
  items (alloc.vec.Vec.new Std.U64) d1

/-- [chain_model_test::c_sharper]:
    Source: 'model-test/src/lib.rs' -/
def c_sharper (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← narrow a 2#usize
  let i := alloc.vec.Vec.len v
  let h ← i / 2#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := h }
  let x ← bytes.bytes.Bytes.copy_from_slice s
  let i1 ← 2#usize * h
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := h, «end» := i1 }
  let w ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let b ← bytes.bytes.Bytes.Insts.CoreCmpPartialEqVecU8.eq x w
  let i2 ← flag b
  let b1 ← alloc.vec.VecU8.Insts.CoreCmpPartialEqBytes.eq w x
  let i3 ← flag b1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := h }
  let s3 := alloc.vec.Vec.deref v
  let b2 ← core.slice.Slice.starts_with core.cmp.PartialEqU8 s2 s3
  let i4 ← flag b2
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      v { start := h }
  let s5 := alloc.vec.Vec.deref v
  let b3 ← core.slice.Slice.ends_with core.cmp.PartialEqU8 s4 s5
  let i5 ← flag b3
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i2, i3, i4, i5 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := h }
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) v ()
  let o ←
    core.slice.Slice.strip_prefix (Slice.Insts.CoreSliceSlicePattern Std.U8)
      core.cmp.PartialEqU8 s6 s7
  let b4 := core.option.Option.is_some o
  let i6 ← flag b4
  let ret1 ← alloc.vec.Vec.push ret i6
  let i7 ← Slice.index_usize a 0#usize
  let p ← lift (i7 &&& 1#u64)
  let i8 ← Slice.index_usize a 1#usize
  let q ← lift (i8 &&& 1#u64)
  let i9 ← 2#u64 + p
  let s8 ←
    lift (Array.to_slice (Array.make 2#usize [ (1#u64, 2#u64), (i9, 4#u64) ]))
  let m ← paired s8
  let i10 ← 2#u64 + q
  let s9 ←
    lift (Array.to_slice (Array.make 2#usize [ (1#u64, i10), (2#u64, 4#u64) ]))
  let n ← paired s9
  let b5 ←
    commonware_utils.ordered.Map.Insts.CoreCmpPartialEqMap.eq
      core.cmp.PartialEqU64 core.cmp.PartialEqU64 m n
  let i11 ← flag b5
  let ret2 ← alloc.vec.Vec.push ret1 i11
  let s10 ← commonware_utils.ordered.Map.keys m
  let s11 ← commonware_utils.ordered.Map.keys n
  let b6 ←
    commonware_utils.ordered.Set.Insts.CoreCmpPartialEqSet.eq
      core.cmp.PartialEqU64 s10 s11
  let i12 ← flag b6
  let ret3 ← alloc.vec.Vec.push ret2 i12
  let i13 ← lift (UScalar.cast .Usize p)
  let s12 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (Std.U64 × Std.U64)))
      (Array.make 1#usize [ (1#u64, 2#u64) ]) { «end» := i13 }
  let m1 ← paired s12
  let b7 ← commonware_utils.ordered.Map.is_empty m1
  let i14 ← flag b7
  let ret4 ← alloc.vec.Vec.push ret3 i14
  let i15 ← lift (UScalar.cast .Usize q)
  let s13 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64))
      (Array.make 1#usize [ 1#u64 ]) { «end» := i15 }
  let s14 ← ordered s13
  let b8 ← commonware_utils.ordered.Set.is_empty s14
  let i16 ← flag b8
  let ret5 ← alloc.vec.Vec.push ret4 i16
  let i17 ← 1#u64 + p
  let y1 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ 1#u64, i17 ] : Array Std.U64
      2#usize))
  let ret6 := alloc.slice.Slice.into_vec y1
  let r ←
    commonware_utils.ordered.Set.Insts.CoreConvertTryFromVecError.try_from
      core.cmp.OrdU64 ret6
  let out ←
    match r with
    | core.result.Result.Ok _ => alloc.vec.Vec.push ret5 0#u64
    | core.result.Result.Err e =>
      match e with
      | commonware_utils.ordered.Error.DuplicateKey =>
        alloc.vec.Vec.push ret5 1#u64
      | commonware_utils.ordered.Error.DuplicateValue =>
        alloc.vec.Vec.push ret5 2#u64
  let i18 ← 1#u64 + q
  let y2 ←
    lift (Std.Array.to_slice
      (Array.make 2#usize [ (1#u64, 0#i32), (i18, 0#i32) ] : Array (Std.U64 ×
      Std.I32) 2#usize))
  let ret7 := alloc.slice.Slice.into_vec y2
  let r1 ←
    commonware_utils.ordered.Map.Insts.CoreConvertTryFromVecPairError.try_from
      core.cmp.OrdU64 ret7
  let out1 ←
    match r1 with
    | core.result.Result.Ok _ => alloc.vec.Vec.push out 0#u64
    | core.result.Result.Err e =>
      match e with
      | commonware_utils.ordered.Error.DuplicateKey =>
        alloc.vec.Vec.push out 1#u64
      | commonware_utils.ordered.Error.DuplicateValue =>
        alloc.vec.Vec.push out 2#u64
  let i19 ← Slice.index_usize a 2#usize
  let i20 ← Slice.index_usize a 3#usize
  let t ← span i19 i20
  let d ← core.time.Duration.MAX
  let d1 ← core.time.Duration.Insts.CoreOpsArithSubDurationDuration.sub d t
  let o1 ← core.time.Duration.checked_add t d1
  let out2 ← shown out1 o1
  let d2 ← core.time.Duration.MAX
  let d3 ← core.time.Duration.Insts.CoreOpsArithSubDurationDuration.sub d2 t
  let d4 ← core.time.Duration.Insts.CoreOpsArithAddDurationDuration.add t d3
  let out3 ← shown out2 (some d4)
  let d5 ← deque_of a
  let (d6, d7) ←
    alloc.collections.vec_deque.VecDeque.drain
      (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize) d5
      { start := 1#usize, «end» := 3#usize }
  let (o2, _) ←
    alloc.collections.vec_deque.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next
      d6
  let i21 ← or_none o2
  let out4 ← alloc.vec.Vec.push out3 i21
  let out5 ← items out4 d7
  let out6 ← alloc.vec.Vec.push out5 NONE
  let i22 ← lift (UScalar.cast .Usize p)
  let d8 ← alloc.collections.vec_deque.VecDeque.truncate d7 i22
  items out6 d8

/-- [chain_model_test::c_backs]:
    Source: 'model-test/src/lib.rs' -/
def c_backs (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ← map_of a
  let s ← set_of a
  let i ← Slice.index_usize a 0#usize
  let x ← lift (i &&& 7#u64)
  let keys ←
    alloc.collections.btree.map.BTreeMap.keys core.core.clone.CloneGlobal m
  let values ←
    alloc.collections.btree.map.BTreeMap.values core.core.clone.CloneGlobal m
  let entries1 ←
    alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.U64) m
      { start := x }
  let all ←
    alloc.collections.btree.set.BTreeSet.iter core.core.clone.CloneGlobal s
  let some1 ←
    alloc.collections.btree.set.BTreeSet.range core.core.clone.CloneGlobal
      core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
      (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.U64) s
      { start := x }
  let (o, keys1) ←
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedK.next_back
      keys
  let i1 ← «at» o
  let (o1, _) ←
    alloc.collections.btree.map.Keys.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedK.next_back
      keys1
  let i2 ← «at» o1
  let (o2, values1) ←
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedV.next_back
      values
  let i3 ← «at» o2
  let (o3, _) ←
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedV.next_back
      values1
  let i4 ← «at» o3
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i1, i2, i3, i4 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (o4, entries2) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back
      entries1
  let ret1 ← pair_at ret o4
  let (o5, _) ←
    alloc.collections.btree.map.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back
      entries2
  let ret2 ← pair_at ret1 o5
  let (o6, all1) ←
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
      all
  let i5 ← «at» o6
  let ret3 ← alloc.vec.Vec.push ret2 i5
  let (o7, _) ←
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
      all1
  let i6 ← «at» o7
  let ret4 ← alloc.vec.Vec.push ret3 i6
  let (o8, some2) ←
    alloc.collections.btree.set.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
      some1
  let i7 ← «at» o8
  let ret5 ← alloc.vec.Vec.push ret4 i7
  let (o9, _) ←
    alloc.collections.btree.set.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
      some2
  let i8 ← «at» o9
  alloc.vec.Vec.push ret5 i8

/-- [chain_model_test::c_state::{impl core::ops::function::FnMut<(u64, &'_ u64), u64> for chain_model_test::c_state::{closure#3}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_state.closure_3.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
  (c : c_state.closure_3) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Std.U64 × c_state.closure_3)
  := do
  let (t, x) := tupled_args
  let i ← c + 1#u64
  let i1 ← lift (x &&& 3#u64)
  let i2 ← i * i1
  let i3 ← t + i2
  ok (i3, i)

/-- [chain_model_test::c_state::{impl core::ops::function::FnOnce<(u64, &'_ u64), u64> for chain_model_test::c_state::{closure#3}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_state.closure_3.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64.call_once
  (c : c_state.closure_3) (p : (Std.U64 × Std.U64)) : Result Std.U64 := do
  let (i, _) ←
    c_state.closure_3.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut c
      p
  ok i

/-- Trait implementation: [chain_model_test::c_state::{impl core::ops::function::FnOnce<(u64, &'_ u64), u64> for chain_model_test::c_state::{closure#3}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure_3.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64 :
  core.ops.function.FnOnce c_state.closure_3 (Std.U64 × Std.U64) Std.U64 := {
  call_once :=
    c_state.closure_3.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64.call_once
}

/-- Trait implementation: [chain_model_test::c_state::{impl core::ops::function::FnMut<(u64, &'_ u64), u64> for chain_model_test::c_state::{closure#3}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure_3.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64 :
  core.ops.function.FnMut c_state.closure_3 (Std.U64 × Std.U64) Std.U64 := {
  FnOnceInst :=
    c_state.closure_3.Insts.CoreOpsFunctionFnOncePairU64SharedU64U64
  call_mut :=
    c_state.closure_3.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64.call_mut
}

/-- [chain_model_test::c_state::{impl core::ops::function::FnMut<(&'_ u64, &'_ u64), u64> for chain_model_test::c_state::{closure#2}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_state.closure_2.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64.call_mut
  (c : c_state.closure_2) (tupled_args : (Std.U64 × Std.U64)) :
  Result (Std.U64 × c_state.closure_2)
  := do
  let (_, y) := tupled_args
  let i ← c + 10#u64
  let i1 ← i + y
  ok (i1, i)

/-- [chain_model_test::c_state::{impl core::ops::function::FnOnce<(&'_ u64, &'_ u64), u64> for chain_model_test::c_state::{closure#2}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_state.closure_2.Insts.CoreOpsFunctionFnOncePairSharedU64SharedU64U64.call_once
  (c : c_state.closure_2) (p : (Std.U64 × Std.U64)) : Result Std.U64 := do
  let (i, _) ←
    c_state.closure_2.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64.call_mut
      c p
  ok i

/-- Trait implementation: [chain_model_test::c_state::{impl core::ops::function::FnOnce<(&'_ u64, &'_ u64), u64> for chain_model_test::c_state::{closure#2}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure_2.Insts.CoreOpsFunctionFnOncePairSharedU64SharedU64U64 :
  core.ops.function.FnOnce c_state.closure_2 (Std.U64 × Std.U64) Std.U64 := {
  call_once :=
    c_state.closure_2.Insts.CoreOpsFunctionFnOncePairSharedU64SharedU64U64.call_once
}

/-- Trait implementation: [chain_model_test::c_state::{impl core::ops::function::FnMut<(&'_ u64, &'_ u64), u64> for chain_model_test::c_state::{closure#2}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure_2.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64 :
  core.ops.function.FnMut c_state.closure_2 (Std.U64 × Std.U64) Std.U64 := {
  FnOnceInst :=
    c_state.closure_2.Insts.CoreOpsFunctionFnOncePairSharedU64SharedU64U64
  call_mut :=
    c_state.closure_2.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64.call_mut
}

/-- [chain_model_test::c_state::{impl core::ops::function::FnMut<(), u64> for chain_model_test::c_state::{closure#1}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_state.closure_1.Insts.CoreOpsFunctionFnMutTupleU64.call_mut
  (c : c_state.closure_1) (_ : Unit) :
  Result (Std.U64 × c_state.closure_1)
  := do
  let i ← c + 1#u64
  ok (i, i)

/-- [chain_model_test::c_state::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_state::{closure#1}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_state.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_state.closure_1) (_ : Unit) : Result Std.U64 := do
  let (i, _) ←
    c_state.closure_1.Insts.CoreOpsFunctionFnMutTupleU64.call_mut c ()
  ok i

/-- Trait implementation: [chain_model_test::c_state::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_state::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_state.closure_1 Unit Std.U64 := {
  call_once := c_state.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- Trait implementation: [chain_model_test::c_state::{impl core::ops::function::FnMut<(), u64> for chain_model_test::c_state::{closure#1}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure_1.Insts.CoreOpsFunctionFnMutTupleU64 :
  core.ops.function.FnMut c_state.closure_1 Unit Std.U64 := {
  FnOnceInst := c_state.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64
  call_mut := c_state.closure_1.Insts.CoreOpsFunctionFnMutTupleU64.call_mut
}

/-- [chain_model_test::c_state::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_state::{closure}}::call_mut]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_state.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_state.closure) (tupled_args : Std.U64) :
  Result (Bool × c_state.closure)
  := do
  let i ← c + 1#u64
  let i1 ← i % 3#u64
  ok (i1 != 0#u64, i)

/-- [chain_model_test::c_state::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_state::{closure}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_state.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_state.closure) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_state.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c i
  ok b

/-- Trait implementation: [chain_model_test::c_state::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for chain_model_test::c_state::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_state.closure Std.U64 Bool := {
  call_once :=
    c_state.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [chain_model_test::c_state::{impl core::ops::function::FnMut<(&'_ u64,), bool> for chain_model_test::c_state::{closure}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_state.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_state.closure Std.U64 Bool := {
  FnOnceInst := c_state.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_state.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [chain_model_test::c_state]:
    Source: 'model-test/src/lib.rs' -/
def c_state (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let v1 ←
    alloc.vec.Vec.retain Global
      c_state.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool v 0#u64
  let i := Slice.len a
  let i1 ← i + 2#usize
  let v2 ←
    alloc.vec.Vec.resize_with Global
      c_state.closure_1.Insts.CoreOpsFunctionFnMutTupleU64 v1 i1 0#u64
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← lift (i2 &&& 7#u64)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (i4 &&& 7#u64)
  let s ←
    lift (Array.to_slice (Array.make 2#usize [ (1#u64, i3), (2#u64, i5) ]))
  let m ← paired s
  let counted ←
    commonware_utils.ordered.Map.map_values core.clone.CloneU64
      c_state.closure_2.Insts.CoreOpsFunctionFnMutPairSharedU64SharedU64U64 m
      0#u64
  let s1 ← commonware_utils.ordered.Map.values counted
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v2 s1
  let i6 ← core.slice.Slice.iter a
  let i7 ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
      c_state.closure_3.Insts.CoreOpsFunctionFnMutPairU64SharedU64U64 i6 0#u64
      0#u64
  alloc.vec.Vec.push v3 i7

/-- [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(u64,), bool> for chain_model_test::c_lazy::{closure#8}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_lazy.closure_8.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once
  (c : c_lazy.closure_8) (tupled_args : Std.U64) : Result Bool := do
  let i ← tupled_args / c
  ok (i > 1#u64)

/-- Trait implementation: [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(u64,), bool> for chain_model_test::c_lazy::{closure#8}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_8.Insts.CoreOpsFunctionFnOnceTupleU64Bool :
  core.ops.function.FnOnce c_lazy.closure_8 Std.U64 Bool := {
  call_once :=
    c_lazy.closure_8.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once
}

/-- [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_lazy::{closure#7}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_lazy.closure_7.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_lazy.closure_7) (tupled_args : Std.U64) : Result Std.U64 := do
  tupled_args / c

/-- Trait implementation: [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_lazy::{closure#7}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_7.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_lazy.closure_7 Std.U64 Std.U64 := {
  call_once :=
    c_lazy.closure_7.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_lazy::{closure#6}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_lazy.closure_6.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_lazy.closure_6) (tupled_args : Std.U64) : Result Std.U64 := do
  tupled_args / c

/-- Trait implementation: [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_lazy::{closure#6}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_6.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_lazy.closure_6 Std.U64 Std.U64 := {
  call_once :=
    c_lazy.closure_6.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_lazy::{closure#5}}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_lazy.closure_5.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_lazy.closure_5) (tupled_args : Std.U64) : Result Std.U64 := do
  tupled_args + 1#u64

/-- Trait implementation: [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(u64,), u64> for chain_model_test::c_lazy::{closure#5}}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_5.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_lazy.closure_5 Std.U64 Std.U64 := {
  call_once :=
    c_lazy.closure_5.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_lazy::{closure#4}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_lazy.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_lazy.closure_4) (_ : Unit) : Result Std.U64 := do
  10#u64 / c

/-- Trait implementation: [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_lazy::{closure#4}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_lazy.closure_4 Unit Std.U64 := {
  call_once := c_lazy.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), core::option::Option<u64>> for chain_model_test::c_lazy::{closure#3}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_lazy.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once
  (c : c_lazy.closure_3) (_ : Unit) : Result (Option Std.U64) := do
  let i ← 10#u64 / c
  ok (some i)

/-- Trait implementation: [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), core::option::Option<u64>> for chain_model_test::c_lazy::{closure#3}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionU64 :
  core.ops.function.FnOnce c_lazy.closure_3 Unit (Option Std.U64) := {
  call_once :=
    c_lazy.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once
}

/-- [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_lazy::{closure#2}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_lazy.closure_2) (_ : Unit) : Result Std.U64 := do
  10#u64 / c

/-- Trait implementation: [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_lazy::{closure#2}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_lazy.closure_2 Unit Std.U64 := {
  call_once := c_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_lazy::{closure#1}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_lazy.closure_1) (_ : Unit) : Result Std.U64 := do
  10#u64 / c

/-- Trait implementation: [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_lazy::{closure#1}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_lazy.closure_1 Unit Std.U64 := {
  call_once := c_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_lazy::{closure}<'_0>}::call_once]:
    Source: 'model-test/src/lib.rs' -/
def _root_.chain_model_test.c_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_lazy.closure) (_ : Unit) : Result Std.U64 := do
  10#u64 / c

/-- Trait implementation: [chain_model_test::c_lazy::{impl core::ops::function::FnOnce<(), u64> for chain_model_test::c_lazy::{closure}<'_0>}]
    Source: 'model-test/src/lib.rs' -/
@[reducible]
def _root_.chain_model_test.c_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_lazy.closure Unit Std.U64 := {
  call_once := c_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [chain_model_test::c_lazy]:
    Source: 'model-test/src/lib.rs' -/
def c_lazy (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let zero ← lift (i &&& 1#u64)
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 1#usize }
  let m ← map_of s
  let i1 ← Slice.index_usize a 1#usize
  let x ← maybe i1
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 1#u64)
  let r ←
    if i3 = 1#u64
    then ok (core.result.Result.Ok 3#u64)
    else ok (core.result.Result.Err 4#u64)
  let i4 ← Slice.index_usize a 3#usize
  let i5 ← lift (i4 &&& 7#u64)
  match i5 with
  | 0#uscalar =>
    let i6 ← Slice.index_usize a 1#usize
    let i7 ← i6 >>> 1#i32
    let i8 ← lift (i7 &&& 15#u64)
    let (e, _) ←
      alloc.collections.btree.map.BTreeMap.entry core.core.clone.CloneGlobal
        core.cmp.OrdU64 m i8
    let (i9, _) ←
      alloc.collections.btree.map.entry.Entry.or_insert_with core.cmp.OrdU64
        core.core.clone.CloneGlobal
        c_lazy.closure.Insts.CoreOpsFunctionFnOnceTupleU64 e zero
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i9 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 1#uscalar =>
    let (i6, _) ←
      core.option.Option.get_or_insert_with
        c_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64 x zero
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 2#uscalar =>
    let i6 ←
      core.option.Option.unwrap_or_else
        c_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64 x zero
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 3#uscalar =>
    let o ←
      core.option.Option.or_else
        c_lazy.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionU64 x zero
    let i6 ← or_none o
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 4#uscalar =>
    let i6 ←
      core.option.Option.map_or_else
        c_lazy.closure_4.Insts.CoreOpsFunctionFnOnceTupleU64
        c_lazy.closure_5.Insts.CoreOpsFunctionFnOnceTupleU64U64 x zero ()
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 5#uscalar =>
    let i6 ←
      core.result.Result.unwrap_or_else
        c_lazy.closure_6.Insts.CoreOpsFunctionFnOnceTupleU64U64 r zero
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 6#uscalar =>
    let i6 ←
      core.result.Result.map_or
        c_lazy.closure_7.Insts.CoreOpsFunctionFnOnceTupleU64U64 r 1#u64 zero
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | _ =>
    let b ←
      core.option.Option.is_none_or
        c_lazy.closure_8.Insts.CoreOpsFunctionFnOnceTupleU64Bool x zero
    let i6 ← flag b
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [chain_model_test::c_edges]:
    Source: 'model-test/src/lib.rs' -/
def c_edges (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← lift (i &&& 7#u64)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (i1 &&& 7#u64)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 3#u64)
  match i3 with
  | 0#uscalar =>
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
    let i4 ← lift (UScalar.cast .Usize x)
    let i5 ← lift (UScalar.cast .Usize y)
    let (d, v1) ←
      alloc.vec.Vec.drain Global
        (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize) v
        { start := i4, «end» := i5 }
    let (o, _) ←
      alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next d
    let i6 ← or_none o
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i6
    let s := alloc.vec.Vec.deref v1
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
  | 1#uscalar =>
    let d ← deque_of a
    let i4 ← lift (UScalar.cast .Usize x)
    let i5 ← lift (UScalar.cast .Usize y)
    let (d1, d2) ←
      alloc.collections.vec_deque.VecDeque.drain
        (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize) d
        { start := i4, «end» := i5 }
    let (o, _) ←
      alloc.collections.vec_deque.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next
        d1
    let i6 ← or_none o
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i6
    items out d2
  | 2#uscalar =>
    let bm ← map_of a
    let r ←
      alloc.collections.btree.map.BTreeMap.range core.core.clone.CloneGlobal
        core.cmp.OrdU64 (core.borrow.Borrow.Blanket Std.U64) core.cmp.OrdU64
        (PairBoundBound.Insts.CoreOpsRangeRangeBounds Std.U64) bm
        (core.ops.range.Bound.Excluded x, core.ops.range.Bound.Included y)
    let (o, _) ←
      alloc.collections.btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
        r
    pair_at (alloc.vec.Vec.new Std.U64) o
  | _ =>
    let m ← alloc.collections.btree.map.BTreeMapKVGlobal.new Tag Std.U64
    let i4 ← lift (x &&& 1#u64)
    let (_, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        Tag.Insts.CoreCmpOrd m (i4, 10#u64) 1#u64
    let i5 ← lift (y &&& 1#u64)
    let (e, entry_back) ←
      alloc.collections.btree.map.BTreeMap.entry core.core.clone.CloneGlobal
        Tag.Insts.CoreCmpOrd m1 (i5, 20#u64)
    let (i6, or_insert_back) ←
      alloc.collections.btree.map.entry.Entry.or_insert Tag.Insts.CoreCmpOrd
        core.core.clone.CloneGlobal e 5#u64
    let i7 ← i6 + 1#u64
    let e1 := or_insert_back i7
    let m2 := entry_back e1
    tagged_entries (alloc.vec.Vec.new Std.U64) m2

/-- [chain_model_test::run]:
    Source: 'model-test/src/lib.rs' -/
def run
  (case : Std.U32) (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  match case with
  | 0#uscalar => c_map_ends a
  | 1#uscalar => c_map_keys a
  | 2#uscalar => c_map_into a
  | 3#uscalar => c_map_values_mut a
  | 4#uscalar => c_map_iter_mut a
  | 5#uscalar => c_map_range a
  | 6#uscalar => c_map_split a
  | 7#uscalar => c_map_back a
  | 8#uscalar => c_set_calls a
  | 9#uscalar => c_set_whole a
  | 10#uscalar => c_set_range a
  | 11#uscalar => c_deque_calls a
  | 12#uscalar => c_deque_whole a
  | 13#uscalar => c_deque_iter_mut a
  | 14#uscalar => c_bytes_make a
  | 15#uscalar => c_bytes_slice a
  | 16#uscalar => c_bytes_split a
  | 17#uscalar => c_bytes_order a
  | 18#uscalar => c_bytes_keys a
  | 19#uscalar => c_bytes_mut a
  | 20#uscalar => c_time_make a
  | 21#uscalar => c_time_add a
  | 22#uscalar => c_time_new a
  | 23#uscalar => c_time_compare a
  | 24#uscalar => c_option_more a
  | 25#uscalar => c_option_mut a
  | 26#uscalar => c_option_order a
  | 27#uscalar => c_option_deref a
  | 28#uscalar => c_result_more a
  | 29#uscalar => c_non_zero a
  | 30#uscalar => c_numbers a
  | 31#uscalar => c_div_ceil_u64 a
  | 32#uscalar => c_narrowing a
  | 33#uscalar => c_slice_ends a
  | 34#uscalar => c_slice_order a
  | 35#uscalar => c_concat a
  | 36#uscalar => c_search a
  | 37#uscalar => c_vec_more a
  | 38#uscalar => c_sort a
  | 39#uscalar => c_tuple_order a
  | 40#uscalar => c_arc_more a
  | 41#uscalar => c_iter_more a
  | 42#uscalar => c_ordered_set a
  | 43#uscalar => c_ordered_map a
  | 44#uscalar => c_cow a
  | 45#uscalar => c_derived a
  | 46#uscalar => c_chains a
  | 47#uscalar => c_extend a
  | 48#uscalar => c_drain a
  | 49#uscalar => c_overrides a
  | 50#uscalar => c_tagged a
  | 51#uscalar => c_ties a
  | 52#uscalar => c_bounds a
  | 53#uscalar => c_breaks a
  | 54#uscalar => c_copies a
  | 55#uscalar => c_capacity a
  | 56#uscalar => c_spent a
  | 57#uscalar => c_loans a
  | 58#uscalar => c_sharper a
  | 59#uscalar => c_backs a
  | 60#uscalar => c_state a
  | 61#uscalar => c_lazy a
  | 62#uscalar => c_edges a
  | _ => ok (alloc.vec.Vec.new Std.U64)

end chain_model_test
