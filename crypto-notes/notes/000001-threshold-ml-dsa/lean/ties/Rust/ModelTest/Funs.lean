-- Written by code/translate.sh from the crate model-test. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ModelTest.Types
import Rust.ModelTest.Models
import Rust.Std.Extra.AbsI16
import Rust.Std.Extra.ArcEq
import Rust.Std.Extra.BoolNe
import Rust.Std.Extra.BoxNe
import Rust.Std.Extra.BoxSlice
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.CountOnesSize
import Rust.Std.Extra.Dedup
import Rust.Std.Extra.Euclid
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.Isqrt
import Rust.Std.Extra.IsqrtWords
import Rust.Std.Extra.MapMore
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.NegByte
import Rust.Std.Extra.NonZero
import Rust.Std.Extra.NonZeroMore
import Rust.Std.Extra.OptionAsMut
import Rust.Std.Extra.OptionCmp
import Rust.Std.Extra.OptionZeroize
import Rust.Std.Extra.PairGe
import Rust.Std.Extra.PowerOfTwo
import Rust.Std.Extra.Range
import Rust.Std.Extra.ResultAnd
import Rust.Std.Extra.ReverseBits
import Rust.Std.Extra.SaturatingPow
import Rust.Std.Extra.SharedMul
import Rust.Std.Extra.SignedFromByte
import Rust.Std.Extra.SignedFromWord
import Rust.Std.Extra.SignedNeg
import Rust.Std.Extra.SignedNegShort
import Rust.Std.Extra.SliceArrayEq
import Rust.Std.Extra.SliceDefault
import Rust.Std.Extra.SliceVecNe
import Rust.Std.Extra.SortUnstable
import Rust.Std.Extra.Str
import Rust.Std.Extra.StrLen
import Rust.Std.Extra.String
import Rust.Std.Extra.SwapRemove
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Extra.TripleEq
import Rust.Std.Extra.TryReserve
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecEqMore
import Rust.Std.Extra.VecRemove
import Rust.Std.Extra.Zeroizing
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace model_test

/-- Trait implementation: [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T; N]}]
    Source: 'core/src/array/equality.rs' -/
@[reducible]
def _root_.model_test.Array.Insts.CoreCmpPartialEqArray {T : Type} {U : Type} (N : Std.Usize)
  (cmpPartialEqInst : core.cmp.PartialEq T U) : core.cmp.PartialEq (Array T N)
  (Array U N) := {
  eq := core.array.equality.PartialEqArray.eq cmpPartialEqInst
  ne := core.array.equality.PartialEqArray.ne cmpPartialEqInst
}

/-- Trait implementation: [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}]
    Source: 'core/src/array/iter.rs' -/
@[reducible]
impl_def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator (T :
  Type) (N : Std.Usize) : core.iter.traits.iterator.Iterator
  (core.array.iter.IntoIter T N) T := {
  next := core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator T N)
}

/-- Trait implementation: [core::borrow::{impl core::borrow::Borrow<T> for T}]
    Source: 'core/src/borrow.rs' -/
@[reducible]
def _root_.model_test.core.borrow.Borrow.Blanket (T : Type) : core.borrow.Borrow T T := {
  borrow := core.borrow.Borrow.Blanket.borrow
}

/-- Trait implementation: [core::default::{impl core::default::Default for bool}]
    Source: 'core/src/default.rs' -/
@[reducible]
def _root_.model_test.Bool.Insts.CoreDefaultDefault : core.default.Default Bool := {
  default := core.default.DefaultBool.default
}

/-- Trait implementation: [core::iter::adapters::filter::{impl core::iter::traits::iterator::Iterator<Clause0_Item> for core::iter::adapters::filter::Filter<I, P>}]
    Source: 'core/src/iter/adapters/filter.rs' -/
@[reducible]
impl_def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
  {I : Type} {P : Type} {Clause0_Item : Type} (traitsiteratorIteratorInst :
  core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutPTupleSharedClause0_ItemBoolInst : core.ops.function.FnMut P
  Clause0_Item Bool) : core.iter.traits.iterator.Iterator
  (core.iter.adapters.filter.Filter I P) Clause0_Item := {
  next :=
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
    traitsiteratorIteratorInst opsfunctionFnMutPTupleSharedClause0_ItemBoolInst
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
    traitsiteratorIteratorInst
    opsfunctionFnMutPTupleSharedClause0_ItemBoolInst)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
    traitsiteratorIteratorInst
    opsfunctionFnMutPTupleSharedClause0_ItemBoolInst)
}

/-- Trait implementation: [core::iter::adapters::filter_map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::filter_map::FilterMap<I, F>}]
    Source: 'core/src/iter/adapters/filter_map.rs' -/
@[reducible]
impl_def core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator
  {B : Type} {I : Type} {F : Type} {Clause0_Item : Type}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I
  Clause0_Item) (opsfunctionFnMutFTupleClause0_ItemOptionInst :
  core.ops.function.FnMut F Clause0_Item (Option B)) :
  core.iter.traits.iterator.Iterator (core.iter.adapters.filter_map.FilterMap I
  F) B := {
  next :=
    core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
    traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemOptionInst
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator
    traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemOptionInst)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator
    traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemOptionInst)
}

/-- Trait implementation: [core::iter::adapters::map::{impl core::iter::traits::iterator::Iterator<B> for core::iter::adapters::map::Map<I, F>}]
    Source: 'core/src/iter/adapters/map.rs' -/
@[reducible]
impl_def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator {B :
  Type} {I : Type} {F : Type} {Clause0_Item : Type} (traitsiteratorIteratorInst
  : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F
  Clause0_Item B) : core.iter.traits.iterator.Iterator
  (core.iter.adapters.map.Map I F) B := {
  next := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    traitsiteratorIteratorInst opsfunctionFnMutFTupleClause0_ItemBInst)
}

/-- Trait implementation: [core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}]
    Source: 'core/src/iter/adapters/zip.rs' -/
@[reducible]
impl_def core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair {A
  : Type} {B : Type} {Clause0_Item : Type} {Clause1_Item : Type}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator A
  Clause0_Item) (traitsiteratorIteratorInst1 :
  core.iter.traits.iterator.Iterator B Clause1_Item) :
  core.iter.traits.iterator.Iterator (core.iter.adapters.zip.Zip A B)
  (Clause0_Item × Clause1_Item) := {
  next :=
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    traitsiteratorIteratorInst traitsiteratorIteratorInst1
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
    traitsiteratorIteratorInst traitsiteratorIteratorInst1)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
    traitsiteratorIteratorInst traitsiteratorIteratorInst1)
}

/-- Trait implementation: [core::iter::traits::accum::{impl core::iter::traits::accum::Sum<i64> for i64}]
    Source: 'core/src/iter/traits/accum.rs' -/
@[reducible]
def _root_.model_test.I64.Insts.CoreIterTraitsAccumSumI64 : core.iter.traits.accum.Sum Std.I64
  Std.I64 := {
  sum := fun {I : Type} (iteratorIteratorPI64Inst :
    core.iter.traits.iterator.Iterator I Std.I64) =>
    I64.Insts.CoreIterTraitsAccumSumI64.sum iteratorIteratorPI64Inst
}

/-- Trait implementation: [core::iter::traits::accum::{impl core::iter::traits::accum::Sum<u128> for u128}]
    Source: 'core/src/iter/traits/accum.rs' -/
@[reducible]
def _root_.model_test.U128.Insts.CoreIterTraitsAccumSumU128 : core.iter.traits.accum.Sum Std.U128
  Std.U128 := {
  sum := fun {I : Type} (iteratorIteratorPU128Inst :
    core.iter.traits.iterator.Iterator I Std.U128) =>
    U128.Insts.CoreIterTraitsAccumSumU128.sum iteratorIteratorPU128Inst
}

/-- Trait implementation: [core::iter::traits::accum::{impl core::iter::traits::accum::Sum<u16> for u16}]
    Source: 'core/src/iter/traits/accum.rs' -/
@[reducible]
def _root_.model_test.U16.Insts.CoreIterTraitsAccumSumU16 : core.iter.traits.accum.Sum Std.U16
  Std.U16 := {
  sum := fun {I : Type} (iteratorIteratorPU16Inst :
    core.iter.traits.iterator.Iterator I Std.U16) =>
    U16.Insts.CoreIterTraitsAccumSumU16.sum iteratorIteratorPU16Inst
}

/-- Trait implementation: [core::iter::traits::accum::{impl core::iter::traits::accum::Sum<usize> for usize}]
    Source: 'core/src/iter/traits/accum.rs' -/
@[reducible]
def _root_.model_test.Usize.Insts.CoreIterTraitsAccumSumUsize : core.iter.traits.accum.Sum
  Std.Usize Std.Usize := {
  sum := fun {I : Type} (iteratorIteratorPUsizeInst :
    core.iter.traits.iterator.Iterator I Std.Usize) =>
    Usize.Insts.CoreIterTraitsAccumSumUsize.sum iteratorIteratorPUsizeInst
}

/-- Trait implementation: [core::iter::traits::accum::{impl core::iter::traits::accum::Sum<&'a u64> for u64}]
    Source: 'core/src/iter/traits/accum.rs' -/
@[reducible]
def _root_.model_test.U64.Insts.CoreIterTraitsAccumSumSharedAU64 : core.iter.traits.accum.Sum
  Std.U64 Std.U64 := {
  sum := fun {I : Type} (iteratorIteratorPSharedU64Inst :
    core.iter.traits.iterator.Iterator I Std.U64) =>
    U64.Insts.CoreIterTraitsAccumSumSharedAU64.sum
    iteratorIteratorPSharedU64Inst
}

/-- Trait implementation: [core::iter::traits::accum::{impl core::iter::traits::accum::Sum<&'a i32> for i32}]
    Source: 'core/src/iter/traits/accum.rs' -/
@[reducible]
def _root_.model_test.I32.Insts.CoreIterTraitsAccumSumSharedAI32 : core.iter.traits.accum.Sum
  Std.I32 Std.I32 := {
  sum := fun {I : Type} (iteratorIteratorPSharedI32Inst :
    core.iter.traits.iterator.Iterator I Std.I32) =>
    I32.Insts.CoreIterTraitsAccumSumSharedAI32.sum
    iteratorIteratorPSharedI32Inst
}

/-- Trait implementation: [core::num::error::{impl core::fmt::Debug for core::num::error::TryFromIntError}]
    Source: 'core/src/num/error.rs' -/
@[reducible]
def _root_.model_test.core.num.error.TryFromIntError.Insts.CoreFmtDebug : core.fmt.Debug
  core.num.error.TryFromIntError := {
  fmt := core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [core::num::niche_types::{impl core::clone::Clone for core::num::niche_types::NonZeroU64Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.model_test.core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone :
  core.clone.Clone core.num.niche_types.NonZeroU64Inner := {
  clone := core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [core::num::niche_types::{impl core::marker::Copy for core::num::niche_types::NonZeroU64Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.model_test.core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy :
  core.marker.Copy core.num.niche_types.NonZeroU64Inner := {
  cloneInst := core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone
}

/-- Trait implementation: [core::option::{impl core::default::Default for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
def _root_.model_test.core.option.Option.Insts.CoreDefaultDefault (T : Type) :
  core.default.Default (Option T) := {
  default := core.option.Option.Insts.CoreDefaultDefault.default T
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

/-- Trait implementation: [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a [T]> for core::slice::iter::Windows<'a, T>}]
    Source: 'core/src/slice/iter.rs' -/
@[reducible]
impl_def core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice (T :
  Type) : core.iter.traits.iterator.Iterator (core.slice.iter.Windows T) (Slice
  T) := {
  next :=
    core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice
    T)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice
    T)
}

/-- Trait implementation: [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a [T]> for core::slice::iter::Chunks<'a, T>}]
    Source: 'core/src/slice/iter.rs' -/
@[reducible]
impl_def core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice (T :
  Type) : core.iter.traits.iterator.Iterator (core.slice.iter.Chunks T) (Slice
  T) := {
  next :=
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice T)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice T)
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
def _root_.model_test.core.time.Duration.Insts.CoreCmpEq : core.cmp.Eq core.time.Duration := {
  partialEqInst := core.time.Duration.Insts.CoreCmpPartialEqDuration
  assert_fields_are_eq :=
    core.time.Duration.Insts.CoreCmpEq.assert_fields_are_eq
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
  clamp := core.cmp.Ord.clamp.trait_default core.time.Duration.Insts.CoreCmpOrd
}

/-- Trait implementation: [alloc::alloc::{impl core::alloc::AllocatorClone for alloc::alloc::Global}]
    Source: 'alloc/src/alloc.rs' -/
@[reducible]
def _root_.model_test.alloc.alloc.Global.Insts.CoreAllocAllocatorClone :
  core.alloc.AllocatorClone Global := {
  cloneCloneInst := core.core.clone.CloneGlobal
}

/-- Trait implementation: [alloc::boxed::convert::{impl core::convert::From<&'_0 [T]> for alloc::boxed::Box<[T]>}]
    Source: 'alloc/src/boxed/convert.rs' -/
@[reducible]
def _root_.model_test.BoxSlice.Insts.CoreConvertFromShared0Slice {T : Type} (corecloneCloneInst :
  core.clone.Clone T) : core.convert.From (Slice T) (Slice T) := {
  «from» := BoxSlice.Insts.CoreConvertFromShared0Slice.from corecloneCloneInst
}

/-- Trait implementation: [alloc::collections::btree::map::{impl core::iter::traits::iterator::Iterator<(&'a K, &'a V)> for alloc::collections::btree::map::Iter<'a, K, V>}]
    Source: 'alloc/src/collections/btree/map.rs' -/
@[reducible]
impl_def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
  (K : Type) (V : Type) : core.iter.traits.iterator.Iterator
  (alloc.collections.btree.map.Iter K V) (K × V) := {
  next :=
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
    K V)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
    K V)
}

/-- Trait implementation: [alloc::collections::btree::map::{impl core::fmt::Debug for alloc::collections::btree::map::BTreeMap<K, V, A>}]
    Source: 'alloc/src/collections/btree/map.rs' -/
@[reducible]
def _root_.model_test.alloc.collections.btree.map.BTreeMap.Insts.CoreFmtDebug {K : Type} {V :
  Type} {A : Type} (corefmtDebugInst : core.fmt.Debug K) (corefmtDebugInst1 :
  core.fmt.Debug V) (corecloneCloneInst : core.clone.Clone A) : core.fmt.Debug
  (alloc.collections.btree.map.BTreeMap K V A) := {
  fmt := alloc.collections.btree.map.BTreeMap.Insts.CoreFmtDebug.fmt
    corefmtDebugInst corefmtDebugInst1 corecloneCloneInst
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
impl_def alloc.vec.Vec.Insts.CoreCmpEq {T : Type} (A : Type) (corecmpEqInst :
  core.cmp.Eq T) : core.cmp.Eq (alloc.vec.Vec T) := {
  partialEqInst := core.cmp.PartialEqVec corecmpEqInst.partialEqInst
  assert_fields_are_eq := core.cmp.Eq.assert_fields_are_eq.trait_default
    (alloc.vec.Vec.Insts.CoreCmpEq A corecmpEqInst)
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
  clamp := core.cmp.Ord.clamp.trait_default (alloc.vec.Vec.Insts.CoreCmpOrd A
    corecmpOrdInst)
}

/-- Trait implementation: [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}]
    Source: 'alloc/src/vec/mod.rs' -/
@[reducible]
def _root_.model_test.alloc.vec.Vec.Insts.CoreDefaultDefault (T : Type) : core.default.Default
  (alloc.vec.Vec T) := {
  default := alloc.vec.Vec.Insts.CoreDefaultDefault.default T
}

/-- Trait implementation: [subtle::{impl subtle::ConstantTimeEq for u8}]
    Source: 'subtle/src/lib.rs' -/
@[reducible]
def _root_.model_test.U8.Insts.SubtleConstantTimeEq : subtle.ConstantTimeEq Std.U8 := {
  ct_eq := U8.Insts.SubtleConstantTimeEq.ct_eq
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.model_test.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.model_test.U64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.model_test.U32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  coredefaultDefaultInst := core.default.DefaultU32
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.model_test.I32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I32 := {
  coremarkerCopyInst := core.marker.CopyI32
  coredefaultDefaultInst := core.default.DefaultI32
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u128}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.model_test.U128.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U128 := {
  coremarkerCopyInst := core.marker.CopyU128
  coredefaultDefaultInst := core.default.DefaultU128
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.model_test.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.model_test.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.model_test.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [model_test::opt]:
    Source: 'common/model-test/src/lib.rs' -/
def opt (o : Option Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  match o with
  | none => ok (alloc.vec.Vec.new Std.U64)
  | some x =>
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ x ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [model_test::size]:
    Source: 'common/model-test/src/lib.rs' -/
def size (o : Option Std.Usize) : Result (Option Std.U64) := do
  match o with
  | none => ok none
  | some x => let i ← lift (UScalar.cast .U64 x)
              ok (some i)

/-- [model_test::result]:
    Source: 'common/model-test/src/lib.rs' -/
def result
  (a : Slice Std.U64) : Result (core.result.Result Std.U64 Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  if i1 = 1#u64
  then let i2 ← Slice.index_usize a 1#usize
       ok (core.result.Result.Ok i2)
  else let i2 ← Slice.index_usize a 2#usize
       ok (core.result.Result.Err i2)

/-- [model_test::wide]:
    Source: 'common/model-test/src/lib.rs' -/
def wide (low : Std.U64) (high : Std.U64) : Result Std.U128 := do
  let i ← lift (UScalar.cast .U128 low)
  let i1 ← lift (UScalar.cast .U128 high)
  let i2 ← i1 <<< 64#i32
  ok (i ||| i2)

/-- [model_test::halves]:
    Source: 'common/model-test/src/lib.rs' -/
def halves (x : Std.U128) : Result (alloc.vec.Vec Std.U64) := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← x >>> 64#i32
  let i2 ← lift (UScalar.cast .U64 i1)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i, i2 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::widen]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.widen_loop.body
  (iter : core.slice.iter.Iter Std.U8) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U8) × (alloc.vec.Vec Std.U64))
    (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← lift (UScalar.cast .U64 x)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::widen]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def widen_loop
  (iter : core.slice.iter.Iter Std.U8) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => widen_loop.body iter1 out1)
    (iter, out)

/-- [model_test::widen]:
    Source: 'common/model-test/src/lib.rs' -/
def widen
  (out : alloc.vec.Vec Std.U64) (b : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter b
  widen_loop iter out

/-- [model_test::bytes]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.bytes_loop.body
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (alloc.vec.Vec Std.U8))
    (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← lift (UScalar.cast .U8 x)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::bytes]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def bytes_loop
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => bytes_loop.body iter1 out1)
    (iter, out)

/-- [model_test::bytes]:
    Source: 'common/model-test/src/lib.rs' -/
def bytes (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U8) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s
  bytes_loop iter (alloc.vec.Vec.new Std.U8)

/-- [model_test::zip_chunks]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.zip_chunks_loop.body
  (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
  (core.slice.iter.ChunksExact Std.U64)) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.iter.adapters.zip.Zip (core.slice.iter.Iter
    Std.U64) (core.slice.iter.ChunksExact Std.U64)) × (alloc.vec.Vec Std.U64))
    (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      (core.iter.traits.iterator.IteratorChunksExact Std.U64) iter
  match o with
  | none => ok (done out)
  | some p =>
    let (p1, w) := p
    let out1 ← alloc.vec.Vec.push out p1
    let i ← Slice.index_usize w 1#usize
    let out2 ← alloc.vec.Vec.push out1 i
    ok (cont (iter1, out2))

/-- [model_test::zip_chunks]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def zip_chunks_loop
  (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
  (core.slice.iter.ChunksExact Std.U64)) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => zip_chunks_loop.body iter1 out1)
    (iter, out)

/-- [model_test::zip_chunks]:
    Source: 'common/model-test/src/lib.rs' -/
def zip_chunks
  (out : alloc.vec.Vec Std.U64) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← core.slice.Slice.iter x
  let ce ← core.slice.Slice.chunks_exact y 2#usize
  let iter ←
    core.iter.traits.iterator.Iterator.zip.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      (core.iter.traits.collect.IntoIterator.Blanket
      (core.iter.traits.iterator.IteratorChunksExact Std.U64)) i ce
  zip_chunks_loop iter out

/-- [model_test::zip_places]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.zip_places_loop.body
  (iter : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip
  (core.slice.iter.Iter Std.U64) (core.slice.iter.Iter Std.U64)))
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.iter.adapters.enumerate.Enumerate
    (core.iter.adapters.zip.Zip (core.slice.iter.Iter Std.U64)
    (core.slice.iter.Iter Std.U64))) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)) iter
  match o with
  | none => ok (done out)
  | some p =>
    let (j, (p1, q)) := p
    let i ← lift (UScalar.cast .U64 j)
    let out1 ← alloc.vec.Vec.push out i
    let i1 ← lift (p1 ^^^ q)
    let out2 ← alloc.vec.Vec.push out1 i1
    ok (cont (iter1, out2))

/-- [model_test::zip_places]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def zip_places_loop
  (iter : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip
  (core.slice.iter.Iter Std.U64) (core.slice.iter.Iter Std.U64)))
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => zip_places_loop.body iter1 out1)
    (iter, out)

/-- [model_test::zip_places]:
    Source: 'common/model-test/src/lib.rs' -/
def zip_places
  (out : alloc.vec.Vec Std.U64) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← core.slice.Slice.iter x
  let z ←
    core.iter.traits.iterator.Iterator.zip.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.U64) i
      y
  let iter ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)) z
  zip_places_loop iter out

/-- [model_test::order]:
    Source: 'common/model-test/src/lib.rs' -/
def order (o : Ordering) : Result Std.U64 := do
  match o with
  | Ordering.lt => ok 0#u64
  | Ordering.eq => ok 1#u64
  | Ordering.gt => ok 2#u64

/-- [model_test::flip]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.flip_loop.body
  (iter : core.slice.iter.IterMut Std.U64)
  (back : core.slice.iter.IterMut Std.U64 → core.slice.iter.IterMut Std.U64) :
  Result (ControlFlow ((core.slice.iter.IterMut Std.U64) ×
    (core.slice.iter.IterMut Std.U64 → core.slice.iter.IterMut Std.U64))
    (core.slice.iter.IterMut Std.U64))
  := do
  let (o, iter1, next_back) ← core.slice.iter.IteratorIterMut.next iter
  match o with
  | none => ok (done (let im := next_back iter1 none
                      back im))
  | some p =>
    let p1 ← lift (p ^^^ 1#u64)
    ok (cont (iter1, fun im => let im1 := next_back im (some p1)
                               back im1))

/-- [model_test::flip]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def flip_loop
  (iter : core.slice.iter.IterMut Std.U64)
  (back : core.slice.iter.IterMut Std.U64 → core.slice.iter.IterMut Std.U64) :
  Result (core.slice.iter.IterMut Std.U64)
  := do
  loop
    (fun (iter1, back1) => flip_loop.body iter1 back1)
    (iter, back)

/-- [model_test::flip]:
    Source: 'common/model-test/src/lib.rs' -/
def flip (v : Slice Std.U64) : Result (Slice Std.U64) := do
  let (iter, iter_mut_back) ← core.slice.Slice.iter_mut v
  let back ← flip_loop iter (fun im => im)
  ok (iter_mut_back back)

/-- [model_test::{impl core::clone::Clone for model_test::Both<'a>}::clone]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Both.Insts.CoreCloneClone.clone (self : Both) : Result Both := do
  let i ← lift (core.clone.impls.CloneU64.clone self.p)
  let s ← core.clone.impls.CloneShared.clone self.q
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.r)
  ok { p := i, q := s, r := i1 }

/-- [model_test::fill]:
    Source: 'common/model-test/src/lib.rs' -/
def fill
  (out : Slice Std.U64) (k : Std.Usize) (x : Array Std.U64 3#usize) :
  Result (Slice Std.U64)
  := do
  let i ← k + 3#usize
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
      { start := k, «end» := i }
  let s1 ← lift (Array.to_slice x)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  ok (index_mut_back s2)

/-- [model_test::option_step]:
    Source: 'common/model-test/src/lib.rs' -/
def option_step
  (o : Option Std.U64) (y : Std.U64) : Result (Option Std.U64) := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← val + y
    ok (some i)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.U64 residual

/-- [model_test::result_step]:
    Source: 'common/model-test/src/lib.rs' -/
def result_step
  (r : core.result.Result Std.U64 Std.U64) (y : Std.U64) :
  Result (core.result.Result Std.U64 Std.U64)
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← val + y
    ok (core.result.Result.Ok i)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.U64 (core.convert.FromSame Std.U64) residual

/-- [model_test::{impl core::clone::Clone for model_test::Own}::clone]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Own.Insts.CoreCloneClone.clone (self : Own) : Result Own := do
  ok self

/-- Trait implementation: [model_test::{impl core::clone::Clone for model_test::Own}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.Own.Insts.CoreCloneClone : core.clone.Clone Own := {
  clone := Own.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [model_test::{impl core::marker::Copy for model_test::Own}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.Own.Insts.CoreMarkerCopy : core.marker.Copy Own := {
  cloneInst := Own.Insts.CoreCloneClone
}

/-- [model_test::{impl core::default::Default for model_test::Own}::default]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Own.Insts.CoreDefaultDefault.default : Result Own := do
  ok 7#u64

/-- Trait implementation: [model_test::{impl core::default::Default for model_test::Own}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.Own.Insts.CoreDefaultDefault : core.default.Default Own := {
  default := Own.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [model_test::{impl zeroize::DefaultIsZeroes for model_test::Own}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.Own.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Own := {
  coremarkerCopyInst := Own.Insts.CoreMarkerCopy
  coredefaultDefaultInst := Own.Insts.CoreDefaultDefault
}

/-- [model_test::{impl core::cmp::PartialEq<model_test::Id> for model_test::Id}::eq]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Id.Insts.CoreCmpPartialEqId.eq (self : Id) (other : Id) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [model_test::{impl core::cmp::PartialEq<model_test::Id> for model_test::Id}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
impl_def Id.Insts.CoreCmpPartialEqId : core.cmp.PartialEq Id Id := {
  eq := Id.Insts.CoreCmpPartialEqId.eq
  ne := core.cmp.PartialEq.ne.trait_default Id.Insts.CoreCmpPartialEqId
}

/-- [model_test::{impl core::cmp::Eq for model_test::Id}::assert_fields_are_eq]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Id.Insts.CoreCmpEq.assert_fields_are_eq (self : Id) : Result Unit := do
  ok ()

/-- Trait implementation: [model_test::{impl core::cmp::Eq for model_test::Id}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.Id.Insts.CoreCmpEq : core.cmp.Eq Id := {
  partialEqInst := Id.Insts.CoreCmpPartialEqId
  assert_fields_are_eq := Id.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [model_test::{impl core::cmp::Ord for model_test::Id}::cmp]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Id.Insts.CoreCmpOrd.cmp (self : Id) (other : Id) : Result Ordering := do
  ok (core.cmp.impls.OrdU64.cmp self other)

/-- [model_test::{impl core::cmp::PartialOrd<model_test::Id> for model_test::Id}::partial_cmp]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Id.Insts.CoreCmpPartialOrdId.partial_cmp
  (self : Id) (other : Id) : Result (Option Ordering) := do
  let o ← Id.Insts.CoreCmpOrd.cmp self other
  ok (some o)

/-- Trait implementation: [model_test::{impl core::cmp::PartialOrd<model_test::Id> for model_test::Id}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
impl_def Id.Insts.CoreCmpPartialOrdId : core.cmp.PartialOrd Id Id := {
  partialEqInst := Id.Insts.CoreCmpPartialEqId
  partial_cmp := Id.Insts.CoreCmpPartialOrdId.partial_cmp
  lt := core.cmp.PartialOrd.lt.trait_default Id.Insts.CoreCmpPartialOrdId
  le := core.cmp.PartialOrd.le.trait_default Id.Insts.CoreCmpPartialOrdId
  gt := core.cmp.PartialOrd.gt.trait_default Id.Insts.CoreCmpPartialOrdId
  ge := core.cmp.PartialOrd.ge.trait_default Id.Insts.CoreCmpPartialOrdId
}

/-- Trait implementation: [model_test::{impl core::cmp::Ord for model_test::Id}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
impl_def Id.Insts.CoreCmpOrd : core.cmp.Ord Id := {
  eqInst := Id.Insts.CoreCmpEq
  partialOrdInst := Id.Insts.CoreCmpPartialOrdId
  cmp := Id.Insts.CoreCmpOrd.cmp
  max := core.cmp.Ord.max.trait_default Id.Insts.CoreCmpOrd
  min := core.cmp.Ord.min.trait_default Id.Insts.CoreCmpOrd
  clamp := core.cmp.Ord.clamp.trait_default Id.Insts.CoreCmpOrd
}

/-- [model_test::live]:
    Source: 'common/model-test/src/lib.rs' -/
def live
  (m : alloc.collections.btree.map.BTreeMap Id Std.U64 Global) (k : Id) :
  Result (Std.U64 × (Std.U64 → alloc.collections.btree.map.BTreeMap Id Std.U64
    Global))
  := do
  let (o, get_mut_back) ←
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Id) Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd m
      k
  match o with
  | none => fail panic
  | some «at» => let back := fun i => get_mut_back (some i)
                 ok («at», back)

/-- [model_test::level]:
    Source: 'common/model-test/src/lib.rs' -/
def level
  (m : alloc.collections.btree.map.BTreeMap (alloc.vec.Vec Std.U8) (Std.U64 ×
  Std.U64) Global) (k : alloc.vec.Vec Std.U8) (d : Std.U64) :
  Result (Std.U64 × (Std.U64 → alloc.collections.btree.map.BTreeMap
    (alloc.vec.Vec Std.U8) (Std.U64 × Std.U64) Global))
  := do
  let (e, entry_back) ←
    alloc.collections.btree.map.BTreeMap.entry core.core.clone.CloneGlobal
      (alloc.vec.Vec.Insts.CoreCmpOrd Global core.cmp.OrdU8) m k
  let ((i, i1), or_insert_back) ←
    alloc.collections.btree.map.entry.Entry.or_insert
      (alloc.vec.Vec.Insts.CoreCmpOrd Global core.cmp.OrdU8)
      core.core.clone.CloneGlobal e (0#u64, d)
  let i2 ← i1 + 1#u64
  let back := fun i3 => let e1 := or_insert_back (i3, i2)
                        entry_back e1
  ok (i, back)

/-- [model_test::above::{impl core::ops::function::FnMut<((&'_ model_test::Id, &'_ u64),), model_test::Id> for model_test::above::{closure#1}}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.above.closure_1.Insts.CoreOpsFunctionFnMutTuplePairSharedIdSharedU64Id.call_mut
  (c : above.closure_1) (tupled_args : (Id × Std.U64)) :
  Result (Id × above.closure_1)
  := do
  let (k, _) := tupled_args
  ok (k, c)

/-- [model_test::above::{impl core::ops::function::FnOnce<((&'_ model_test::Id, &'_ u64),), model_test::Id> for model_test::above::{closure#1}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.above.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairSharedIdSharedU64Id.call_once
  (c : above.closure_1) (p : (Id × Std.U64)) : Result Id := do
  let (i, _) ←
    above.closure_1.Insts.CoreOpsFunctionFnMutTuplePairSharedIdSharedU64Id.call_mut
      c p
  ok i

/-- Trait implementation: [model_test::above::{impl core::ops::function::FnOnce<((&'_ model_test::Id, &'_ u64),), model_test::Id> for model_test::above::{closure#1}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.above.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairSharedIdSharedU64Id :
  core.ops.function.FnOnce above.closure_1 (Id × Std.U64) Id := {
  call_once :=
    above.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairSharedIdSharedU64Id.call_once
}

/-- Trait implementation: [model_test::above::{impl core::ops::function::FnMut<((&'_ model_test::Id, &'_ u64),), model_test::Id> for model_test::above::{closure#1}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.above.closure_1.Insts.CoreOpsFunctionFnMutTuplePairSharedIdSharedU64Id :
  core.ops.function.FnMut above.closure_1 (Id × Std.U64) Id := {
  FnOnceInst :=
    above.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairSharedIdSharedU64Id
  call_mut :=
    above.closure_1.Insts.CoreOpsFunctionFnMutTuplePairSharedIdSharedU64Id.call_mut
}

/-- [model_test::above::{impl core::ops::function::FnMut<(&'_ (&'_ model_test::Id, &'_ u64),), bool> for model_test::above::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.above.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairSharedIdSharedU64Bool.call_mut
  (c : above.closure) (tupled_args : (Id × Std.U64)) :
  Result (Bool × above.closure)
  := do
  let (_, x) := tupled_args
  ok (decide (x >= c), c)

/-- [model_test::above::{impl core::ops::function::FnOnce<(&'_ (&'_ model_test::Id, &'_ u64),), bool> for model_test::above::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.above.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairSharedIdSharedU64Bool.call_once
  (c : above.closure) (p : (Id × Std.U64)) : Result Bool := do
  let (b, _) ←
    above.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairSharedIdSharedU64Bool.call_mut
      c p
  ok b

/-- Trait implementation: [model_test::above::{impl core::ops::function::FnOnce<(&'_ (&'_ model_test::Id, &'_ u64),), bool> for model_test::above::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.above.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairSharedIdSharedU64Bool
  : core.ops.function.FnOnce above.closure (Id × Std.U64) Bool := {
  call_once :=
    above.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairSharedIdSharedU64Bool.call_once
}

/-- Trait implementation: [model_test::above::{impl core::ops::function::FnMut<(&'_ (&'_ model_test::Id, &'_ u64),), bool> for model_test::above::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.above.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairSharedIdSharedU64Bool
  : core.ops.function.FnMut above.closure (Id × Std.U64) Bool := {
  FnOnceInst :=
    above.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairSharedIdSharedU64Bool
  call_mut :=
    above.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairSharedIdSharedU64Bool.call_mut
}

/-- [model_test::above]:
    Source: 'common/model-test/src/lib.rs' -/
def above
  (m : alloc.collections.btree.map.BTreeMap Id Std.U64 Global) (v : Std.U64) :
  Result (alloc.vec.Vec Id)
  := do
  let all ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m
  let f ←
    core.iter.traits.iterator.Iterator.filter.default
      (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
      Id Std.U64)
      above.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairSharedIdSharedU64Bool
      all v
  let m1 ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
      (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
      Id Std.U64)
      above.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairSharedIdSharedU64Bool)
      above.closure_1.Insts.CoreOpsFunctionFnMutTuplePairSharedIdSharedU64Id f
      ()
  core.iter.traits.iterator.Iterator.collect.default
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
    (alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV
    Id Std.U64)
    above.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairSharedIdSharedU64Bool)
    above.closure_1.Insts.CoreOpsFunctionFnMutTuplePairSharedIdSharedU64Id)
    (core.iter.traits.collect.FromIteratorVec Id) m1

/-- [model_test::number_step::{impl core::ops::function::FnOnce<(&'_ u64,), u64> for model_test::number_step::{closure#2}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.number_step.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64.call_once
  (c : number_step.closure_2) (tupled_args : Std.U64) : Result Std.U64 := do
  ok tupled_args

/-- Trait implementation: [model_test::number_step::{impl core::ops::function::FnOnce<(&'_ u64,), u64> for model_test::number_step::{closure#2}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.number_step.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64 :
  core.ops.function.FnOnce number_step.closure_2 Std.U64 Std.U64 := {
  call_once :=
    number_step.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64.call_once
}

/-- [model_test::number_step::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::number_step::{closure#1}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.number_step.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : number_step.closure_1) (tupled_args : Std.U64) : Result Std.U64 := do
  ok tupled_args

/-- Trait implementation: [model_test::number_step::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::number_step::{closure#1}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.number_step.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce number_step.closure_1 Std.U64 Std.U64 := {
  call_once :=
    number_step.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [model_test::number_step::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::number_step::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.number_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : number_step.closure) (tupled_args : Std.U64) : Result Std.U64 := do
  ok tupled_args

/-- Trait implementation: [model_test::number_step::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::number_step::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.number_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce number_step.closure Std.U64 Std.U64 := {
  call_once :=
    number_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [model_test::number_step]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.number_step_loop.body
  (iter : alloc.vec.into_iter.IntoIter Id) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter Id) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done out)
  | some j => let out1 ← alloc.vec.Vec.push out j
              ok (cont (iter1, out1))

/-- [model_test::number_step]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def number_step_loop
  (iter : alloc.vec.into_iter.IntoIter Id) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => number_step_loop.body iter1 out1)
    (iter, out)

/-- [model_test::number_step]:
    Source: 'common/model-test/src/lib.rs' -/
def number_step
  (m : alloc.collections.btree.map.BTreeMap Id Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) (x : Std.U64) :
  Result ((alloc.collections.btree.map.BTreeMap Id Std.U64 Global) ×
    (alloc.vec.Vec Std.U64))
  := do
  let i ← x >>> 4#i32
  let i1 ← lift (i &&& 7#u64)
  let i2 ← x >>> 8#i32
  let v ← lift (i2 &&& 15#u64)
  let i3 ← lift (x &&& 15#u64)
  match i3 with
  | 0#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        Id.Insts.CoreCmpOrd m i1 v
    let i4 ←
      core.option.Option.map_or
        number_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 o 99#u64 ()
    let out1 ← alloc.vec.Vec.push out i4
    ok (m1, out1)
  | 1#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        Id.Insts.CoreCmpOrd m i1 v
    let i4 ←
      core.option.Option.map_or
        number_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 o 99#u64 ()
    let out1 ← alloc.vec.Vec.push out i4
    ok (m1, out1)
  | 2#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        Id.Insts.CoreCmpOrd m i1 v
    let i4 ←
      core.option.Option.map_or
        number_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 o 99#u64 ()
    let out1 ← alloc.vec.Vec.push out i4
    ok (m1, out1)
  | 3#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        Id.Insts.CoreCmpOrd m i1 v
    let i4 ←
      core.option.Option.map_or
        number_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 o 99#u64 ()
    let out1 ← alloc.vec.Vec.push out i4
    ok (m1, out1)
  | 4#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        Id.Insts.CoreCmpOrd m i1 v
    let i4 ←
      core.option.Option.map_or
        number_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 o 99#u64 ()
    let out1 ← alloc.vec.Vec.push out i4
    ok (m1, out1)
  | 5#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        Id.Insts.CoreCmpOrd m i1 v
    let i4 ←
      core.option.Option.map_or
        number_step.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 o 99#u64 ()
    let out1 ← alloc.vec.Vec.push out i4
    ok (m1, out1)
  | 6#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Id) Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd
        m i1
    let i4 ←
      core.option.Option.map_or
        number_step.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64 o 99#u64
        ()
    let out1 ← alloc.vec.Vec.push out i4
    ok (m1, out1)
  | 7#uscalar =>
    let (o, m1) ←
      alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Id) Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd
        m i1
    let i4 ←
      core.option.Option.map_or
        number_step.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64 o 99#u64
        ()
    let out1 ← alloc.vec.Vec.push out i4
    ok (m1, out1)
  | 8#uscalar =>
    let o ←
      alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Id) Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd
        m i1
    let i4 ←
      core.option.Option.map_or
        number_step.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64 o
        99#u64 ()
    let out1 ← alloc.vec.Vec.push out i4
    ok (m, out1)
  | 9#uscalar =>
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Id)
        Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd m i1
    let i4 ← lift (core.convert.num.FromU64Bool.from b)
    let out1 ← alloc.vec.Vec.push out i4
    ok (m, out1)
  | 10#uscalar =>
    let (o, get_mut_back) ←
      alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Id) Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd
        m i1
    match o with
    | none => let m1 := get_mut_back none
              ok (m1, out)
    | some y => let y1 ← y + v
                let m1 := get_mut_back (some y1)
                ok (m1, out)
  | 11#uscalar =>
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Id)
        Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd m i1
    if b
    then let (_, live_back) ← live m i1
         let m1 := live_back v
         ok (m1, out)
    else
      if v = 0#u64
      then let (_, live_back) ← live m i1
           let m1 := live_back v
           ok (m1, out)
      else ok (m, out)
  | 12#uscalar =>
    let b ←
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Id)
        Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd m i1
    if b
    then
      let i4 ←
        alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index
          core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Id)
          Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd m i1
      let out1 ← alloc.vec.Vec.push out i4
      ok (m, out1)
    else
      if v = 0#u64
      then
        let i4 ←
          alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index
            core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Id)
            Id.Insts.CoreCmpOrd Id.Insts.CoreCmpOrd m i1
        let out1 ← alloc.vec.Vec.push out i4
        ok (m, out1)
      else ok (m, out)
  | 13#uscalar =>
    let (e, entry_back) ←
      alloc.collections.btree.map.BTreeMap.entry core.core.clone.CloneGlobal
        Id.Insts.CoreCmpOrd m i1
    let (i4, or_insert_back) ←
      alloc.collections.btree.map.entry.Entry.or_insert Id.Insts.CoreCmpOrd
        core.core.clone.CloneGlobal e v
    let i5 ← i4 + 1#u64
    let e1 := or_insert_back i5
    let m1 := entry_back e1
    ok (m1, out)
  | 14#uscalar =>
    let v1 ← above m v
    let iter ← alloc.vec.IntoIteratorVec.into_iter v1
    let out1 ← number_step_loop iter out
    ok (m, out1)
  | _ =>
    let m1 ←
      if v < 3#u64
      then
        alloc.collections.btree.map.BTreeMap.clear core.core.clone.CloneGlobal
          m
      else ok m
    let b ←
      alloc.collections.btree.map.BTreeMap.is_empty core.core.clone.CloneGlobal
        m1
    let i4 ← lift (core.convert.num.FromU64Bool.from b)
    let out1 ← alloc.vec.Vec.push out i4
    ok (m1, out1)

/-- [model_test::map_numbers]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.map_numbers_loop0.body
  (iter : core.slice.iter.Iter Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Id Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) ×
    (alloc.collections.btree.map.BTreeMap Id Std.U64 Global) × (alloc.vec.Vec
    Std.U64)) ((alloc.collections.btree.map.BTreeMap Id Std.U64 Global) ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done (m, out))
  | some x => let (m1, out1) ← number_step m out x
              ok (cont (iter1, m1, out1))

/-- [model_test::map_numbers]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def map_numbers_loop0
  (iter : core.slice.iter.Iter Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Id Std.U64 Global)
  (out : alloc.vec.Vec Std.U64) :
  Result ((alloc.collections.btree.map.BTreeMap Id Std.U64 Global) ×
    (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, m1, out1) => map_numbers_loop0.body iter1 m1 out1)
    (iter, m, out)

/-- [model_test::map_numbers]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.map_numbers_loop1.body
  (iter : alloc.collections.btree.map.Iter Id Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Id Std.U64) ×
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

/-- [model_test::map_numbers]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def map_numbers_loop1
  (iter : alloc.collections.btree.map.Iter Id Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => map_numbers_loop1.body iter1 out1)
    (iter, out)

/-- [model_test::map_numbers]:
    Source: 'common/model-test/src/lib.rs' -/
def map_numbers (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ← alloc.collections.btree.map.BTreeMapKVGlobal.new Id Std.U64
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a
  let (m1, out) ← map_numbers_loop0 iter m (alloc.vec.Vec.new Std.U64)
  let iter1 ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m1
  map_numbers_loop1 iter1 out

/-- [model_test::bytes_step]:
    Source: 'common/model-test/src/lib.rs' -/
def bytes_step
  (m : alloc.collections.btree.map.BTreeMap (alloc.vec.Vec Std.U8) (Std.U64 ×
  Std.U64) Global) (out : alloc.vec.Vec Std.U64) (x : Std.U64) :
  Result ((alloc.collections.btree.map.BTreeMap (alloc.vec.Vec Std.U8) (Std.U64
    × Std.U64) Global) × (alloc.vec.Vec Std.U64))
  := do
  let i ← lift (x &&& 1#u64)
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← x >>> 1#i32
  let i3 ← lift (i2 &&& 1#u64)
  let i4 ← lift (UScalar.cast .U8 i3)
  let i5 ← i4 * 200#u8
  let i6 ← x >>> 2#i32
  let i7 ← lift (i6 &&& 1#u64)
  let i8 ← lift (UScalar.cast .U8 i7)
  let i9 ← x >>> 3#i32
  let i10 ← lift (i9 &&& 3#u64)
  let i11 ← lift (UScalar.cast .Usize i10)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
      (Array.make 3#usize [ i1, i5, i8 ]) { «end» := i11 }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i12 ← x >>> 5#i32
  let i13 ← lift (i12 &&& 15#u64)
  let (unit, level_back) ← level m v i13
  let unit1 ← unit + 2#u64
  let out1 ← alloc.vec.Vec.push out unit1
  let m1 := level_back unit1
  ok (m1, out1)

/-- [model_test::map_bytes]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.map_bytes_loop0.body
  (iter : core.slice.iter.Iter Std.U64)
  (m : alloc.collections.btree.map.BTreeMap (alloc.vec.Vec Std.U8) (Std.U64 ×
  Std.U64) Global) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) ×
    (alloc.collections.btree.map.BTreeMap (alloc.vec.Vec Std.U8) (Std.U64 ×
    Std.U64) Global) × (alloc.vec.Vec Std.U64))
    ((alloc.collections.btree.map.BTreeMap (alloc.vec.Vec Std.U8) (Std.U64 ×
    Std.U64) Global) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done (m, out))
  | some x => let (m1, out1) ← bytes_step m out x
              ok (cont (iter1, m1, out1))

/-- [model_test::map_bytes]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def map_bytes_loop0
  (iter : core.slice.iter.Iter Std.U64)
  (m : alloc.collections.btree.map.BTreeMap (alloc.vec.Vec Std.U8) (Std.U64 ×
  Std.U64) Global) (out : alloc.vec.Vec Std.U64) :
  Result ((alloc.collections.btree.map.BTreeMap (alloc.vec.Vec Std.U8) (Std.U64
    × Std.U64) Global) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, m1, out1) => map_bytes_loop0.body iter1 m1 out1)
    (iter, m, out)

/-- [model_test::map_bytes]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.map_bytes_loop1.body
  (iter : alloc.collections.btree.map.Iter (alloc.vec.Vec Std.U8) (Std.U64 ×
  Std.U64)) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter (alloc.vec.Vec Std.U8)
    (Std.U64 × Std.U64)) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
      iter
  match o with
  | none => ok (done out)
  | some p =>
    let (k, v) := p
    let s := alloc.vec.Vec.deref k
    let out1 ← widen out s
    let (i, i1) := v
    let out2 ← alloc.vec.Vec.push out1 i
    let out3 ← alloc.vec.Vec.push out2 i1
    ok (cont (iter1, out3))

/-- [model_test::map_bytes]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def map_bytes_loop1
  (iter : alloc.collections.btree.map.Iter (alloc.vec.Vec Std.U8) (Std.U64 ×
  Std.U64)) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => map_bytes_loop1.body iter1 out1)
    (iter, out)

/-- [model_test::map_bytes]:
    Source: 'common/model-test/src/lib.rs' -/
def map_bytes (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let m ←
    alloc.collections.btree.map.BTreeMapKVGlobal.new (alloc.vec.Vec Std.U8)
      (Std.U64 × Std.U64)
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a
  let (m1, out) ← map_bytes_loop0 iter m (alloc.vec.Vec.new Std.U64)
  let iter1 ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m1
  map_bytes_loop1 iter1 out

/-- [model_test::time::{impl core::ops::function::FnOnce<(core::cmp::Ordering,), u64> for model_test::time::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.time.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64.call_once
  (c : time.closure) (tupled_args : Ordering) : Result Std.U64 := do
  order tupled_args

/-- Trait implementation: [model_test::time::{impl core::ops::function::FnOnce<(core::cmp::Ordering,), u64> for model_test::time::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.time.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64 :
  core.ops.function.FnOnce time.closure Ordering Std.U64 := {
  call_once :=
    time.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64.call_once
}

/-- [model_test::time]:
    Source: 'common/model-test/src/lib.rs' -/
def time
  (case : Std.U32) (x : core.time.Duration) (y : core.time.Duration)
  (n : Std.U32) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match case with
  | 0#uscalar =>
    let b ← core.time.Duration.Insts.CoreCmpPartialEqDuration.eq x y
    let i ← lift (core.convert.num.FromU64Bool.from b)
    let o ← core.time.Duration.Insts.CoreCmpOrd.cmp x y
    let i1 ← order o
    let o1 ← core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp x y
    let i2 ←
      core.option.Option.map_or
        time.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64 o1 9#u64 ()
    let b1 ← core.time.Duration.is_zero x
    let i3 ← lift (core.convert.num.FromU64Bool.from b1)
    let y1 ←
      lift (Std.Array.to_slice (Array.make 4#usize [ i, i1, i2, i3 ] : Array
        Std.U64 4#usize))
    ok (alloc.slice.Slice.into_vec y1)
  | 1#uscalar =>
    let d ← core.cmp.Ord.max.trait_default core.time.Duration.Insts.CoreCmpOrd x y
    let i ← core.time.Duration.as_nanos d
    halves i
  | 2#uscalar =>
    let o ← core.time.Duration.checked_sub x y
    match o with
    | none => ok (alloc.vec.Vec.new Std.U64)
    | some z => let i ← core.time.Duration.as_nanos z
                halves i
  | 3#uscalar =>
    let x1 ←
      core.time.Duration.Insts.CoreOpsArithAddAssignDuration.add_assign x y
    let i ← core.time.Duration.as_nanos x1
    halves i
  | _ =>
    let d ← core.time.Duration.Insts.CoreOpsArithMulU32Duration.mul x n
    let i ← core.time.Duration.as_nanos d
    halves i

/-- [model_test::text]:
    Source: 'common/model-test/src/lib.rs' -/
def text
  (case : Std.U32) (x : String) (y : String) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match case with
  | 0#uscalar =>
    let s ← alloc.string.String.as_bytes x
    widen (alloc.vec.Vec.new Std.U64) s
  | 1#uscalar =>
    let s ← alloc.string.String.Insts.CoreCloneClone.clone y
    let s1 ← alloc.string.String.as_bytes s
    widen (alloc.vec.Vec.new Std.U64) s1
  | _ =>
    let b ← alloc.string.String.Insts.CoreCmpPartialEqString.eq x y
    let i ← lift (core.convert.num.FromU64Bool.from b)
    alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i

/-- [model_test::c_then_some]:
    Source: 'common/model-test/src/lib.rs' -/
def c_then_some (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i1 = 1#u64) i2
  opt o

/-- [model_test::c_then::{impl core::ops::function::FnOnce<(), u64> for model_test::c_then::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_then.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_then.closure) (_ : Unit) : Result Std.U64 := do
  let i ← Slice.index_usize c 1#usize
  let i1 ← Slice.index_usize c 2#usize
  i + i1

/-- Trait implementation: [model_test::c_then::{impl core::ops::function::FnOnce<(), u64> for model_test::c_then::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_then.closure.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_then.closure Unit Std.U64 := {
  call_once := c_then.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [model_test::c_then]:
    Source: 'common/model-test/src/lib.rs' -/
def c_then (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let o ←
    core.bool.Bool.then c_then.closure.Insts.CoreOpsFunctionFnOnceTupleU64 (i1
      = 1#u64) a
  opt o

/-- [model_test::c_option_try]:
    Source: 'common/model-test/src/lib.rs' -/
def c_option_try (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i1 = 1#u64) i2
  let i3 ← Slice.index_usize a 2#usize
  let o1 ← option_step o i3
  opt o1

/-- [model_test::c_result_try]:
    Source: 'common/model-test/src/lib.rs' -/
def c_result_try (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i1 = 1#u64) i2
  let i3 ← Slice.index_usize a 2#usize
  let r ← core.option.Option.ok_or o i3
  let i4 ← Slice.index_usize a 3#usize
  let r1 ← result_step r i4
  match r1 with
  | core.result.Result.Ok x =>
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 0#u64, x ] : Array Std.U64
        2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | core.result.Result.Err e =>
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 1#u64, e ] : Array Std.U64
        2#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_is_ok_and::{impl core::ops::function::FnOnce<(u64,), bool> for model_test::c_is_ok_and::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_is_ok_and.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once
  (c : c_is_ok_and.closure) (tupled_args : Std.U64) : Result Bool := do
  let i ← tupled_args + 1#u64
  ok (i > c)

/-- Trait implementation: [model_test::c_is_ok_and::{impl core::ops::function::FnOnce<(u64,), bool> for model_test::c_is_ok_and::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_is_ok_and.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool :
  core.ops.function.FnOnce c_is_ok_and.closure Std.U64 Bool := {
  call_once :=
    c_is_ok_and.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once
}

/-- [model_test::c_is_ok_and]:
    Source: 'common/model-test/src/lib.rs' -/
def c_is_ok_and (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 2#usize
  let r ← result a
  let b ←
    core.result.Result.is_ok_and
      c_is_ok_and.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool r y
  let i ← lift (core.convert.num.FromU64Bool.from b)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_unwrap_or]:
    Source: 'common/model-test/src/lib.rs' -/
def c_unwrap_or (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let r ← result a
  let i ← Slice.index_usize a 3#usize
  let i1 ← core.result.Result.unwrap_or r i
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_result_ok]:
    Source: 'common/model-test/src/lib.rs' -/
def c_result_ok (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let r ← result a
  let o ← core.result.Result.ok r
  opt o

/-- [model_test::c_map_err::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::c_map_err::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_map_err.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_map_err.closure) (tupled_args : Std.U64) : Result Std.U64 := do
  tupled_args + c

/-- Trait implementation: [model_test::c_map_err::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::c_map_err::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_map_err.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_map_err.closure Std.U64 Std.U64 := {
  call_once :=
    c_map_err.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [model_test::c_map_err]:
    Source: 'common/model-test/src/lib.rs' -/
def c_map_err (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 3#usize
  let r ← result a
  let r1 ←
    core.result.Result.map_err
      c_map_err.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 r y
  match r1 with
  | core.result.Result.Ok x =>
    let y1 ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 0#u64, x ] : Array Std.U64
        2#usize))
    ok (alloc.slice.Slice.into_vec y1)
  | core.result.Result.Err e =>
    let y1 ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 1#u64, e ] : Array Std.U64
        2#usize))
    ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_expect_unwrap]:
    Source: 'common/model-test/src/lib.rs' -/
def c_expect_unwrap (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let r ← result a
  let o ← core.result.Result.ok r
  let x ← core.option.Option.expect o (Rust.toStr "a value")
  let i ← Slice.index_usize a 3#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← lift (core.convert.num.FromU128U32.from i1)
  let i3 ← Slice.index_usize a 2#usize
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← i2 + i4
  let r1 ← U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from i5
  let y ←
    core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug
      r1 (Rust.toStr "fits")
  let i6 ← lift (UScalar.cast .U64 y)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ x, i6 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_u8_try_from]:
    Source: 'common/model-test/src/lib.rs' -/
def c_u8_try_from (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let r ← U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i1
  let i2 ← core.result.Result.unwrap_or r core.num.U8.MAX
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← Slice.index_usize a 0#usize
  let i5 ← lift (UScalar.cast .Usize i4)
  let r1 ← U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i5
  let o ← core.result.Result.ok r1
  let b := core.option.Option.is_some o
  let i6 ← lift (core.convert.num.FromU64Bool.from b)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i3, i6 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_usize_try_from]:
    Source: 'common/model-test/src/lib.rs' -/
def c_usize_try_from (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let r ← Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from i1
  match r with
  | core.result.Result.Ok x =>
    let i2 ← lift (UScalar.cast .U64 x)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | core.result.Result.Err _ => ok (alloc.vec.Vec.new Std.U64)

/-- [model_test::c_u32_try_from]:
    Source: 'common/model-test/src/lib.rs' -/
def c_u32_try_from (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← wide i i1
  let r ← U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from i2
  match r with
  | core.result.Result.Ok x =>
    let i3 ← lift (UScalar.cast .U64 x)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | core.result.Result.Err _ => ok (alloc.vec.Vec.new Std.U64)

/-- [model_test::c_contains]:
    Source: 'common/model-test/src/lib.rs' -/
def c_contains (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let lo ← Slice.index_usize a 0#usize
  let hi ← Slice.index_usize a 1#usize
  let x ← Slice.index_usize a 2#usize
  let i ← lift (UScalar.cast .U8 lo)
  let i1 ← lift (UScalar.cast .U8 hi)
  let ri ← core.ops.range.RangeInclusive.new i i1
  let i2 ← lift (UScalar.cast .U8 x)
  let b ←
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU8
      core.cmp.PartialOrdU8 core.cmp.PartialOrdU8 ri i2
  let i3 ← lift (core.convert.num.FromU64Bool.from b)
  let i4 ← lift (UScalar.cast .U16 lo)
  let i5 ← lift (UScalar.cast .U16 hi)
  let ri1 ← core.ops.range.RangeInclusive.new i4 i5
  let i6 ← lift (UScalar.cast .U16 x)
  let b1 ←
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU16
      core.cmp.PartialOrdU16 core.cmp.PartialOrdU16 ri1 i6
  let i7 ← lift (core.convert.num.FromU64Bool.from b1)
  let i8 ← lift (UScalar.cast .U32 lo)
  let i9 ← lift (UScalar.cast .U32 hi)
  let ri2 ← core.ops.range.RangeInclusive.new i8 i9
  let i10 ← lift (UScalar.cast .U32 x)
  let b2 ←
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU32
      core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 ri2 i10
  let i11 ← lift (core.convert.num.FromU64Bool.from b2)
  let i12 ← lift (UScalar.cast .Usize lo)
  let i13 ← lift (UScalar.cast .Usize hi)
  let ri3 ← core.ops.range.RangeInclusive.new i12 i13
  let i14 ← lift (UScalar.cast .Usize x)
  let b3 ←
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ri3 i14
  let i15 ← lift (core.convert.num.FromU64Bool.from b3)
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i3, i7, i11, i15 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_contains_spent::{impl core::ops::function::FnOnce<(u16,), u64> for model_test::c_contains_spent::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_contains_spent.closure.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once
  (c : c_contains_spent.closure) (tupled_args : Std.U16) : Result Std.U64 := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [model_test::c_contains_spent::{impl core::ops::function::FnOnce<(u16,), u64> for model_test::c_contains_spent::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_contains_spent.closure.Insts.CoreOpsFunctionFnOnceTupleU16U64 :
  core.ops.function.FnOnce c_contains_spent.closure Std.U16 Std.U64 := {
  call_once :=
    c_contains_spent.closure.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once
}

/-- [model_test::c_contains_spent]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_contains_spent_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (r : core.ops.range.RangeInclusive Std.U16) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (core.ops.range.RangeInclusive Std.U16) × (alloc.vec.Vec Std.U64))
    ((core.ops.range.RangeInclusive Std.U16) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, out))
  | some _ =>
    let (o1, r1) ←
      core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
        core.iter.range.StepU16 r
    let i ←
      core.option.Option.map_or
        c_contains_spent.closure.Insts.CoreOpsFunctionFnOnceTupleU16U64 o1
        99#u64 ()
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, r1, out1))

/-- [model_test::c_contains_spent]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_contains_spent_loop
  (iter : core.ops.range.Range Std.Usize)
  (r : core.ops.range.RangeInclusive Std.U16) (out : alloc.vec.Vec Std.U64) :
  Result ((core.ops.range.RangeInclusive Std.U16) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, r1, out1) => c_contains_spent_loop.body iter1 r1 out1)
    (iter, r, out)

/-- [model_test::c_contains_spent]:
    Source: 'common/model-test/src/lib.rs' -/
def c_contains_spent (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← i % 4#u64
  let i2 ← lift (UScalar.cast .U16 i1)
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← i3 % 4#u64
  let i5 ← lift (UScalar.cast .U16 i4)
  let r ← core.ops.range.RangeInclusive.new i2 i5
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← lift (UScalar.cast .Usize i6)
  let i8 ← i7 % 6#usize
  let (r1, out) ←
    c_contains_spent_loop { start := 0#usize, «end» := i8 } r
      (alloc.vec.Vec.new Std.U64)
  let i9 ← Slice.index_usize a 3#usize
  let i10 ← i9 % 5#u64
  let i11 ← lift (UScalar.cast .U16 i10)
  let b ←
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU16
      core.cmp.PartialOrdU16 core.cmp.PartialOrdU16 r1 i11
  let i12 ← lift (core.convert.num.FromU64Bool.from b)
  alloc.vec.Vec.push out i12

/-- [model_test::c_range_inclusive]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_range_inclusive_loop0.body
  (iter : core.ops.range.RangeInclusive Std.U16) (out : alloc.vec.Vec Std.U64)
  :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.U16) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (UScalar.cast .U64 j)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_range_inclusive]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_range_inclusive_loop0
  (iter : core.ops.range.RangeInclusive Std.U16) (out : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_range_inclusive_loop0.body iter1 out1)
    (iter, out)

/-- [model_test::c_range_inclusive]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_range_inclusive_loop1.body
  (iter : core.ops.range.RangeInclusive Std.U16) (out : alloc.vec.Vec Std.U64)
  :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.U16) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (UScalar.cast .U64 j)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_range_inclusive]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_range_inclusive_loop1
  (iter : core.ops.range.RangeInclusive Std.U16) (out : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_range_inclusive_loop1.body iter1 out1)
    (iter, out)

/-- [model_test::c_range_inclusive]:
    Source: 'common/model-test/src/lib.rs' -/
def c_range_inclusive
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U16 i)
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← lift (UScalar.cast .U16 i2)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.cast .U16 i4)
  let i6 ← i5 % 4#u16
  let i7 ← lift (core.num.U16.saturating_add i3 i6)
  let iter ← core.ops.range.RangeInclusive.new i1 i7
  let out ← c_range_inclusive_loop0 iter (alloc.vec.Vec.new Std.U64)
  let i8 ← Slice.index_usize a 2#usize
  let i9 ← i8 % 5#u64
  let i10 ← lift (UScalar.cast .U16 i9)
  let iter1 ← core.ops.range.RangeInclusive.new 1#u16 i10
  c_range_inclusive_loop1 iter1 out

/-- [model_test::c_ranges]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_ranges_loop0.body
  (iter : core.ops.range.Range Std.U8) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U8) × (alloc.vec.Vec Std.U64))
    (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU8 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (UScalar.cast .U64 j)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_ranges]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_ranges_loop0
  (iter : core.ops.range.Range Std.U8) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_ranges_loop0.body iter1 out1)
    (iter, out)

/-- [model_test::c_ranges]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_ranges_loop1.body
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (UScalar.cast .U64 j)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_ranges]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_ranges_loop1
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_ranges_loop1.body iter1 out1)
    (iter, out)

/-- [model_test::c_ranges]:
    Source: 'common/model-test/src/lib.rs' -/
def c_ranges (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U8 i2)
  let out ←
    c_ranges_loop0 { start := i1, «end» := i3 } (alloc.vec.Vec.new Std.U64)
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← i4 % 9#u64
  let i6 ← lift (UScalar.cast .U16 i5)
  let i7 ← Slice.index_usize a 3#usize
  let i8 ← i7 % 9#u64
  let i9 ← lift (UScalar.cast .U16 i8)
  c_ranges_loop1 { start := i6, «end» := i9 } out

/-- [model_test::c_slice_all::{impl core::ops::function::FnMut<(&'_ u64,), bool> for model_test::c_slice_all::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_slice_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_slice_all.closure) (tupled_args : Std.U64) :
  Result (Bool × c_slice_all.closure)
  := do
  let i ← tupled_args + 1#u64
  ok (i != c, c)

/-- [model_test::c_slice_all::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_slice_all::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_slice_all.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_slice_all.closure) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_slice_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [model_test::c_slice_all::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_slice_all::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_slice_all.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_slice_all.closure Std.U64 Bool := {
  call_once :=
    c_slice_all.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [model_test::c_slice_all::{impl core::ops::function::FnMut<(&'_ u64,), bool> for model_test::c_slice_all::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_slice_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_slice_all.closure Std.U64 Bool := {
  FnOnceInst :=
    c_slice_all.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_slice_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [model_test::c_slice_all]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_slice_all_loop.body
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [model_test::c_slice_all]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_slice_all_loop
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_slice_all_loop.body iter1 out1)
    (iter, out)

/-- [model_test::c_slice_all]:
    Source: 'common/model-test/src/lib.rs' -/
def c_slice_all (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 0#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let it ← core.slice.Slice.iter s
  let (b, it1) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
      c_slice_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool it y
  let i ← lift (core.convert.num.FromU64Bool.from b)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.U64
      1#usize))
  let ret := alloc.slice.Slice.into_vec y1
  c_slice_all_loop it1 ret

/-- [model_test::c_slice_any::{impl core::ops::function::FnMut<(&'_ u64,), bool> for model_test::c_slice_any::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_slice_any.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_slice_any.closure) (tupled_args : Std.U64) :
  Result (Bool × c_slice_any.closure)
  := do
  let i ← tupled_args + 1#u64
  ok (decide (i = c), c)

/-- [model_test::c_slice_any::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_slice_any::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_slice_any.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_slice_any.closure) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_slice_any.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [model_test::c_slice_any::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_slice_any::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_slice_any.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_slice_any.closure Std.U64 Bool := {
  call_once :=
    c_slice_any.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [model_test::c_slice_any::{impl core::ops::function::FnMut<(&'_ u64,), bool> for model_test::c_slice_any::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_slice_any.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_slice_any.closure Std.U64 Bool := {
  FnOnceInst :=
    c_slice_any.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_slice_any.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [model_test::c_slice_any]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_slice_any_loop.body
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [model_test::c_slice_any]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_slice_any_loop
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_slice_any_loop.body iter1 out1)
    (iter, out)

/-- [model_test::c_slice_any]:
    Source: 'common/model-test/src/lib.rs' -/
def c_slice_any (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 0#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let it ← core.slice.Slice.iter s
  let (b, it1) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      c_slice_any.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool it y
  let i ← lift (core.convert.num.FromU64Bool.from b)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.U64
      1#usize))
  let ret := alloc.slice.Slice.into_vec y1
  c_slice_any_loop it1 ret

/-- [model_test::c_range_any::{impl core::ops::function::FnMut<(usize,), bool> for model_test::c_range_any::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_range_any.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
  (c : c_range_any.closure) (tupled_args : Std.Usize) :
  Result (Bool × c_range_any.closure)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) c { «end» := tupled_args }
  let i ← Slice.index_usize c tupled_args
  let b ← core.slice.Slice.contains core.cmp.PartialEqU64 s i
  ok (b, c)

/-- [model_test::c_range_any::{impl core::ops::function::FnOnce<(usize,), bool> for model_test::c_range_any::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_range_any.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
  (c : c_range_any.closure) (i : Std.Usize) : Result Bool := do
  let (b, _) ←
    c_range_any.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut c i
  ok b

/-- Trait implementation: [model_test::c_range_any::{impl core::ops::function::FnOnce<(usize,), bool> for model_test::c_range_any::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_range_any.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool :
  core.ops.function.FnOnce c_range_any.closure Std.Usize Bool := {
  call_once :=
    c_range_any.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
}

/-- Trait implementation: [model_test::c_range_any::{impl core::ops::function::FnMut<(usize,), bool> for model_test::c_range_any::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_range_any.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool :
  core.ops.function.FnMut c_range_any.closure Std.Usize Bool := {
  FnOnceInst := c_range_any.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool
  call_mut :=
    c_range_any.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
}

/-- [model_test::c_range_any]:
    Source: 'common/model-test/src/lib.rs' -/
def c_range_any (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let k ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i := Slice.len k
  let (b, _) ←
    core.iter.traits.iterator.Iterator.any.default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      c_range_any.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
      { start := 1#usize, «end» := i } k
  let i1 ← lift (core.convert.num.FromU64Bool.from b)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_windows_all::{impl core::ops::function::FnMut<(&'_ [u64],), bool> for model_test::c_windows_all::{closure}}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_windows_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU64Bool.call_mut
  (c : c_windows_all.closure) (tupled_args : Slice Std.U64) :
  Result (Bool × c_windows_all.closure)
  := do
  let i ← Slice.index_usize tupled_args 0#usize
  let i1 ← Slice.index_usize tupled_args 1#usize
  ok (decide (i < i1), c)

/-- [model_test::c_windows_all::{impl core::ops::function::FnOnce<(&'_ [u64],), bool> for model_test::c_windows_all::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_windows_all.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU64Bool.call_once
  (c : c_windows_all.closure) (s : Slice Std.U64) : Result Bool := do
  let (b, _) ←
    c_windows_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU64Bool.call_mut
      c s
  ok b

/-- Trait implementation: [model_test::c_windows_all::{impl core::ops::function::FnOnce<(&'_ [u64],), bool> for model_test::c_windows_all::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_windows_all.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU64Bool :
  core.ops.function.FnOnce c_windows_all.closure (Slice Std.U64) Bool := {
  call_once :=
    c_windows_all.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU64Bool.call_once
}

/-- Trait implementation: [model_test::c_windows_all::{impl core::ops::function::FnMut<(&'_ [u64],), bool> for model_test::c_windows_all::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_windows_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU64Bool :
  core.ops.function.FnMut c_windows_all.closure (Slice Std.U64) Bool := {
  FnOnceInst :=
    c_windows_all.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU64Bool
  call_mut :=
    c_windows_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU64Bool.call_mut
}

/-- [model_test::c_windows_all]:
    Source: 'common/model-test/src/lib.rs' -/
def c_windows_all (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let w ← core.slice.Slice.windows s 2#usize
  let (b, _) ←
    core.iter.traits.iterator.Iterator.all.default
      (core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice
      Std.U64)
      c_windows_all.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU64Bool w
      ()
  let i ← lift (core.convert.num.FromU64Bool.from b)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_windows]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_windows_loop.body
  (iter : core.slice.iter.Windows Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Windows Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
      iter
  match o with
  | none => ok (done out)
  | some w =>
    let i := Slice.len w
    let i1 ← lift (UScalar.cast .U64 i)
    let out1 ← alloc.vec.Vec.push out i1
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out1 w
    ok (cont (iter1, out2))

/-- [model_test::c_windows]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_windows_loop
  (iter : core.slice.iter.Windows Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_windows_loop.body iter1 out1)
    (iter, out)

/-- [model_test::c_windows]:
    Source: 'common/model-test/src/lib.rs' -/
def c_windows (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 5#usize
  let iter ← core.slice.Slice.windows s i2
  c_windows_loop iter (alloc.vec.Vec.new Std.U64)

/-- [model_test::c_chunks]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_chunks_loop.body
  (iter : core.slice.iter.Chunks Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Chunks Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
      iter
  match o with
  | none => ok (done out)
  | some w =>
    let i := Slice.len w
    let i1 ← lift (UScalar.cast .U64 i)
    let out1 ← alloc.vec.Vec.push out i1
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out1 w
    ok (cont (iter1, out2))

/-- [model_test::c_chunks]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_chunks_loop
  (iter : core.slice.iter.Chunks Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_chunks_loop.body iter1 out1)
    (iter, out)

/-- [model_test::c_chunks]:
    Source: 'common/model-test/src/lib.rs' -/
def c_chunks (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 5#usize
  let iter ← core.slice.Slice.chunks s i2
  c_chunks_loop iter (alloc.vec.Vec.new Std.U64)

/-- [model_test::c_chunks_large]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_chunks_large_loop0.body
  (iter : core.slice.iter.Chunks Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Chunks Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
      iter
  match o with
  | none => ok (done out)
  | some w =>
    let i := Slice.len w
    let i1 ← lift (UScalar.cast .U64 i)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [model_test::c_chunks_large]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_chunks_large_loop0
  (iter : core.slice.iter.Chunks Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_chunks_large_loop0.body iter1 out1)
    (iter, out)

/-- [model_test::c_chunks_large]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_chunks_large_loop1.body
  (iter : core.slice.iter.Windows Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Windows Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
      iter
  match o with
  | none => ok (done out)
  | some w =>
    let i := Slice.len w
    let i1 ← lift (UScalar.cast .U64 i)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [model_test::c_chunks_large]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_chunks_large_loop1
  (iter : core.slice.iter.Windows Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_chunks_large_loop1.body iter1 out1)
    (iter, out)

/-- [model_test::c_chunks_large]:
    Source: 'common/model-test/src/lib.rs' -/
def c_chunks_large (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let iter ← core.slice.Slice.chunks s i1
  let out ← c_chunks_large_loop0 iter (alloc.vec.Vec.new Std.U64)
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let iter1 ← core.slice.Slice.windows s1 i3
  c_chunks_large_loop1 iter1 out

/-- [model_test::c_chunks_map_collect::{impl core::ops::function::FnMut<(&'_ [u8],), u16> for model_test::c_chunks_map_collect::{closure}}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16.call_mut
  (c : c_chunks_map_collect.closure) (tupled_args : Slice Std.U8) :
  Result (Std.U16 × c_chunks_map_collect.closure)
  := do
  let i ← Slice.index_usize tupled_args 0#usize
  let i1 ← Slice.index_usize tupled_args 1#usize
  let i2 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i, i1 ]))
  let i3 ← i2 % 512#u16
  ok (i3, c)

/-- [model_test::c_chunks_map_collect::{impl core::ops::function::FnOnce<(&'_ [u8],), u16> for model_test::c_chunks_map_collect::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8U16.call_once
  (c : c_chunks_map_collect.closure) (s : Slice Std.U8) : Result Std.U16 := do
  let (i, _) ←
    c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16.call_mut
      c s
  ok i

/-- Trait implementation: [model_test::c_chunks_map_collect::{impl core::ops::function::FnOnce<(&'_ [u8],), u16> for model_test::c_chunks_map_collect::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8U16
  : core.ops.function.FnOnce c_chunks_map_collect.closure (Slice Std.U8)
  Std.U16 := {
  call_once :=
    c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8U16.call_once
}

/-- Trait implementation: [model_test::c_chunks_map_collect::{impl core::ops::function::FnMut<(&'_ [u8],), u16> for model_test::c_chunks_map_collect::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16
  : core.ops.function.FnMut c_chunks_map_collect.closure (Slice Std.U8) Std.U16
  := {
  FnOnceInst :=
    c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8U16
  call_mut :=
    c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16.call_mut
}

/-- [model_test::c_chunks_map_collect]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_chunks_map_collect_loop.body
  (iter : alloc.vec.into_iter.IntoIter Std.U16) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter Std.U16) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← lift (UScalar.cast .U64 x)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_chunks_map_collect]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_chunks_map_collect_loop
  (iter : alloc.vec.into_iter.IntoIter Std.U16) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_chunks_map_collect_loop.body iter1 out1)
    (iter, out)

/-- [model_test::c_chunks_map_collect]:
    Source: 'common/model-test/src/lib.rs' -/
def c_chunks_map_collect
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let b ← bytes a
  let s := alloc.vec.Vec.deref b
  let c ← core.slice.Slice.chunks s 2#usize
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice
      Std.U8)
      c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16
      c ()
  let w ←
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice
      Std.U8)
      c_chunks_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16)
      (core.iter.traits.collect.FromIteratorVec Std.U16) m
  let iter ← alloc.vec.IntoIteratorVec.into_iter w
  c_chunks_map_collect_loop iter (alloc.vec.Vec.new Std.U64)

/-- [model_test::c_chunks_exact::{impl core::ops::function::FnMut<(&'_ [u8],), u16> for model_test::c_chunks_exact::{closure}}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_chunks_exact.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16.call_mut
  (c : c_chunks_exact.closure) (tupled_args : Slice Std.U8) :
  Result (Std.U16 × c_chunks_exact.closure)
  := do
  let i ← Slice.index_usize tupled_args 0#usize
  let i1 ← Slice.index_usize tupled_args 1#usize
  let i2 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i, i1 ]))
  ok (i2, c)

/-- [model_test::c_chunks_exact::{impl core::ops::function::FnOnce<(&'_ [u8],), u16> for model_test::c_chunks_exact::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_chunks_exact.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8U16.call_once
  (c : c_chunks_exact.closure) (s : Slice Std.U8) : Result Std.U16 := do
  let (i, _) ←
    c_chunks_exact.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16.call_mut
      c s
  ok i

/-- Trait implementation: [model_test::c_chunks_exact::{impl core::ops::function::FnOnce<(&'_ [u8],), u16> for model_test::c_chunks_exact::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_chunks_exact.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8U16 :
  core.ops.function.FnOnce c_chunks_exact.closure (Slice Std.U8) Std.U16 := {
  call_once :=
    c_chunks_exact.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8U16.call_once
}

/-- Trait implementation: [model_test::c_chunks_exact::{impl core::ops::function::FnMut<(&'_ [u8],), u16> for model_test::c_chunks_exact::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_chunks_exact.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16 :
  core.ops.function.FnMut c_chunks_exact.closure (Slice Std.U8) Std.U16 := {
  FnOnceInst :=
    c_chunks_exact.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8U16
  call_mut :=
    c_chunks_exact.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16.call_mut
}

/-- [model_test::c_chunks_exact]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_chunks_exact_loop0.body
  (iter : core.slice.iter.Iter Std.U16) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U16) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← lift (UScalar.cast .U64 x)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_chunks_exact]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_chunks_exact_loop0
  (iter : core.slice.iter.Iter Std.U16) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_chunks_exact_loop0.body iter1 out1)
    (iter, out)

/-- [model_test::c_chunks_exact]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_chunks_exact_loop1.body
  (iter : core.slice.iter.ChunksExact Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.ChunksExact Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← core.slice.iter.IteratorChunksExact.next iter
  match o with
  | none => ok (done out)
  | some w =>
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out w
    ok (cont (iter1, out1))

/-- [model_test::c_chunks_exact]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_chunks_exact_loop1
  (iter : core.slice.iter.ChunksExact Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_chunks_exact_loop1.body iter1 out1)
    (iter, out)

/-- [model_test::c_chunks_exact]:
    Source: 'common/model-test/src/lib.rs' -/
def c_chunks_exact (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let b ← bytes a
  let s := alloc.vec.Vec.deref b
  let ce ← core.slice.Slice.chunks_exact s 2#usize
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorChunksExact Std.U8)
      c_chunks_exact.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16 ce
      ()
  let w ←
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorChunksExact Std.U8)
      c_chunks_exact.closure.Insts.CoreOpsFunctionFnMutTupleSharedSliceU8U16)
      (core.iter.traits.collect.FromIteratorVec Std.U16) m
  let s1 := alloc.vec.Vec.deref w
  let iter ← core.slice.Slice.iter s1
  let out ← c_chunks_exact_loop0 iter (alloc.vec.Vec.new Std.U64)
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 4#usize
  let iter1 ← core.slice.Slice.chunks_exact s2 i2
  c_chunks_exact_loop1 iter1 out

/-- [model_test::c_zip_enumerate]:
    Source: 'common/model-test/src/lib.rs' -/
def c_zip_enumerate (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 4#usize }
  let y ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let out ← zip_places (alloc.vec.Vec.new Std.U64) x y
  zip_chunks out x y

/-- [model_test::c_position::{impl core::ops::function::FnMut<(&'_ u64,), bool> for model_test::c_position::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_position.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
  (c : c_position.closure) (tupled_args : Std.U64) :
  Result (Bool × c_position.closure)
  := do
  ok (decide (tupled_args = c), c)

/-- [model_test::c_position::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_position::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_position.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_position.closure) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_position.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut c
      i
  ok b

/-- Trait implementation: [model_test::c_position::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_position::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_position.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_position.closure Std.U64 Bool := {
  call_once :=
    c_position.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- Trait implementation: [model_test::c_position::{impl core::ops::function::FnMut<(&'_ u64,), bool> for model_test::c_position::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_position.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool :
  core.ops.function.FnMut c_position.closure Std.U64 Bool := {
  FnOnceInst :=
    c_position.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool
  call_mut :=
    c_position.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool.call_mut
}

/-- [model_test::c_position]:
    Source: 'common/model-test/src/lib.rs' -/
def c_position (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 0#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← core.slice.Slice.iter s
  let (o, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      c_position.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool i y
  let o1 ← size o
  opt o1

/-- [model_test::c_filter_map_collect::{impl core::ops::function::FnMut<(&'_ u64,), u64> for model_test::c_filter_map_collect::{closure#1}}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64U64.call_mut
  (c : c_filter_map_collect.closure_1) (tupled_args : Std.U64) :
  Result (Std.U64 × c_filter_map_collect.closure_1)
  := do
  let i ← tupled_args + 1#u64
  ok (i, c)

/-- [model_test::c_filter_map_collect::{impl core::ops::function::FnOnce<(&'_ u64,), u64> for model_test::c_filter_map_collect::{closure#1}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64.call_once
  (c : c_filter_map_collect.closure_1) (i : Std.U64) : Result Std.U64 := do
  let (i1, _) ←
    c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64U64.call_mut
      c i
  ok i1

/-- Trait implementation: [model_test::c_filter_map_collect::{impl core::ops::function::FnOnce<(&'_ u64,), u64> for model_test::c_filter_map_collect::{closure#1}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64
  : core.ops.function.FnOnce c_filter_map_collect.closure_1 Std.U64 Std.U64
  := {
  call_once :=
    c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64.call_once
}

/-- Trait implementation: [model_test::c_filter_map_collect::{impl core::ops::function::FnMut<(&'_ u64,), u64> for model_test::c_filter_map_collect::{closure#1}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64U64
  : core.ops.function.FnMut c_filter_map_collect.closure_1 Std.U64 Std.U64 := {
  FnOnceInst :=
    c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64
  call_mut :=
    c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64U64.call_mut
}

/-- [model_test::c_filter_map_collect::{impl core::ops::function::FnMut<(&'_ &'_ u64,), bool> for model_test::c_filter_map_collect::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_filter_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
  (c : c_filter_map_collect.closure) (tupled_args : Std.U64) :
  Result (Bool × c_filter_map_collect.closure)
  := do
  ok (tupled_args != c, c)

/-- [model_test::c_filter_map_collect::{impl core::ops::function::FnOnce<(&'_ &'_ u64,), bool> for model_test::c_filter_map_collect::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_filter_map_collect.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool.call_once
  (c : c_filter_map_collect.closure) (i : Std.U64) : Result Bool := do
  let (b, _) ←
    c_filter_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
      c i
  ok b

/-- Trait implementation: [model_test::c_filter_map_collect::{impl core::ops::function::FnOnce<(&'_ &'_ u64,), bool> for model_test::c_filter_map_collect::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_filter_map_collect.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool
  : core.ops.function.FnOnce c_filter_map_collect.closure Std.U64 Bool := {
  call_once :=
    c_filter_map_collect.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool.call_once
}

/-- Trait implementation: [model_test::c_filter_map_collect::{impl core::ops::function::FnMut<(&'_ &'_ u64,), bool> for model_test::c_filter_map_collect::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_filter_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool
  : core.ops.function.FnMut c_filter_map_collect.closure Std.U64 Bool := {
  FnOnceInst :=
    c_filter_map_collect.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU64Bool
  call_mut :=
    c_filter_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool.call_mut
}

/-- [model_test::c_filter_map_collect]:
    Source: 'common/model-test/src/lib.rs' -/
def c_filter_map_collect
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 0#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← core.slice.Slice.iter s
  let f ←
    core.iter.traits.iterator.Iterator.filter.default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      c_filter_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool
      i y
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      c_filter_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool)
      c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64U64
      f ()
  core.iter.traits.iterator.Iterator.collect.default
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter Std.U64)
    c_filter_map_collect.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU64Bool)
    c_filter_map_collect.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedU64U64)
    (core.iter.traits.collect.FromIteratorVec Std.U64) m

/-- [model_test::c_array_into_iter]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_array_into_iter_loop0.body
  (iter : core.array.iter.IntoIter Std.U64 3#usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.array.iter.IntoIter Std.U64 3#usize) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [model_test::c_array_into_iter]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_array_into_iter_loop0
  (iter : core.array.iter.IntoIter Std.U64 3#usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_array_into_iter_loop0.body iter1 out1)
    (iter, out)

/-- [model_test::c_array_into_iter]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_array_into_iter_loop1.body
  (iter : core.array.iter.IntoIter (Slice Std.U64) 2#usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.array.iter.IntoIter (Slice Std.U64) 2#usize) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iter
  match o with
  | none => ok (done out)
  | some s =>
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (cont (iter1, out1))

/-- [model_test::c_array_into_iter]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_array_into_iter_loop1
  (iter : core.array.iter.IntoIter (Slice Std.U64) 2#usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_array_into_iter_loop1.body iter1 out1)
    (iter, out)

/-- [model_test::c_array_into_iter]:
    Source: 'common/model-test/src/lib.rs' -/
def c_array_into_iter
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← Slice.index_usize a 2#usize
  let iter ←
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 3#usize [ i, i1, i2 ])
  let out ← c_array_into_iter_loop0 iter (alloc.vec.Vec.new Std.U64)
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 1#usize }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let iter1 ←
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 2#usize [ s, s1 ])
  c_array_into_iter_loop1 iter1 out

/-- [model_test::c_split_first_chunk]:
    Source: 'common/model-test/src/lib.rs' -/
def c_split_first_chunk
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let o ← core.slice.Slice.split_first_chunk 3#usize s
  let out ←
    match o with
    | none => ok (alloc.vec.Vec.new Std.U64)
    | some p =>
      do
      let (h, r) := p
      let s1 ← lift (Array.to_slice h)
      let out1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 (alloc.vec.Vec.new
          Std.U64) s1
      let out2 ← alloc.vec.Vec.push out1 77#u64
      alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out2 r
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let o1 ← core.slice.Slice.split_first_chunk 0#usize s1
  match o1 with
  | none => ok out
  | some p =>
    let (h, r) := p
    let s2 ← lift (Array.to_slice h)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s2
    let i := Slice.len r
    let i1 ← lift (UScalar.cast .U64 i)
    alloc.vec.Vec.push out1 i1

/-- [model_test::c_as_chunks]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_as_chunks_loop.body
  (iter : core.slice.iter.Iter (Array Std.U64 3#usize))
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.slice.iter.Iter (Array Std.U64 3#usize)) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done out)
  | some p =>
    let s ← lift (Array.to_slice p)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (cont (iter1, out1))

/-- [model_test::c_as_chunks]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_as_chunks_loop
  (iter : core.slice.iter.Iter (Array Std.U64 3#usize))
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_as_chunks_loop.body iter1 out1)
    (iter, out)

/-- [model_test::c_as_chunks]:
    Source: 'common/model-test/src/lib.rs' -/
def c_as_chunks (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let (x, r) ← core.slice.Slice.as_chunks 3#usize s
  let i := Slice.len x
  let i1 ← lift (UScalar.cast .U64 i)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U64
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter x
  let out ← c_as_chunks_loop iter ret
  let out1 ← alloc.vec.Vec.push out 77#u64
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out1 r
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← i3 % 4#usize
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
      3#usize)) x i4
  match o with
  | none => ok out2
  | some p => let i5 ← Array.index_usize p 2#usize
              alloc.vec.Vec.push out2 i5

/-- [model_test::c_as_flattened]:
    Source: 'common/model-test/src/lib.rs' -/
def c_as_flattened (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let (x, _) ← core.slice.Slice.as_chunks 2#usize s
  let s1 ← core.slice.SliceArray.as_flattened x
  alloc.slice.Slice.to_vec core.clone.CloneU64 s1

/-- [model_test::c_first_last::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_first_last::{closure#2}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_first_last.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_first_last.closure_2) (tupled_args : Std.U64) : Result Bool := do
  ok (tupled_args >= 1#u64)

/-- Trait implementation: [model_test::c_first_last::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_first_last::{closure#2}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_first_last.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_first_last.closure_2 Std.U64 Bool := {
  call_once :=
    c_first_last.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- [model_test::c_first_last::{impl core::ops::function::FnOnce<(&'_ u64,), u64> for model_test::c_first_last::{closure#1}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_first_last.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64.call_once
  (c : c_first_last.closure_1) (tupled_args : Std.U64) : Result Std.U64 := do
  ok tupled_args

/-- Trait implementation: [model_test::c_first_last::{impl core::ops::function::FnOnce<(&'_ u64,), u64> for model_test::c_first_last::{closure#1}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_first_last.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64 :
  core.ops.function.FnOnce c_first_last.closure_1 Std.U64 Std.U64 := {
  call_once :=
    c_first_last.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64.call_once
}

/-- [model_test::c_first_last::{impl core::ops::function::FnOnce<(&'_ u64,), u64> for model_test::c_first_last::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_first_last.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64.call_once
  (c : c_first_last.closure) (tupled_args : Std.U64) : Result Std.U64 := do
  ok tupled_args

/-- Trait implementation: [model_test::c_first_last::{impl core::ops::function::FnOnce<(&'_ u64,), u64> for model_test::c_first_last::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_first_last.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64 :
  core.ops.function.FnOnce c_first_last.closure Std.U64 Std.U64 := {
  call_once :=
    c_first_last.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64.call_once
}

/-- [model_test::c_first_last]:
    Source: 'common/model-test/src/lib.rs' -/
def c_first_last (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let o ← core.slice.Slice.first s
  let i ←
    core.option.Option.map_or
      c_first_last.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64 o
      99#u64 ()
  let o1 ← core.slice.Slice.last s
  let i1 ←
    core.option.Option.map_or
      c_first_last.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64U64 o1
      99#u64 ()
  let o2 ← core.slice.Slice.first s
  let b ←
    core.option.Option.is_some_and
      c_first_last.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool o2
      ()
  let i2 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ← core.slice.Slice.is_empty s
  let i3 ← lift (core.convert.num.FromU64Bool.from b1)
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i, i1, i2, i3 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_split]:
    Source: 'common/model-test/src/lib.rs' -/
def c_split (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let o ← core.slice.Slice.split_at_checked s i1
  let out ←
    match o with
    | none => ok (alloc.vec.Vec.new Std.U64)
    | some p =>
      do
      let (x, y) := p
      let out1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 (alloc.vec.Vec.new
          Std.U64) y
      let out2 ← alloc.vec.Vec.push out1 77#u64
      alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out2 x
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let o1 ← core.slice.Slice.split_first s1
  match o1 with
  | none => ok out
  | some p =>
    let (x, y) := p
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out y
    alloc.vec.Vec.push out1 x

/-- [model_test::c_split_at_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def c_split_at_mut (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Std.U64)
      v ()
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 6#usize
  let ((x, y), split_at_mut_back) ← core.slice.Slice.split_at_mut s1 i2
  let x1 ← Slice.update x 0#usize 5#u64
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (UScalar.cast .Usize i3)
  let i5 ← i4 % 3#usize
  let y1 ← Slice.update y i5 6#u64
  let s2 := split_at_mut_back (x1, y1)
  ok (index_mut_back s2)

/-- [model_test::c_slice_index]:
    Source: 'common/model-test/src/lib.rs' -/
def c_slice_index (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 8#usize
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (UScalar.cast .Usize i3)
  let j ← i4 % 8#usize
  let i5 ← Slice.index_usize a 2#usize
  let i6 ← i5 % 4#u64
  match i6 with
  | 0#uscalar =>
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s { start := i2, «end» := j }
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 (alloc.vec.Vec.new
      Std.U64) s1
  | 1#uscalar =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s
        { start := i2 }
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 (alloc.vec.Vec.new
      Std.U64) s1
  | 2#uscalar =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s { «end» := j }
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 (alloc.vec.Vec.new
      Std.U64) s1
  | _ =>
    let i7 ← Slice.index_usize s i2
    alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i7

/-- [model_test::c_array_index_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def c_array_index_mut
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x := Array.repeat 8#usize 1#u64
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 10#usize
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (UScalar.cast .Usize i3)
  let j ← i4 % 10#usize
  let i5 ← Slice.index_usize a 2#usize
  let i6 ← i5 % 4#u64
  let x1 ←
    match i6 with
    | 0#uscalar =>
      do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) x
          { start := i2, «end» := j }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
          { start := 4#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      ok (index_mut_back s2)
    | 1#uscalar =>
      do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) x
          { start := i2 }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
          { start := 4#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      ok (index_mut_back s2)
    | 2#uscalar =>
      do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) x
          { «end» := j }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
          { start := 4#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      ok (index_mut_back s2)
    | _ => do
           let i7 ← Slice.index_usize a 3#usize
           Array.update x i2 i7
  let s ← lift (Array.to_slice x1)
  alloc.slice.Slice.to_vec core.clone.CloneU64 s

/-- [model_test::c_try_into_array]:
    Source: 'common/model-test/src/lib.rs' -/
def c_try_into_array (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let b ← lift (core.num.U64.to_le_bytes i)
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← i2 % 3#usize
  let i4 ← i3 + 3#usize
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b { «end» := i4 }
  let r ←
    core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s
  let y ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
  let i5 ← lift (core.num.U32.from_le_bytes y)
  let i6 ← lift (UScalar.cast .U64 i5)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_try_from_slice]:
    Source: 'common/model-test/src/lib.rs' -/
def c_try_from_slice (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let b ← bytes a
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) b ()
  let r ← core.array.TryFromSharedArraySlice.try_from 3#usize s
  match r with
  | core.result.Result.Ok x =>
    let i ← Array.index_usize x 2#usize
    let i1 ← lift (UScalar.cast .U64 i)
    alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i1
  | core.result.Result.Err _ => ok (alloc.vec.Vec.new Std.U64)

/-- [model_test::c_iter_mut]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_iter_mut_loop.body
  (a : Slice Std.U64) (iter : core.slice.iter.IterMut Std.U64)
  (back : core.slice.iter.IterMut Std.U64 → core.slice.iter.IterMut Std.U64) :
  Result (ControlFlow ((core.slice.iter.IterMut Std.U64) ×
    (core.slice.iter.IterMut Std.U64 → core.slice.iter.IterMut Std.U64))
    (core.slice.iter.IterMut Std.U64))
  := do
  let (o, iter1, next_back) ← core.slice.iter.IteratorIterMut.next iter
  match o with
  | none => ok (done (let im := next_back iter1 none
                      back im))
  | some p =>
    let i ← Slice.index_usize a 3#usize
    let p1 ← p + i
    ok (cont (iter1, fun im => let im1 := next_back im (some p1)
                               back im1))

/-- [model_test::c_iter_mut]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_iter_mut_loop
  (iter : core.slice.iter.IterMut Std.U64)
  (back : core.slice.iter.IterMut Std.U64 → core.slice.iter.IterMut Std.U64)
  (a : Slice Std.U64) :
  Result (core.slice.iter.IterMut Std.U64)
  := do
  loop
    (fun (iter1, back1) => c_iter_mut_loop.body a iter1 back1)
    (iter, back)

/-- [model_test::c_iter_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def c_iter_mut (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← Slice.index_usize a 2#usize
  let (s, to_slice_mut_back) ←
    lift (Array.to_slice_mut (Array.make 3#usize [ i, i1, i2 ]))
  let (iter, iter_mut_back) ← core.slice.Slice.iter_mut s
  let back ← c_iter_mut_loop iter (fun im => im) a
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s3 ← flip s2
  let v1 := deref_mut_back s3
  let s4 := iter_mut_back back
  let x := to_slice_mut_back s4
  let s5 ← lift (Array.to_slice x)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 s5

/-- [model_test::c_from_fn::{closure#1}::{impl core::ops::function::FnMut<(usize,), u64> for model_test::c_from_fn::{closure#1}::{closure}<'_0, '_1>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_from_fn.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  (c : c_from_fn.closure_1.closure) (tupled_args : Std.Usize) :
  Result (Std.U64 × c_from_fn.closure_1.closure)
  := do
  let (s, i) := c
  let i1 ← 2#usize * i
  let i2 ← i1 + tupled_args
  let i3 ← Slice.index_usize s i2
  ok (i3, c)

/-- [model_test::c_from_fn::{closure#1}::{impl core::ops::function::FnOnce<(usize,), u64> for model_test::c_from_fn::{closure#1}::{closure}<'_0, '_1>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_from_fn.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
  (c : c_from_fn.closure_1.closure) (i : Std.Usize) : Result Std.U64 := do
  let (i1, _) ←
    c_from_fn.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      c i
  ok i1

/-- Trait implementation: [model_test::c_from_fn::{closure#1}::{impl core::ops::function::FnOnce<(usize,), u64> for model_test::c_from_fn::{closure#1}::{closure}<'_0, '_1>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 :
  core.ops.function.FnOnce c_from_fn.closure_1.closure Std.Usize Std.U64 := {
  call_once :=
    c_from_fn.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
}

/-- Trait implementation: [model_test::c_from_fn::{closure#1}::{impl core::ops::function::FnMut<(usize,), u64> for model_test::c_from_fn::{closure#1}::{closure}<'_0, '_1>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 :
  core.ops.function.FnMut c_from_fn.closure_1.closure Std.Usize Std.U64 := {
  FnOnceInst :=
    c_from_fn.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64
  call_mut :=
    c_from_fn.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
}

/-- [model_test::c_from_fn::{impl core::ops::function::FnMut<(usize,), [u64; 2usize]> for model_test::c_from_fn::{closure#1}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_from_fn.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU642.call_mut
  (c : c_from_fn.closure_1) (tupled_args : Std.Usize) :
  Result ((Array Std.U64 2#usize) × c_from_fn.closure_1)
  := do
  let a ←
    core.array.from_fn 2#usize
      c_from_fn.closure_1.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 (c,
      tupled_args)
  ok (a, c)

/-- [model_test::c_from_fn::{impl core::ops::function::FnOnce<(usize,), [u64; 2usize]> for model_test::c_from_fn::{closure#1}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_from_fn.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU642.call_once
  (c : c_from_fn.closure_1) (i : Std.Usize) :
  Result (Array Std.U64 2#usize)
  := do
  let (a, _) ←
    c_from_fn.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU642.call_mut
      c i
  ok a

/-- Trait implementation: [model_test::c_from_fn::{impl core::ops::function::FnOnce<(usize,), [u64; 2usize]> for model_test::c_from_fn::{closure#1}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU642 :
  core.ops.function.FnOnce c_from_fn.closure_1 Std.Usize (Array Std.U64
  2#usize) := {
  call_once :=
    c_from_fn.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU642.call_once
}

/-- Trait implementation: [model_test::c_from_fn::{impl core::ops::function::FnMut<(usize,), [u64; 2usize]> for model_test::c_from_fn::{closure#1}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU642 :
  core.ops.function.FnMut c_from_fn.closure_1 Std.Usize (Array Std.U64 2#usize)
  := {
  FnOnceInst :=
    c_from_fn.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU642
  call_mut :=
    c_from_fn.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU642.call_mut
}

/-- [model_test::c_from_fn::{impl core::ops::function::FnMut<(usize,), u64> for model_test::c_from_fn::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_from_fn.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  (c : c_from_fn.closure) (tupled_args : Std.Usize) :
  Result (Std.U64 × c_from_fn.closure)
  := do
  let i ← Slice.index_usize c tupled_args
  let i1 ← lift (UScalar.cast .U64 tupled_args)
  let i2 ← i + i1
  ok (i2, c)

/-- [model_test::c_from_fn::{impl core::ops::function::FnOnce<(usize,), u64> for model_test::c_from_fn::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_from_fn.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
  (c : c_from_fn.closure) (i : Std.Usize) : Result Std.U64 := do
  let (i1, _) ←
    c_from_fn.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut c i
  ok i1

/-- Trait implementation: [model_test::c_from_fn::{impl core::ops::function::FnOnce<(usize,), u64> for model_test::c_from_fn::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 :
  core.ops.function.FnOnce c_from_fn.closure Std.Usize Std.U64 := {
  call_once :=
    c_from_fn.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
}

/-- Trait implementation: [model_test::c_from_fn::{impl core::ops::function::FnMut<(usize,), u64> for model_test::c_from_fn::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 :
  core.ops.function.FnMut c_from_fn.closure Std.Usize Std.U64 := {
  FnOnceInst := c_from_fn.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64
  call_mut :=
    c_from_fn.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
}

/-- [model_test::c_from_fn]:
    Source: 'common/model-test/src/lib.rs' -/
def c_from_fn (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ←
    core.array.from_fn 5#usize
      c_from_fn.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 a
  let y ←
    core.array.from_fn 2#usize
      c_from_fn.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU642 a
  let i ← Array.index_usize x 0#usize
  let i1 ← Array.index_usize x 1#usize
  let i2 ← Array.index_usize x 2#usize
  let i3 ← Array.index_usize x 3#usize
  let i4 ← Array.index_usize x 4#usize
  let a1 ← Array.index_usize y 0#usize
  let i5 ← Array.index_usize a1 1#usize
  let a2 ← Array.index_usize y 1#usize
  let i6 ← Array.index_usize a2 0#usize
  let y1 ←
    lift (Std.Array.to_slice (Array.make 7#usize [ i, i1, i2, i3, i4, i5, i6 ]
      : Array Std.U64 7#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_from_fn_order::{impl core::ops::function::FnMut<(usize,), u64> for model_test::c_from_fn_order::{closure}}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_from_fn_order.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  (c : c_from_fn_order.closure) (tupled_args : Std.Usize) :
  Result (Std.U64 × c_from_fn_order.closure)
  := do
  let i ← 3#u64 * c
  let i1 ← lift (UScalar.cast .U64 tupled_args)
  let i2 ← i + i1
  ok (i2, i2)

/-- [model_test::c_from_fn_order::{impl core::ops::function::FnOnce<(usize,), u64> for model_test::c_from_fn_order::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_from_fn_order.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
  (c : c_from_fn_order.closure) (i : Std.Usize) : Result Std.U64 := do
  let (i1, _) ←
    c_from_fn_order.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut c
      i
  ok i1

/-- Trait implementation: [model_test::c_from_fn_order::{impl core::ops::function::FnOnce<(usize,), u64> for model_test::c_from_fn_order::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn_order.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 :
  core.ops.function.FnOnce c_from_fn_order.closure Std.Usize Std.U64 := {
  call_once :=
    c_from_fn_order.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
}

/-- Trait implementation: [model_test::c_from_fn_order::{impl core::ops::function::FnMut<(usize,), u64> for model_test::c_from_fn_order::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_from_fn_order.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 :
  core.ops.function.FnMut c_from_fn_order.closure Std.Usize Std.U64 := {
  FnOnceInst :=
    c_from_fn_order.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeU64
  call_mut :=
    c_from_fn_order.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
}

/-- [model_test::c_from_fn_order]:
    Source: 'common/model-test/src/lib.rs' -/
def c_from_fn_order (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let n ← i % 1000#u64
  let x ←
    core.array.from_fn 4#usize
      c_from_fn_order.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 n
  let s ← lift (Array.to_slice x)
  alloc.slice.Slice.to_vec core.clone.CloneU64 s

/-- [model_test::c_map_or::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::c_map_or::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_map_or.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_map_or.closure) (tupled_args : Std.U64) : Result Std.U64 := do
  tupled_args + c

/-- Trait implementation: [model_test::c_map_or::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::c_map_or::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_map_or.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_map_or.closure Std.U64 Std.U64 := {
  call_once :=
    c_map_or.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [model_test::c_map_or]:
    Source: 'common/model-test/src/lib.rs' -/
def c_map_or (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 2#usize
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i1 = 1#u64) i2
  let i3 ← Slice.index_usize a 3#usize
  let i4 ←
    core.option.Option.map_or
      c_map_or.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 o i3 y
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i4 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_option_calls::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_option_calls::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_option_calls.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_option_calls.closure) (tupled_args : Std.U64) : Result Bool := do
  let i ← tupled_args + 1#u64
  ok (i > c)

/-- Trait implementation: [model_test::c_option_calls::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_option_calls::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_option_calls.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_option_calls.closure Std.U64 Bool := {
  call_once :=
    c_option_calls.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- [model_test::c_option_calls::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_option_calls::{closure#1}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_option_calls.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
  (c : c_option_calls.closure_1) (tupled_args : Std.U64) : Result Bool := do
  ok (tupled_args > c)

/-- Trait implementation: [model_test::c_option_calls::{impl core::ops::function::FnOnce<(&'_ u64,), bool> for model_test::c_option_calls::{closure#1}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_option_calls.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool :
  core.ops.function.FnOnce c_option_calls.closure_1 Std.U64 Bool := {
  call_once :=
    c_option_calls.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool.call_once
}

/-- [model_test::c_option_calls]:
    Source: 'common/model-test/src/lib.rs' -/
def c_option_calls (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 2#usize
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i1 = 1#u64) i2
  let o1 ← core.option.Option.as_ref o
  let b ←
    core.option.Option.is_some_and
      c_option_calls.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool o1
      y
  let i3 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 := core.option.Option.is_none o
  let i4 ← lift (core.convert.num.FromU64Bool.from b1)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i3, i4 ] : Array Std.U64
      2#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let o2 ←
    core.option.Option.filter
      c_option_calls.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64Bool o y
  let v ← opt o2
  let s := alloc.vec.Vec.deref v
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret s
  let (o3, o4) := core.option.Option.take o
  let v1 ← opt o3
  let s1 := alloc.vec.Vec.deref v1
  let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret1 s1
  let v2 ← opt o4
  let s2 := alloc.vec.Vec.deref v2
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret2 s2

/-- [model_test::c_sum_i64::{impl core::ops::function::FnMut<(usize,), i64> for model_test::c_sum_i64::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_sum_i64.closure.Insts.CoreOpsFunctionFnMutTupleUsizeI64.call_mut
  (c : c_sum_i64.closure) (tupled_args : Std.Usize) :
  Result (Std.I64 × c_sum_i64.closure)
  := do
  let i ← Slice.index_usize c tupled_args
  let i1 ← lift (UScalar.hcast .I64 i)
  ok (i1, c)

/-- [model_test::c_sum_i64::{impl core::ops::function::FnOnce<(usize,), i64> for model_test::c_sum_i64::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_sum_i64.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeI64.call_once
  (c : c_sum_i64.closure) (i : Std.Usize) : Result Std.I64 := do
  let (i1, _) ←
    c_sum_i64.closure.Insts.CoreOpsFunctionFnMutTupleUsizeI64.call_mut c i
  ok i1

/-- Trait implementation: [model_test::c_sum_i64::{impl core::ops::function::FnOnce<(usize,), i64> for model_test::c_sum_i64::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_sum_i64.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeI64 :
  core.ops.function.FnOnce c_sum_i64.closure Std.Usize Std.I64 := {
  call_once :=
    c_sum_i64.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeI64.call_once
}

/-- Trait implementation: [model_test::c_sum_i64::{impl core::ops::function::FnMut<(usize,), i64> for model_test::c_sum_i64::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_sum_i64.closure.Insts.CoreOpsFunctionFnMutTupleUsizeI64 :
  core.ops.function.FnMut c_sum_i64.closure Std.Usize Std.I64 := {
  FnOnceInst := c_sum_i64.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeI64
  call_mut :=
    c_sum_i64.closure.Insts.CoreOpsFunctionFnMutTupleUsizeI64.call_mut
}

/-- [model_test::c_sum_i64]:
    Source: 'common/model-test/src/lib.rs' -/
def c_sum_i64 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      c_sum_i64.closure.Insts.CoreOpsFunctionFnMutTupleUsizeI64
      { start := 4#usize, «end» := i } a
  let s ←
    core.iter.traits.iterator.Iterator.sum.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      c_sum_i64.closure.Insts.CoreOpsFunctionFnMutTupleUsizeI64)
      I64.Insts.CoreIterTraitsAccumSumI64 m
  let i1 ← lift (IScalar.hcast .U64 s)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_sum_u128::{impl core::ops::function::FnMut<(&'_ u64,), u128> for model_test::c_sum_u128::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_sum_u128.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64U128.call_mut
  (c : c_sum_u128.closure) (tupled_args : Std.U64) :
  Result (Std.U128 × c_sum_u128.closure)
  := do
  let i ← wide tupled_args c
  ok (i, c)

/-- [model_test::c_sum_u128::{impl core::ops::function::FnOnce<(&'_ u64,), u128> for model_test::c_sum_u128::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_sum_u128.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64U128.call_once
  (c : c_sum_u128.closure) (i : Std.U64) : Result Std.U128 := do
  let (i1, _) ←
    c_sum_u128.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64U128.call_mut c
      i
  ok i1

/-- Trait implementation: [model_test::c_sum_u128::{impl core::ops::function::FnOnce<(&'_ u64,), u128> for model_test::c_sum_u128::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_sum_u128.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64U128 :
  core.ops.function.FnOnce c_sum_u128.closure Std.U64 Std.U128 := {
  call_once :=
    c_sum_u128.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64U128.call_once
}

/-- Trait implementation: [model_test::c_sum_u128::{impl core::ops::function::FnMut<(&'_ u64,), u128> for model_test::c_sum_u128::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_sum_u128.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64U128 :
  core.ops.function.FnMut c_sum_u128.closure Std.U64 Std.U128 := {
  FnOnceInst :=
    c_sum_u128.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64U128
  call_mut :=
    c_sum_u128.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64U128.call_mut
}

/-- [model_test::c_sum_u128]:
    Source: 'common/model-test/src/lib.rs' -/
def c_sum_u128 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 0#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← core.slice.Slice.iter s
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      c_sum_u128.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64U128 i y
  let s1 ←
    core.iter.traits.iterator.Iterator.sum.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      c_sum_u128.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64U128)
      U128.Insts.CoreIterTraitsAccumSumU128 m
  halves s1

/-- [model_test::c_sum_u64]:
    Source: 'common/model-test/src/lib.rs' -/
def c_sum_u64 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← core.slice.Slice.iter s
  let i1 ←
    core.iter.traits.iterator.Iterator.sum.default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      U64.Insts.CoreIterTraitsAccumSumSharedAU64 i
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_reverse_bits]:
    Source: 'common/model-test/src/lib.rs' -/
def c_reverse_bits (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← core.num.U8.reverse_bits i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← Slice.index_usize a 0#usize
  let i5 ← lift (UScalar.cast .U32 i4)
  let i6 ← core.num.U32.reverse_bits i5
  let i7 ← lift (UScalar.cast .U64 i6)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i3, i7 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_abs]:
    Source: 'common/model-test/src/lib.rs' -/
def c_abs (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← core.num.I32.abs i1
  let i3 ← lift (IScalar.hcast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_wrapping_neg]:
    Source: 'common/model-test/src/lib.rs' -/
def c_wrapping_neg (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← core.num.U32.wrapping_neg i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← Slice.index_usize a 0#usize
  let i5 ← lift (UScalar.hcast .I16 i4)
  let i6 ← core.num.I16.wrapping_neg i5
  let i7 ← lift (IScalar.hcast .U64 i6)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i3, i7 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_div_ceil]:
    Source: 'common/model-test/src/lib.rs' -/
def c_div_ceil (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← wide i i1
  let i3 ← Slice.index_usize a 2#usize
  let i4 ← Slice.index_usize a 3#usize
  let i5 ← wide i3 i4
  let i6 ← core.num.U128.div_ceil i2 i5
  halves i6

/-- [model_test::c_black_box]:
    Source: 'common/model-test/src/lib.rs' -/
def c_black_box (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← core.hint.black_box i
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_wrapping_i32]:
    Source: 'common/model-test/src/lib.rs' -/
def c_wrapping_i32 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← lift (UScalar.hcast .I32 i)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (UScalar.hcast .I32 i1)
  let i2 ← lift (core.num.I32.wrapping_add x y)
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← lift (core.num.I32.wrapping_sub x y)
  let i5 ← lift (IScalar.hcast .U64 i4)
  let i6 ← lift (core.num.I32.wrapping_mul x y)
  let i7 ← lift (IScalar.hcast .U64 i6)
  let i8 ← Slice.index_usize a 2#usize
  let i9 ← lift (UScalar.hcast .I64 i8)
  let i10 ← Slice.index_usize a 3#usize
  let i11 ← lift (UScalar.hcast .I64 i10)
  let i12 ← lift (core.num.I64.wrapping_sub i9 i11)
  let i13 ← lift (IScalar.hcast .U64 i12)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i3, i5, i7, i13 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_wrapping_unsigned]:
    Source: 'common/model-test/src/lib.rs' -/
def c_wrapping_unsigned
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ← Slice.index_usize a 0#usize
  let y ← Slice.index_usize a 1#usize
  let i ← lift (UScalar.cast .U32 x)
  let i1 ← lift (UScalar.cast .U32 y)
  let i2 ← lift (core.num.U32.wrapping_add i i1)
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← lift (UScalar.cast .U32 x)
  let i5 ← lift (UScalar.cast .U32 y)
  let i6 ← lift (core.num.U32.wrapping_sub i4 i5)
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 ← lift (core.num.U64.wrapping_add x y)
  let i9 ← lift (core.num.U64.wrapping_sub x y)
  let i10 ← lift (core.num.U64.wrapping_mul x y)
  let i11 ← lift (UScalar.cast .Usize x)
  let i12 ← lift (UScalar.cast .Usize y)
  let i13 ← lift (core.num.Usize.wrapping_add i11 i12)
  let i14 ← lift (UScalar.cast .U64 i13)
  let i15 ← lift (UScalar.cast .Usize x)
  let i16 ← lift (UScalar.cast .Usize y)
  let i17 ← lift (core.num.Usize.wrapping_mul i15 i16)
  let i18 ← lift (UScalar.cast .U64 i17)
  let y1 ←
    lift (Std.Array.to_slice
      (Array.make 7#usize [ i3, i7, i8, i9, i10, i14, i18 ] : Array Std.U64
      7#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let i19 ← Slice.index_usize a 0#usize
  let i20 ← Slice.index_usize a 1#usize
  let p ← wide i19 i20
  let i21 ← Slice.index_usize a 2#usize
  let i22 ← Slice.index_usize a 3#usize
  let q ← wide i21 i22
  let i23 ← lift (core.num.U128.wrapping_mul p q)
  let v ← halves i23
  let s := alloc.vec.Vec.deref v
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret s
  let i24 ← lift (core.num.U128.wrapping_sub p q)
  let v1 ← halves i24
  let s1 := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret1 s1

/-- [model_test::c_saturating_checked::{impl core::ops::function::FnOnce<(u32,), u64> for model_test::c_saturating_checked::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_saturating_checked.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once
  (c : c_saturating_checked.closure) (tupled_args : Std.U32) :
  Result Std.U64
  := do
  ok (UScalar.cast .U64 tupled_args)

/-- Trait implementation: [model_test::c_saturating_checked::{impl core::ops::function::FnOnce<(u32,), u64> for model_test::c_saturating_checked::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_saturating_checked.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64 :
  core.ops.function.FnOnce c_saturating_checked.closure Std.U32 Std.U64 := {
  call_once :=
    c_saturating_checked.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once
}

/-- [model_test::c_saturating_checked]:
    Source: 'common/model-test/src/lib.rs' -/
def c_saturating_checked
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ← Slice.index_usize a 0#usize
  let y ← Slice.index_usize a 1#usize
  let i ← lift (core.num.U64.saturating_add x y)
  let i1 ← lift (core.num.U64.saturating_sub x y)
  let i2 ← lift (UScalar.cast .U32 x)
  let i3 ← lift (UScalar.cast .U32 y)
  let i4 ← lift (core.num.U32.saturating_add i2 i3)
  let i5 ← lift (UScalar.cast .U64 i4)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i, i1, i5 ] : Array Std.U64
      3#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let i6 ← lift (UScalar.cast .Usize x)
  let i7 ← lift (UScalar.cast .Usize y)
  let o ← lift (Usize.checked_sub i6 i7)
  let o1 ← size o
  let v ← opt o1
  let s := alloc.vec.Vec.deref v
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret s
  let i8 ← lift (UScalar.cast .U32 x)
  let i9 ← lift (UScalar.cast .U32 y)
  let o2 ← lift (U32.checked_sub i8 i9)
  let i10 ← 1#u64 <<< 40#i32
  let i11 ←
    core.option.Option.map_or
      c_saturating_checked.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64 o2
      i10 ()
  alloc.vec.Vec.push ret1 i11

/-- [model_test::c_min_max]:
    Source: 'common/model-test/src/lib.rs' -/
def c_min_max (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ← Slice.index_usize a 0#usize
  let y ← Slice.index_usize a 1#usize
  let i ← lift (UScalar.hcast .I32 x)
  let i1 ← lift (UScalar.hcast .I32 y)
  let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdI32 i i1
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← lift (UScalar.cast .U32 x)
  let i5 ← lift (UScalar.cast .U32 y)
  let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 i4 i5
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 ← lift (UScalar.cast .Usize x)
  let i9 ← lift (UScalar.cast .Usize y)
  let i10 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i8 i9
  let i11 ← lift (UScalar.cast .U64 i10)
  let o ← lift (core.cmp.impls.OrdU64.cmp x y)
  let i12 ← order o
  let y1 ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i3, i7, i11, i12 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_bits]:
    Source: 'common/model-test/src/lib.rs' -/
def c_bits (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← lift (UScalar.cast .U32 i1)
  let i3 ← lift (core.num.U64.rotate_left i i2)
  let i4 ← Slice.index_usize a 0#usize
  let i5 ← Slice.index_usize a 1#usize
  let i6 ← lift (UScalar.cast .U32 i5)
  let i7 ← i6 % 64#u32
  let i8 ← lift (core.num.U64.rotate_left i4 i7)
  let i9 ← Slice.index_usize a 0#usize
  let i10 ← lift (core.num.U64.leading_zeros i9)
  let i11 ← lift (UScalar.cast .U64 i10)
  let i12 ← Slice.index_usize a 2#usize
  let i13 ← lift (UScalar.cast .Usize i12)
  let i14 ← Slice.index_usize a 3#usize
  let i15 ← lift (UScalar.cast .Usize i14)
  let b ← core.num.Usize.is_multiple_of i13 i15
  let i16 ← lift (core.convert.num.FromU64Bool.from b)
  let i17 ← Slice.index_usize a 2#usize
  let i18 ← lift (UScalar.cast .Usize i17)
  let b1 ← core.num.Usize.is_multiple_of i18 8#usize
  let i19 ← lift (core.convert.num.FromU64Bool.from b1)
  let y ←
    lift (Std.Array.to_slice (Array.make 5#usize [ i3, i8, i11, i16, i19 ] :
      Array Std.U64 5#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_byte_orders]:
    Source: 'common/model-test/src/lib.rs' -/
def c_byte_orders (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let a1 ← lift (core.num.U64.to_le_bytes i)
  let s ← lift (Array.to_slice a1)
  let out ← widen (alloc.vec.Vec.new Std.U64) s
  let i1 ← Slice.index_usize a 0#usize
  let a2 ← lift (core.num.U64.to_be_bytes i1)
  let s1 ← lift (Array.to_slice a2)
  let out1 ← widen out s1
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let a3 ← lift (core.num.U32.to_le_bytes i3)
  let s2 ← lift (Array.to_slice a3)
  let out2 ← widen out1 s2
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.cast .U16 i4)
  let a4 ← lift (core.num.U16.to_le_bytes i5)
  let s3 ← lift (Array.to_slice a4)
  let out3 ← widen out2 s3
  let i6 ← Slice.index_usize a 2#usize
  let a5 ← lift (core.num.U64.to_be_bytes i6)
  let i7 ← lift (core.num.U64.from_le_bytes a5)
  let out4 ← alloc.vec.Vec.push out3 i7
  let w := Array.repeat 16#usize 0#u8
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) w
      { «end» := 8#usize }
  let i8 ← Slice.index_usize a 2#usize
  let a6 ← lift (core.num.U64.to_le_bytes i8)
  let s5 ← lift (Array.to_slice a6)
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
  let w1 := index_mut_back s6
  let (s7, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) w1
      { start := 8#usize }
  let i9 ← Slice.index_usize a 3#usize
  let a7 ← lift (core.num.U64.to_be_bytes i9)
  let s8 ← lift (Array.to_slice a7)
  let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
  let w2 := index_mut_back1 s9
  let i10 ← lift (core.num.U128.from_le_bytes w2)
  let v ← halves i10
  let s10 := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out4 s10

/-- [model_test::c_casts]:
    Source: 'common/model-test/src/lib.rs' -/
def c_casts (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ← Slice.index_usize a 0#usize
  let s ← lift (UScalar.hcast .I32 x)
  let t ← lift (UScalar.hcast .I64 x)
  let i ← lift (UScalar.cast .U8 x)
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (UScalar.cast .U16 x)
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← lift (IScalar.hcast .U64 s)
  let i5 ← lift (IScalar.hcast .U32 s)
  let i6 ← lift (UScalar.cast .U64 i5)
  let i7 ← lift (IScalar.cast .I64 s)
  let i8 ← lift (IScalar.hcast .U64 i7)
  let i9 ← lift (IScalar.cast .I32 t)
  let i10 ← lift (IScalar.hcast .U64 i9)
  let i11 ← lift (IScalar.cast .I128 s)
  let i12 ← lift (IScalar.hcast .U128 i11)
  let i13 ← lift (UScalar.cast .U64 i12)
  let i14 ← lift (IScalar.hcast .U128 s)
  let i15 ← i14 >>> 64#i32
  let i16 ← lift (UScalar.cast .U64 i15)
  let i17 ← lift (IScalar.cast .I128 t)
  let i18 ← i17 >>> 70#i32
  let i19 ← lift (IScalar.hcast .U64 i18)
  let i20 ← lift (UScalar.hcast .I64 x)
  let i21 ← lift (IScalar.cast .I32 i20)
  let i22 ← lift (IScalar.hcast .U32 i21)
  let i23 ← lift (UScalar.cast .U64 i22)
  let i24 ← lift (UScalar.cast .U32 x)
  let i25 ← lift (core.convert.num.FromU128U32.from i24)
  let i26 ← lift (UScalar.cast .U64 i25)
  let i27 ← lift (UScalar.cast .U16 x)
  let i28 ← lift (core.convert.num.FromUsizeU16.from i27)
  let i29 ← lift (UScalar.cast .U64 i28)
  let i30 ← lift (UScalar.cast .U8 x)
  let i31 ← lift (core.convert.num.FromU16U8.from i30)
  let i32 ← lift (UScalar.cast .U64 i31)
  let y ←
    lift (Std.Array.to_slice
      (Array.make 13#usize [
         i1, i3, i4, i6, i8, i10, i13, i16, i19, i23, i26, i29, i32
         ] : Array Std.U64 13#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_add]:
    Source: 'common/model-test/src/lib.rs' -/
def c_add (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.hcast .I32 i2)
  let i4 ← i1 + i3
  let i5 ← lift (IScalar.hcast .U64 i4)
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← lift (UScalar.cast .U32 i6)
  let i8 ← Slice.index_usize a 3#usize
  let i9 ← lift (UScalar.cast .U32 i8)
  let i10 ← i7 + i9
  let i11 ← lift (UScalar.cast .U64 i10)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i5, i11 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_sub]:
    Source: 'common/model-test/src/lib.rs' -/
def c_sub (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.hcast .I32 i2)
  let i4 ← i1 - i3
  let i5 ← lift (IScalar.hcast .U64 i4)
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← Slice.index_usize a 3#usize
  let i8 ← i6 - i7
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i5, i8 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_mul]:
    Source: 'common/model-test/src/lib.rs' -/
def c_mul (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.hcast .I32 i2)
  let i4 ← i1 * i3
  let i5 ← lift (IScalar.hcast .U64 i4)
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← lift (UScalar.hcast .I32 i6)
  let i8 ← lift (IScalar.cast .I64 i7)
  let i9 ← Slice.index_usize a 3#usize
  let i10 ← lift (UScalar.hcast .I64 i9)
  let i11 ← i8 * i10
  let i12 ← lift (IScalar.hcast .U64 i11)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i5, i12 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_div_rem_signed]:
    Source: 'common/model-test/src/lib.rs' -/
def c_div_rem_signed (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← lift (UScalar.hcast .I64 i)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (UScalar.hcast .I64 i1)
  let z ←
    if x = core.num.I64.MIN
    then if y = (-1)#i64
         then ok 1#i64
         else ok y
    else ok y
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 1#u64)
  if i3 = 1#u64
  then
    let i4 ← x / y
    let i5 ← lift (IScalar.hcast .U64 i4)
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i5 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y1)
  else
    let i4 ← x % z
    let i5 ← lift (IScalar.hcast .U64 i4)
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i5 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_div_rem_i32]:
    Source: 'common/model-test/src/lib.rs' -/
def c_div_rem_i32 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← lift (UScalar.hcast .I32 i)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (UScalar.hcast .I32 i1)
  let z ←
    if x = core.num.I32.MIN
    then if y = (-1)#i32
         then ok 1#i32
         else ok y
    else ok y
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 1#u64)
  if i3 = 1#u64
  then
    let i4 ← x / y
    let i5 ← lift (IScalar.hcast .U64 i4)
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i5 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y1)
  else
    let i4 ← x % z
    let i5 ← lift (IScalar.hcast .U64 i4)
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i5 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_div_rem_unsigned]:
    Source: 'common/model-test/src/lib.rs' -/
def c_div_rem_unsigned
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← i / i1
  let i3 ← Slice.index_usize a 2#usize
  let i4 ← Slice.index_usize a 3#usize
  let i5 ← i3 % i4
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i2, i5 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_negate]:
    Source: 'common/model-test/src/lib.rs' -/
def c_negate (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← -. i1
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.cast .U32 i4)
  let i6 ← lift (~~~ i5)
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 ← Slice.index_usize a 1#usize
  let i9 ← lift (~~~ i8)
  let i10 ← Slice.index_usize a 2#usize
  let i11 ← Slice.index_usize a 3#usize
  let i12 ← wide i10 i11
  let i13 ← lift (~~~ i12)
  let i14 ← i13 >>> 60#i32
  let i15 ← lift (UScalar.cast .U64 i14)
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i3, i7, i9, i15 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_shift_left]:
    Source: 'common/model-test/src/lib.rs' -/
def c_shift_left (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 1#usize
  let i1 ← i % 70#u64
  let n ← lift (UScalar.cast .U32 i1)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← i2 % 4#u64
  match i3 with
  | 0#uscalar =>
    let i4 ← Slice.index_usize a 0#usize
    let i5 ← lift (UScalar.hcast .I32 i4)
    let i6 ← i5 <<< n
    let i7 ← lift (IScalar.hcast .U64 i6)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i7 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 1#uscalar =>
    let i4 ← Slice.index_usize a 0#usize
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← i5 <<< n
    let i7 ← lift (UScalar.cast .U64 i6)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i7 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 2#uscalar =>
    let i4 ← Slice.index_usize a 0#usize
    let i5 ← i4 <<< n
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i5 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | _ =>
    let i4 ← Slice.index_usize a 0#usize
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← lift (UScalar.cast .Usize n)
    let i7 ← i5 <<< i6
    let i8 ← lift (IScalar.hcast .U64 i7)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i8 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_shift_right]:
    Source: 'common/model-test/src/lib.rs' -/
def c_shift_right (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 1#usize
  let i1 ← i % 140#u64
  let n ← lift (UScalar.cast .U32 i1)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← i2 % 5#u64
  match i3 with
  | 0#uscalar =>
    let i4 ← Slice.index_usize a 0#usize
    let i5 ← lift (UScalar.hcast .I32 i4)
    let i6 ← i5 >>> n
    let i7 ← lift (IScalar.hcast .U64 i6)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i7 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 1#uscalar =>
    let i4 ← Slice.index_usize a 0#usize
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← i5 >>> n
    let i7 ← lift (UScalar.cast .U64 i6)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i7 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 2#uscalar =>
    let i4 ← Slice.index_usize a 0#usize
    let i5 ← i4 >>> n
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i5 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 3#uscalar =>
    let i4 ← Slice.index_usize a 0#usize
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← i5 >>> n
    let i7 ← lift (IScalar.hcast .U64 i6)
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i7 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | _ =>
    let i4 ← Slice.index_usize a 0#usize
    let i5 ← Slice.index_usize a 3#usize
    let i6 ← wide i4 i5
    let i7 ← i6 >>> n
    halves i7

/-- [model_test::c_bitwise]:
    Source: 'common/model-test/src/lib.rs' -/
def c_bitwise (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← lift (UScalar.hcast .I32 i)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (UScalar.hcast .I32 i1)
  let i2 ← lift (x &&& y)
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← lift (x ||| y)
  let i5 ← lift (IScalar.hcast .U64 i4)
  let i6 ← lift (x ^^^ y)
  let i7 ← lift (IScalar.hcast .U64 i6)
  let i8 ← x >>> 31#i32
  let i9 ← lift (i8 &&& y)
  let i10 ← lift (IScalar.hcast .U64 i9)
  let i11 ← Slice.index_usize a 2#usize
  let i12 ← Slice.index_usize a 3#usize
  let i13 ← lift (i11 &&& i12)
  let i14 ← Slice.index_usize a 2#usize
  let i15 ← Slice.index_usize a 3#usize
  let i16 ← lift (i14 ||| i15)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 6#usize [ i3, i5, i7, i10, i13, i16 ]
      : Array Std.U64 6#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_zeroize_values]:
    Source: 'common/model-test/src/lib.rs' -/
def c_zeroize_values (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let p ← Slice.index_usize a 0#usize
  let i ← Slice.index_usize a 1#usize
  let q ← lift (UScalar.cast .U32 i)
  let i1 ← Slice.index_usize a 2#usize
  let r ← lift (UScalar.hcast .I32 i1)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← Slice.index_usize a 3#usize
  let s ← wide i2 i3
  let p1 ← zeroize.Zeroize.Blanket.zeroize U64.Insts.ZeroizeDefaultIsZeroes p
  let q1 ← zeroize.Zeroize.Blanket.zeroize U32.Insts.ZeroizeDefaultIsZeroes q
  let r1 ← zeroize.Zeroize.Blanket.zeroize I32.Insts.ZeroizeDefaultIsZeroes r
  let s1 ← zeroize.Zeroize.Blanket.zeroize U128.Insts.ZeroizeDefaultIsZeroes s
  let i4 ← lift (UScalar.cast .U64 q1)
  let i5 ← lift (IScalar.hcast .U64 r1)
  let i6 ← lift (UScalar.cast .U64 s1)
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ p1, i4, i5, i6 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_zeroize_containers]:
    Source: 'common/model-test/src/lib.rs' -/
def c_zeroize_containers
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let x ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) (Array.make 2#usize [ i, i1 ])
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← lift (UScalar.cast .U8 i2)
  let a1 := Array.repeat 2#usize i3
  let y := Array.repeat 2#usize a1
  let y1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 2#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) y
  let v ← bytes a
  let w ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← lift (UScalar.cast .U8 i4)
  let z := Array.repeat 4#usize i5
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) z ()
  let s1 ← Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Std.U8)
      w ()
  let s3 ←
    Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s2
  let i6 ← Array.index_usize x 0#usize
  let i7 ← Array.index_usize x 1#usize
  let a2 ← Array.index_usize y1 1#usize
  let i8 ← Array.index_usize a2 0#usize
  let i9 ← lift (UScalar.cast .U64 i8)
  let z1 := index_mut_back s1
  let i10 ← Array.index_usize z1 3#usize
  let i11 ← lift (UScalar.cast .U64 i10)
  let i12 := alloc.vec.Vec.len v1
  let i13 ← lift (UScalar.cast .U64 i12)
  let y2 ←
    lift (Std.Array.to_slice (Array.make 5#usize [ i6, i7, i9, i11, i13 ] :
      Array Std.U64 5#usize))
  let ret := alloc.slice.Slice.into_vec y2
  let w1 := index_mut_back1 s3
  let s4 := alloc.vec.Vec.deref w1
  widen ret s4

/-- [model_test::c_zeroizing]:
    Source: 'common/model-test/src/lib.rs' -/
def c_zeroizing (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let x ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 2#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 2#usize [ i, i1 ])
  let i2 ← Slice.index_usize a 2#usize
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 2#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) x
  let a2 ← Array.update a1 1#usize i2
  let a3 := Array.repeat 4#usize 0#u64
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a3
  let (a4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U64)) a4 ()
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 4#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  let a5 := index_mut_back s2
  let y := deref_mut_back1 a5
  let z1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) y
  let x1 := deref_mut_back a2
  let a6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      2#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) x1
  let i3 ← Array.index_usize a6 0#usize
  let a7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      2#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) x1
  let i4 ← Array.index_usize a7 1#usize
  let i5 ← Array.index_usize z1 0#usize
  let i6 ← Array.index_usize z1 3#usize
  let y1 ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i3, i4, i5, i6 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_zeroize_option]:
    Source: 'common/model-test/src/lib.rs' -/
def c_zeroize_option (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 1#usize
  let i1 ← lift (i &&& 1#u64)
  let x ←
    if i1 = 0#u64
    then do
         let i2 ← Slice.index_usize a 0#usize
         ok (some i2)
    else ok none
  let before := core.option.Option.is_some x
  let x1 ←
    core.option.Option.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) x
  let i2 ← lift (core.convert.num.FromU64Bool.from before)
  let b := core.option.Option.is_some x1
  let i3 ← lift (core.convert.num.FromU64Bool.from b)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i2, i3 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_own_default]:
    Source: 'common/model-test/src/lib.rs' -/
def c_own_default (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let x ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      Own.Insts.ZeroizeDefaultIsZeroes) (Array.make 2#usize [ i, i1 ])
  let o ← Array.index_usize x 0#usize
  let o1 ← Array.index_usize x 1#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ o, o1 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_choice_and]:
    Source: 'common/model-test/src/lib.rs' -/
def c_choice_and (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← lift (i1 &&& 1#u8)
  let x ← subtle.Choice.Insts.CoreConvertFromU8.from i2
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (UScalar.cast .U8 i3)
  let i5 ← lift (i4 &&& 1#u8)
  let y ← subtle.Choice.Insts.CoreConvertFromU8.from i5
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← lift (UScalar.cast .U8 i6)
  let i8 ← Slice.index_usize a 3#usize
  let i9 ← lift (UScalar.cast .U8 i8)
  let same ← U8.Insts.SubtleConstantTimeEq.ct_eq i7 i9
  let c ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand x y
  let b ← Bool.Insts.CoreConvertFromChoice.from c
  let i10 ← lift (core.convert.num.FromU64Bool.from b)
  let c1 ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand x same
  let b1 ← Bool.Insts.CoreConvertFromChoice.from c1
  let i11 ← lift (core.convert.num.FromU64Bool.from b1)
  let c2 ← subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand same same
  let b2 ← Bool.Insts.CoreConvertFromChoice.from c2
  let i12 ← lift (core.convert.num.FromU64Bool.from b2)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i10, i11, i12 ] : Array
      Std.U64 3#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_bool_choice]:
    Source: 'common/model-test/src/lib.rs' -/
def c_bool_choice (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let c ← subtle.Choice.Insts.CoreConvertFromU8.from i1
  let b ← Bool.Insts.CoreConvertFromChoice.from c
  let i2 ← lift (core.convert.num.FromU64Bool.from b)
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (UScalar.cast .U8 i3)
  let i5 ← Slice.index_usize a 2#usize
  let i6 ← lift (UScalar.cast .U8 i5)
  let c1 ← U8.Insts.SubtleConstantTimeEq.ct_eq i4 i6
  let b1 ← Bool.Insts.CoreConvertFromChoice.from c1
  let i7 ← lift (core.convert.num.FromU64Bool.from b1)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i2, i7 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_option_map::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::c_option_map::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_option_map.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_option_map.closure) (tupled_args : Std.U64) : Result Std.U64 := do
  ok (tupled_args ^^^ c)

/-- Trait implementation: [model_test::c_option_map::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::c_option_map::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_option_map.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_option_map.closure Std.U64 Std.U64 := {
  call_once :=
    c_option_map.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [model_test::c_option_map]:
    Source: 'common/model-test/src/lib.rs' -/
def c_option_map (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 2#usize
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i1 = 1#u64) i2
  let o1 ←
    core.option.Option.map
      c_option_map.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 o y
  opt o1

/-- [model_test::c_more_calls]:
    Source: 'common/model-test/src/lib.rs' -/
def c_more_calls (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U8 i2)
  let c ← lift (core.clone.impls.CloneU8.clone i3)
  let i4 ← Slice.index_usize a 2#usize
  let x ← lift (UScalar.hcast .I32 i4)
  let i5 ← lift (core.convert.num.FromUsizeBool.from (i1 = 1#u64))
  let i6 ← lift (UScalar.cast .U64 i5)
  let i7 ← lift (core.convert.num.FromI32Bool.from (i1 = 1#u64))
  let i8 ← lift (IScalar.hcast .U64 i7)
  let i9 ← lift (UScalar.cast .U64 c)
  let i10 ← Slice.index_usize a 1#usize
  let i11 ← lift (UScalar.cast .U8 i10)
  let i12 ← lift (core.convert.num.FromU32U8.from i11)
  let i13 ← lift (UScalar.cast .U64 i12)
  let i14 ← core.num.I32.wrapping_neg x
  let i15 ← lift (IScalar.hcast .U64 i14)
  let i16 ← Slice.index_usize a 1#usize
  let i17 ← lift (UScalar.cast .U16 i16)
  let i18 ← core.num.U16.trailing_zeros i17
  let i19 ← lift (UScalar.cast .U64 i18)
  let i20 ← Slice.index_usize a 1#usize
  let i21 ← lift (UScalar.cast .U16 i20)
  let i22 ← Slice.index_usize a 2#usize
  let i23 ← lift (UScalar.cast .U16 i22)
  let i24 ← lift (core.num.U16.wrapping_add i21 i23)
  let i25 ← lift (UScalar.cast .U64 i24)
  let y ←
    lift (Std.Array.to_slice
      (Array.make 7#usize [ i6, i8, i9, i13, i15, i19, i25 ] : Array Std.U64
      7#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_sum_i32::{impl core::ops::function::FnMut<(&'_ u64,), i32> for model_test::c_sum_i32::{closure}}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_sum_i32.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64I32.call_mut
  (c : c_sum_i32.closure) (tupled_args : Std.U64) :
  Result (Std.I32 × c_sum_i32.closure)
  := do
  let i ← lift (UScalar.hcast .I32 tupled_args)
  ok (i, c)

/-- [model_test::c_sum_i32::{impl core::ops::function::FnOnce<(&'_ u64,), i32> for model_test::c_sum_i32::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_sum_i32.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64I32.call_once
  (c : c_sum_i32.closure) (i : Std.U64) : Result Std.I32 := do
  let (i1, _) ←
    c_sum_i32.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64I32.call_mut c i
  ok i1

/-- Trait implementation: [model_test::c_sum_i32::{impl core::ops::function::FnOnce<(&'_ u64,), i32> for model_test::c_sum_i32::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_sum_i32.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64I32 :
  core.ops.function.FnOnce c_sum_i32.closure Std.U64 Std.I32 := {
  call_once :=
    c_sum_i32.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64I32.call_once
}

/-- Trait implementation: [model_test::c_sum_i32::{impl core::ops::function::FnMut<(&'_ u64,), i32> for model_test::c_sum_i32::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_sum_i32.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64I32 :
  core.ops.function.FnMut c_sum_i32.closure Std.U64 Std.I32 := {
  FnOnceInst := c_sum_i32.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64I32
  call_mut :=
    c_sum_i32.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64I32.call_mut
}

/-- [model_test::c_sum_i32]:
    Source: 'common/model-test/src/lib.rs' -/
def c_sum_i32 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← core.slice.Slice.iter s
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      c_sum_i32.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64I32 i ()
  let xs ←
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      c_sum_i32.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64I32)
      (core.iter.traits.collect.FromIteratorVec Std.I32) m
  let s1 := alloc.vec.Vec.deref xs
  let i1 ← core.slice.Slice.iter s1
  let s2 ←
    core.iter.traits.iterator.Iterator.sum.default
      (core.iter.traits.iterator.IteratorSliceIter Std.I32)
      I32.Insts.CoreIterTraitsAccumSumSharedAI32 i1
  let i2 ← lift (IScalar.hcast .U64 s2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_sum_u16]:
    Source: 'common/model-test/src/lib.rs' -/
def c_sum_u16 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U16 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U16 i2)
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← lift (UScalar.cast .U16 i4)
  let ii ←
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 3#usize [ i1, i3, i5 ])
  let s ←
    core.iter.traits.iterator.Iterator.sum.default
      (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.U16
      3#usize) U16.Insts.CoreIterTraitsAccumSumU16 ii
  let i6 ← lift (UScalar.cast .U64 s)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_sum_usize]:
    Source: 'common/model-test/src/lib.rs' -/
def c_sum_usize (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let ii ←
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 2#usize [ i1, i3 ])
  let s ←
    core.iter.traits.iterator.Iterator.sum.default
      (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize
      2#usize) Usize.Insts.CoreIterTraitsAccumSumUsize ii
  let i4 ← lift (UScalar.cast .U64 s)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i4 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_rem_euclid_i32]:
    Source: 'common/model-test/src/lib.rs' -/
def c_rem_euclid_i32 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.hcast .I32 i2)
  let i4 ← core.num.I32.rem_euclid i1 i3
  let i5 ← lift (IScalar.hcast .U64 i4)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i5 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_bool_casts]:
    Source: 'common/model-test/src/lib.rs' -/
def c_bool_casts (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← Slice.index_usize a 2#usize
  let i4 ← lift (IScalar.cast_fromBool .I32 (i1 = 1#u64))
  let i5 ← lift (IScalar.hcast .U64 i4)
  let i6 ← lift (UScalar.cast_fromBool .U16 (i1 = 1#u64))
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 ← lift (UScalar.cast_fromBool .Usize (i1 = 1#u64))
  let i9 ← lift (UScalar.cast .U64 i8)
  let i10 ← lift (IScalar.cast_fromBool .I32 (i2 < i3))
  let i11 ← lift (IScalar.hcast .U64 i10)
  let i12 ← lift (UScalar.cast_fromBool .U16 (i2 < i3))
  let i13 ← lift (UScalar.cast .U64 i12)
  let i14 ← lift (UScalar.cast_fromBool .Usize (i2 < i3))
  let i15 ← lift (UScalar.cast .U64 i14)
  let y ←
    lift (Std.Array.to_slice (Array.make 6#usize [ i5, i7, i9, i11, i13, i15 ]
      : Array Std.U64 6#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_pair_ne]:
    Source: 'common/model-test/src/lib.rs' -/
def c_pair_ne (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← Slice.index_usize a 2#usize
  let i4 ← lift (UScalar.cast .U32 i3)
  let i5 ← Slice.index_usize a 3#usize
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqU32
      core.cmp.PartialEqU64 (i1, i2) (i4, i5)
  let i6 ← lift (core.convert.num.FromU64Bool.from b)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_equalities]:
    Source: 'common/model-test/src/lib.rs' -/
def c_equalities (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let i1 ← i - 4#usize
  let k ← i1 / 2#usize
  let i2 ← 4#usize + k
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) a { start := 4#usize, «end» := i2 }
  let x ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let i3 ← 4#usize + k
  let y ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := i3 }
  let i4 ← Slice.index_usize a 0#usize
  let i5 ← Slice.index_usize a 1#usize
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← Slice.index_usize a 3#usize
  let b ←
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
      core.cmp.PartialEqU64 x y
  let i8 ← lift (core.convert.num.FromU64Bool.from b)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 y
  let b1 ← alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64 x v
  let i9 ← lift (core.convert.num.FromU64Bool.from b1)
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U64) x
      ()
  let b2 ←
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
      core.cmp.PartialEqU64) s1 y
  let i10 ← lift (core.convert.num.FromU64Bool.from b2)
  let b3 ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
      (Array.make 2#usize [ i4, i5 ]) (Array.make 2#usize [ i6, i7 ])
  let i11 ← lift (core.convert.num.FromU64Bool.from b3)
  let b4 ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64
      (Array.make 2#usize [ i4, i5 ]) (Array.make 2#usize [ i6, i7 ])
  let i12 ← lift (core.convert.num.FromU64Bool.from b4)
  let b5 ←
    core.cmp.impls.PartialEqShared.ne (Array.Insts.CoreCmpPartialEqArray
      2#usize core.cmp.PartialEqU64) (Array.make 2#usize [ i4, i5 ])
      (Array.make 2#usize [ i6, i7 ])
  let i13 ← lift (core.convert.num.FromU64Bool.from b5)
  let b6 ← alloc.vec.Vec.is_empty Global x
  let i14 ← lift (core.convert.num.FromU64Bool.from b6)
  let y1 ←
    lift (Std.Array.to_slice
      (Array.make 7#usize [ i8, i9, i10, i11, i12, i13, i14 ] : Array Std.U64
      7#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_vec_order::{impl core::ops::function::FnOnce<(core::cmp::Ordering,), u64> for model_test::c_vec_order::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_vec_order.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64.call_once
  (c : c_vec_order.closure) (tupled_args : Ordering) : Result Std.U64 := do
  order tupled_args

/-- Trait implementation: [model_test::c_vec_order::{impl core::ops::function::FnOnce<(core::cmp::Ordering,), u64> for model_test::c_vec_order::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_vec_order.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64 :
  core.ops.function.FnOnce c_vec_order.closure Ordering Std.U64 := {
  call_once :=
    c_vec_order.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64.call_once
}

/-- [model_test::c_vec_order]:
    Source: 'common/model-test/src/lib.rs' -/
def c_vec_order (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let b ← bytes a
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 := alloc.vec.Vec.len b
  let i3 ← i2 + 1#usize
  let k ← i1 % i3
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
      { «end» := k }
  let x ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      b { start := k }
  let y ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let o ← alloc.vec.Vec.Insts.CoreCmpOrd.cmp Global core.cmp.OrdU8 x y
  let i4 ← order o
  let o1 ←
    alloc.vec.Vec.Insts.CoreCmpPartialOrdVec.partial_cmp Global Global
      core.cmp.PartialOrdU8 x y
  let i5 ←
    core.option.Option.map_or
      c_vec_order.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64 o1 9#u64
      ()
  let y1 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i4, i5 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_vec_calls]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_vec_calls_loop.body
  (iter : alloc.vec.into_iter.IntoIter Std.U64) (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.vec.into_iter.IntoIter Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none => ok (done v)
  | some x => let v1 ← alloc.vec.Vec.push v x
              ok (cont (iter1, v1))

/-- [model_test::c_vec_calls]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_vec_calls_loop
  (iter : alloc.vec.into_iter.IntoIter Std.U64) (v : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => c_vec_calls_loop.body iter1 v1)
    (iter, v)

/-- [model_test::c_vec_calls]:
    Source: 'common/model-test/src/lib.rs' -/
def c_vec_calls (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 9#usize
  let v := alloc.vec.Vec.with_capacity Std.U64 i2
  let i3 ← Slice.index_usize a 1#usize
  let v1 ← alloc.vec.Vec.push v i3
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← Slice.index_usize a 3#usize
  let i6 ← lift (UScalar.cast .Usize i5)
  let i7 ← i6 % 4#usize
  let v2 ← alloc.vec.from_elem core.clone.CloneU64 i4 i7
  let s := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 s
  let w ← alloc.vec.CloneVec.clone core.clone.CloneU64 v3
  let i8 ← Slice.index_usize a 0#usize
  let i9 ← lift (UScalar.cast .Usize i8)
  let i10 ← i9 % 4#usize
  let i11 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) w i10
  let v4 ← alloc.vec.Vec.push v3 i11
  let i12 := alloc.vec.Vec.len w
  let i13 ← lift (UScalar.cast .U64 i12)
  let v5 ← alloc.vec.Vec.push v4 i13
  let iter ← alloc.vec.IntoIteratorVec.into_iter w
  c_vec_calls_loop iter v5

/-- [model_test::c_arc]:
    Source: 'common/model-test/src/lib.rs' -/
def c_arc (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let x ← alloc.sync.Arc.new v
  let y ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone x
  let v1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global y
  let i := alloc.vec.Vec.len v1
  let i1 ← lift (UScalar.cast .U64 i)
  let v2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global x
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← i3 % 4#usize
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2 i4
  let y1 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i1, i5 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_map_numbers]:
    Source: 'common/model-test/src/lib.rs' -/
def c_map_numbers (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  map_numbers s

/-- [model_test::c_map_bytes]:
    Source: 'common/model-test/src/lib.rs' -/
def c_map_bytes (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  map_bytes s

/-- [model_test::c_ct_eq]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_ct_eq_loop.body
  (a : Slice Std.U64) (iter : core.array.iter.IntoIter subtle.Choice 4#usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.array.iter.IntoIter subtle.Choice 4#usize) ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Slice.index_usize a 1#usize
    let x ← lift (UScalar.cast .U16 i)
    let i1 ← Slice.index_usize a 2#usize
    let i2 ← lift (UScalar.cast .U16 i1)
    let i3 ← lift (i2 ^^^ 1#u16)
    let x1 ← U16.Insts.SubtleConditionallySelectable.conditional_assign x i3 c
    let i4 ← lift (UScalar.cast .U64 x1)
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [model_test::c_ct_eq]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_ct_eq_loop
  (iter : core.array.iter.IntoIter subtle.Choice 4#usize) (a : Slice Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_ct_eq_loop.body a iter1 out1)
    (iter, out)

/-- [model_test::c_ct_eq]:
    Source: 'common/model-test/src/lib.rs' -/
def c_ct_eq (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let b ← bytes a
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 := alloc.vec.Vec.len b
  let i3 ← i2 + 1#usize
  let k ← i1 % i3
  let i4 := alloc.vec.Vec.len b
  let h ← i4 / 2#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
      { «end» := k }
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      b { start := k }
  let c ←
    Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq s s1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
      { «end» := h }
  let i5 := alloc.vec.Vec.len b
  let i6 ← i5 - h
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      b { start := i6 }
  let c1 ←
    Slice.Insts.SubtleConstantTimeEq.ct_eq U8.Insts.SubtleConstantTimeEq s2 s3
  let i7 ← Slice.index_usize a 1#usize
  let i8 ← lift (UScalar.cast .U8 i7)
  let i9 ← Slice.index_usize a 2#usize
  let i10 ← lift (UScalar.cast .U8 i9)
  let c2 ← U8.Insts.SubtleConstantTimeEq.ct_eq i8 i10
  let i11 ← Slice.index_usize a 3#usize
  let i12 ← lift (UScalar.cast .U8 i11)
  let i13 ← lift (i12 &&& 1#u8)
  let c3 ← subtle.Choice.Insts.CoreConvertFromU8.from i13
  let iter ←
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
      (Array.make 4#usize [ c, c1, c2, c3 ])
  c_ct_eq_loop iter a (alloc.vec.Vec.new Std.U64)

/-- [model_test::c_clones]:
    Source: 'common/model-test/src/lib.rs' -/
def c_clones (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let x ←
    core.array.CloneArray.clone core.clone.CloneU64
      (Array.make 2#usize [ i, i1 ])
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let y ← lift (core.clone.impls.CloneUsize.clone i3)
  let i4 ← Slice.index_usize a 3#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let t ← Both.Insts.CoreCloneClone.clone { p := i4, q := s, r := y }
  let i5 ← Array.index_usize x 0#usize
  let i6 ← Array.index_usize x 1#usize
  let i7 ← lift (UScalar.cast .U64 t.r)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i5, i6, t.p, i7 ] : Array
      Std.U64 4#usize))
  let ret := alloc.slice.Slice.into_vec y1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret t.q

/-- [model_test::c_conversions]:
    Source: 'common/model-test/src/lib.rs' -/
def c_conversions (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let x ← core.convert.IntoFrom.into core.convert.FromU16U8 i1
  let i2 ← Slice.index_usize a 3#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 := Slice.len a
  let i5 ← i4 + 2#usize
  let i6 ← i3 % i5
  let (h, t) ← core.slice.Slice.split_at a i6
  let i7 ← lift (UScalar.cast .U64 x)
  let i8 ← Slice.index_usize a 1#usize
  let i9 ← lift (UScalar.cast .U8 i8)
  let i10 ← lift (core.convert.num.FromU64U8.from i9)
  let i11 ← Slice.index_usize a 2#usize
  let i12 ← lift (UScalar.cast .U8 i11)
  let i13 ← lift (core.convert.num.FromUsizeU8.from i12)
  let i14 ← lift (UScalar.cast .U64 i13)
  let i15 ← Slice.index_usize a 1#usize
  let i16 ← lift (UScalar.cast .U16 i15)
  let i17 ← lift (core.clone.impls.CloneU16.clone i16)
  let i18 ← lift (core.convert.num.FromU64U16.from i17)
  let i19 ← Slice.index_usize a 2#usize
  let i20 ← lift (UScalar.cast .U32 i19)
  let i21 ← lift (core.convert.num.FromU64U32.from i20)
  let i22 ← Slice.index_usize a 0#usize
  let i23 ← lift (i22 &&& 1#u64)
  let i24 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i23 = 1#u64) i24
  let i25 ← Slice.index_usize a 2#usize
  let i26 ← lift (core.option.Option.unwrap_or o i25)
  let i27 := Slice.len h
  let i28 ← lift (UScalar.cast .U64 i27)
  let i29 := Slice.len t
  let i30 ← lift (UScalar.cast .U64 i29)
  let y ←
    lift (Std.Array.to_slice
      (Array.make 8#usize [ i7, i10, i14, i18, i21, i26, i28, i30 ] : Array
      Std.U64 8#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_nested_index_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def c_nested_index_mut
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let a1 := Array.repeat 3#usize 1#u64
  let x := Array.repeat 2#usize a1
  let i ← Slice.index_usize a 2#usize
  let i1 ← Slice.index_usize a 0#usize
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← i2 % 3#usize
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.cast .Usize i4)
  let i6 ← i5 % 4#usize
  let (a2, index_mut_back) ← Array.index_mut_usize x i3
  let a3 ← Array.update a2 i6 i
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let i7 ← Slice.index_usize a 3#usize
  let i8 ← lift (UScalar.cast .Usize i7)
  let i9 ← i8 % 5#usize
  let x1 := index_mut_back a3
  let a4 ← Array.index_usize x1 1#usize
  let s1 ← fill s i9 a4
  let v1 := deref_mut_back s1
  let a5 ← Array.index_usize x1 0#usize
  let s2 ← lift (Array.to_slice a5)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 s2

/-- [model_test::c_asserts]:
    Source: 'common/model-test/src/lib.rs' -/
def c_asserts (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  massert (i < i1)
  let i2 ← Slice.index_usize a 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_assert_eq]:
    Source: 'common/model-test/src/lib.rs' -/
def c_assert_eq (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let left_val ← lift (i1 &&& 3#u32)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let right_val ← lift (i3 &&& 3#u32)
  if left_val = right_val
  then
    let i4 ← Slice.index_usize a 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i4 ] : Array Std.U64
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  else let _ ← core.fmt.Arguments.from_str (Rust.toStr "equal")
       fail panic

/-- [model_test::c_step_by]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_step_by_loop.body
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 i)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [model_test::c_step_by]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_step_by_loop
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_step_by_loop.body iter1 out1)
    (iter, out)

/-- [model_test::c_step_by]:
    Source: 'common/model-test/src/lib.rs' -/
def c_step_by (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← i % 40#u64
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← i3 % 40#u64
  let i5 ← lift (UScalar.cast .Usize i4)
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← i6 % 10#u64
  let i8 ← lift (UScalar.cast .Usize i7)
  let iter ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := i2, «end» := i5 } i8
  c_step_by_loop iter (alloc.vec.Vec.new Std.U64)

/-- [model_test::c_counts]:
    Source: 'common/model-test/src/lib.rs' -/
def c_counts (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 1#usize
  let i1 ← Slice.index_usize a 2#usize
  let w ← wide i i1
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← core.num.U64.count_ones i2
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← Slice.index_usize a 0#usize
  let i6 ← core.num.U64.trailing_zeros i5
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 ← core.num.U128.count_ones w
  let i9 ← lift (UScalar.cast .U64 i8)
  let i10 ← core.num.U128.trailing_zeros w
  let i11 ← lift (UScalar.cast .U64 i10)
  let i12 ← Slice.index_usize a 3#usize
  let i13 ← core.num.U64.wrapping_neg i12
  let i14 ← Slice.index_usize a 3#usize
  let i15 ← lift (UScalar.cast .Usize i14)
  let i16 ← core.num.Usize.wrapping_neg i15
  let i17 ← lift (UScalar.cast .U64 i16)
  let y ←
    lift (Std.Array.to_slice (Array.make 6#usize [ i4, i7, i9, i11, i13, i17 ]
      : Array Std.U64 6#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_ilog2]:
    Source: 'common/model-test/src/lib.rs' -/
def c_ilog2 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← core.num.Usize.ilog2 i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_next_power_of_two]:
    Source: 'common/model-test/src/lib.rs' -/
def c_next_power_of_two
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← core.num.Usize.next_power_of_two i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_div_ceil_small]:
    Source: 'common/model-test/src/lib.rs' -/
def c_div_ceil_small (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← core.num.Usize.div_ceil i1 i3
  let i5 ← lift (UScalar.cast .U64 i4)
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← lift (UScalar.cast .U32 i6)
  let i8 ← Slice.index_usize a 3#usize
  let i9 ← lift (UScalar.cast .U32 i8)
  let i10 ← core.num.U32.div_ceil i7 i9
  let i11 ← lift (UScalar.cast .U64 i10)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i5, i11 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_signed]:
    Source: 'common/model-test/src/lib.rs' -/
def c_signed (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.hcast .I64 i2)
  let i4 ← core.num.I64.rem_euclid i1 i3
  let i5 ← lift (IScalar.hcast .U64 i4)
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← lift (UScalar.cast .U32 i6)
  let i8 ← I64.Insts.CoreConvertFromU32.from i7
  let i9 ← lift (IScalar.hcast .U64 i8)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i5, i9 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_pow]:
    Source: 'common/model-test/src/lib.rs' -/
def c_pow (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← i3 % 70#u32
  let i5 ← core.num.I64.pow i1 i4
  let i6 ← lift (IScalar.hcast .U64 i5)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_pairs::{impl core::ops::function::FnOnce<(core::cmp::Ordering,), u64> for model_test::c_pairs::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_pairs.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64.call_once
  (c : c_pairs.closure) (tupled_args : Ordering) : Result Std.U64 := do
  order tupled_args

/-- Trait implementation: [model_test::c_pairs::{impl core::ops::function::FnOnce<(core::cmp::Ordering,), u64> for model_test::c_pairs::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_pairs.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64 :
  core.ops.function.FnOnce c_pairs.closure Ordering Std.U64 := {
  call_once :=
    c_pairs.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64.call_once
}

/-- [model_test::c_pairs]:
    Source: 'common/model-test/src/lib.rs' -/
def c_pairs (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← Slice.index_usize a 3#usize
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU64
      core.cmp.PartialEqU64 (i, i1) (i2, i3)
  let i4 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ←
    Pair.Insts.CoreCmpPartialOrdPair.lt core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 (i, i1) (i2, i3)
  let i5 ← lift (core.convert.num.FromU64Bool.from b1)
  let o ←
    Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU64 core.cmp.OrdU64 (i, i1) (i2, i3)
  let i6 ← order o
  let o1 ←
    Pair.Insts.CoreCmpPartialOrdPair.partial_cmp core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 (i, i1) (i2, i3)
  let i7 ←
    core.option.Option.map_or
      c_pairs.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64 o1 9#u64 ()
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i4, i5, i6, i7 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_array_order]:
    Source: 'common/model-test/src/lib.rs' -/
def c_array_order (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 1#u64)
  let y ←
    if i3 = 1#u64
    then
      do
      let i4 ← Slice.index_usize a 0#usize
      let i5 ← Slice.index_usize a 3#usize
      ok (Array.make 2#usize [ i4, i5 ] : Array Std.U64 2#usize)
    else
      do
      let i4 ← Slice.index_usize a 1#usize
      let i5 ← Slice.index_usize a 0#usize
      ok (Array.make 2#usize [ i4, i5 ] : Array Std.U64 2#usize)
  let b ←
    Array.Insts.CoreCmpPartialOrdArray.lt core.cmp.PartialOrdU64
      (Array.make 2#usize [ i, i1 ]) y
  let i4 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ←
    Array.Insts.CoreCmpPartialOrdArray.le core.cmp.PartialOrdU64
      (Array.make 2#usize [ i, i1 ]) y
  let i5 ← lift (core.convert.num.FromU64Bool.from b1)
  let b2 ←
    Array.Insts.CoreCmpPartialOrdArray.gt core.cmp.PartialOrdU64
      (Array.make 2#usize [ i, i1 ]) y
  let i6 ← lift (core.convert.num.FromU64Bool.from b2)
  let b3 ←
    Array.Insts.CoreCmpPartialOrdArray.ge core.cmp.PartialOrdU64
      (Array.make 2#usize [ i, i1 ]) y
  let i7 ← lift (core.convert.num.FromU64Bool.from b3)
  let o ←
    Array.Insts.CoreCmpOrd.cmp core.cmp.OrdU64 (Array.make 2#usize [ i, i1 ]) y
  let i8 ← order o
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let b4 ←
    Array.Insts.CoreCmpPartialEqShared0Slice.eq core.cmp.PartialEqU64
      (Array.make 2#usize [ i, i1 ]) s
  let i9 ← lift (core.convert.num.FromU64Bool.from b4)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 6#usize [ i4, i5, i6, i7, i8, i9 ] :
      Array Std.U64 6#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_defaults]:
    Source: 'common/model-test/src/lib.rs' -/
def c_defaults (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let (w, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v
  let i ← Slice.index_usize a 0#usize
  let (p, o) ←
    core.mem.take (core.option.Option.Insts.CoreDefaultDefault Std.U64) (some
      i)
  let q ←
    Pair.Insts.CoreDefaultDefault.default core.default.DefaultU64
      core.default.DefaultU32
  let r ←
    alloc.sync.Arc.Insts.CoreDefaultDefault.default core.default.DefaultU64
  let m ←
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
      Std.U64 Std.U64
  let i1 := alloc.vec.Vec.len v1
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 := alloc.vec.Vec.len w
  let i4 ← lift (UScalar.cast .U64 i3)
  let b := core.option.Option.is_none o
  let i5 ← lift (core.convert.num.FromU64Bool.from b)
  let i6 ← Slice.index_usize a 1#usize
  let b1 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 p
      (some i6)
  let i7 ← lift (core.convert.num.FromU64Bool.from b1)
  let (i8, i9) := q
  let i10 ← lift (UScalar.cast .U64 i9)
  let i11 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global r
  let b2 ←
    alloc.collections.btree.map.BTreeMap.is_empty core.core.clone.CloneGlobal m
  let i12 ← lift (core.convert.num.FromU64Bool.from b2)
  let y ←
    lift (Std.Array.to_slice
      (Array.make 8#usize [ i2, i4, i5, i7, i8, i10, i11, i12 ] : Array Std.U64
      8#usize))
  let ret := alloc.slice.Slice.into_vec y
  core.mem.drop w
  ok ret

/-- [model_test::c_vec_ends]:
    Source: 'common/model-test/src/lib.rs' -/
def c_vec_ends (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 9#usize
  let v1 ← alloc.vec.Vec.reserve Global v i2
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (UScalar.cast .Usize i3)
  let i5 ← i4 % 9#usize
  let v2 ← alloc.vec.Vec.truncate Global v1 i5
  let (last, v3) ← alloc.vec.Vec.pop Global v2
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone core.clone.CloneU64 last
  let v4 ← opt o
  let s1 := alloc.vec.Vec.deref v4
  let v5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v3 s1
  let v6 ← opt last
  let s2 := alloc.vec.Vec.deref v6
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v5 s2

/-- [model_test::c_result_calls::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::c_result_calls::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_result_calls.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
  (c : c_result_calls.closure) (tupled_args : Std.U64) : Result Std.U64 := do
  tupled_args + c

/-- Trait implementation: [model_test::c_result_calls::{impl core::ops::function::FnOnce<(u64,), u64> for model_test::c_result_calls::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_result_calls.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 :
  core.ops.function.FnOnce c_result_calls.closure Std.U64 Std.U64 := {
  call_once :=
    c_result_calls.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once
}

/-- [model_test::c_result_calls]:
    Source: 'common/model-test/src/lib.rs' -/
def c_result_calls (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 3#usize
  let r ← result a
  let b ← core.result.Result.is_err r
  let i ← lift (core.convert.num.FromU64Bool.from b)
  let r1 ← result a
  let r2 ←
    core.result.Result.map
      c_result_calls.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64 r1 y
  let i1 ← core.result.Result.unwrap_or r2 5#u64
  let y1 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i, i1 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_and_then::{impl core::ops::function::FnOnce<(u64,), core::option::Option<u64>> for model_test::c_and_then::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_and_then.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once
  (c : c_and_then.closure) (tupled_args : Std.U64) :
  Result (Option Std.U64)
  := do
  ok (U64.checked_sub tupled_args c)

/-- Trait implementation: [model_test::c_and_then::{impl core::ops::function::FnOnce<(u64,), core::option::Option<u64>> for model_test::c_and_then::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_and_then.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64 :
  core.ops.function.FnOnce c_and_then.closure Std.U64 (Option Std.U64) := {
  call_once :=
    c_and_then.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once
}

/-- [model_test::c_and_then]:
    Source: 'common/model-test/src/lib.rs' -/
def c_and_then (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 2#usize
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i1 = 1#u64) i2
  let o1 ←
    core.option.Option.and_then
      c_and_then.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64 o y
  opt o1

/-- [model_test::c_filter_map::{impl core::ops::function::FnMut<(&'_ u64,), core::option::Option<u64>> for model_test::c_filter_map::{closure}<'_0>}::call_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_filter_map.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64OptionU64.call_mut
  (c : c_filter_map.closure) (tupled_args : Std.U64) :
  Result ((Option Std.U64) × c_filter_map.closure)
  := do
  let o ← lift (U64.checked_sub tupled_args c)
  ok (o, c)

/-- [model_test::c_filter_map::{impl core::ops::function::FnOnce<(&'_ u64,), core::option::Option<u64>> for model_test::c_filter_map::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_filter_map.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64OptionU64.call_once
  (c : c_filter_map.closure) (i : Std.U64) : Result (Option Std.U64) := do
  let (o, _) ←
    c_filter_map.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64OptionU64.call_mut
      c i
  ok o

/-- Trait implementation: [model_test::c_filter_map::{impl core::ops::function::FnOnce<(&'_ u64,), core::option::Option<u64>> for model_test::c_filter_map::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_filter_map.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64OptionU64 :
  core.ops.function.FnOnce c_filter_map.closure Std.U64 (Option Std.U64) := {
  call_once :=
    c_filter_map.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64OptionU64.call_once
}

/-- Trait implementation: [model_test::c_filter_map::{impl core::ops::function::FnMut<(&'_ u64,), core::option::Option<u64>> for model_test::c_filter_map::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_filter_map.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64OptionU64 :
  core.ops.function.FnMut c_filter_map.closure Std.U64 (Option Std.U64) := {
  FnOnceInst :=
    c_filter_map.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU64OptionU64
  call_mut :=
    c_filter_map.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64OptionU64.call_mut
}

/-- [model_test::c_filter_map]:
    Source: 'common/model-test/src/lib.rs' -/
def c_filter_map (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let y ← Slice.index_usize a 0#usize
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i ← core.slice.Slice.iter s
  let fm ←
    core.iter.traits.iterator.Iterator.filter_map.default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      c_filter_map.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64OptionU64 i
      y
  core.iter.traits.iterator.Iterator.collect.default
    (core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter Std.U64)
    c_filter_map.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64OptionU64)
    (core.iter.traits.collect.FromIteratorVec Std.U64) fm

/-- [model_test::c_literal]:
    Source: 'common/model-test/src/lib.rs' -/
def c_literal (s : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s1 ← core.str.Str.as_bytes (Rust.toStr "label/ab")
  widen (alloc.vec.Vec.new Std.U64) s1

/-- [model_test::c_unsigned_abs]:
    Source: 'common/model-test/src/lib.rs' -/
def c_unsigned_abs (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← core.num.I32.unsigned_abs i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.hcast .I64 i4)
  let i6 ← core.num.I64.unsigned_abs i5
  let i7 ← Slice.index_usize a 0#usize
  let i8 ← lift (UScalar.hcast .I16 i7)
  let i9 ← core.num.I16.unsigned_abs i8
  let i10 ← lift (UScalar.cast .U64 i9)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i3, i6, i10 ] : Array
      Std.U64 3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_clamp]:
    Source: 'common/model-test/src/lib.rs' -/
def c_clamp (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 2#usize
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← core.cmp.Ord.clamp.trait_default Id.Insts.CoreCmpOrd i i1 i2
  let i4 ← Slice.index_usize a 0#usize
  let i5 ← Slice.index_usize a 1#usize
  let i6 ← core.cmp.Ord.max.trait_default Id.Insts.CoreCmpOrd i4 i5
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i3, i6 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_clamp_numbers]:
    Source: 'common/model-test/src/lib.rs' -/
def c_clamp_numbers (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I32 i)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (UScalar.hcast .I32 i2)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.hcast .I32 i4)
  let i6 ← core.cmp.impls.OrdI32.clamp i1 i3 i5
  let i7 ← lift (IScalar.hcast .U64 i6)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i7 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_div_euclid]:
    Source: 'common/model-test/src/lib.rs' -/
def c_div_euclid (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.hcast .I64 i2)
  let i4 ← core.num.I64.div_euclid i1 i3
  let i5 ← lift (IScalar.hcast .U64 i4)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i5 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_abs_i64]:
    Source: 'common/model-test/src/lib.rs' -/
def c_abs_i64 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← core.num.I64.abs i1
  let i3 ← lift (IScalar.hcast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_bool_ne]:
    Source: 'common/model-test/src/lib.rs' -/
def c_bool_ne (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (i2 &&& 1#u64)
  let b ← Bool.Insts.CoreCmpPartialEqBool.ne (i1 = 1#u64) (i3 = 1#u64)
  let i4 ← lift (core.convert.num.FromU64Bool.from b)
  let i5 ← Slice.index_usize a 2#usize
  let i6 ← Slice.index_usize a 3#usize
  let b1 ←
    Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqBool
      core.cmp.PartialEqU64 (i1 = 1#u64, i5) (i3 = 1#u64, i6)
  let i7 ← lift (core.convert.num.FromU64Bool.from b1)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i4, i7 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_as_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def c_as_mut (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i1 = 1#u64) i2
  let (o1, as_mut_back) ← core.option.Option.as_mut o
  let o2 ←
    match o1 with
    | none => ok (as_mut_back none)
    | some x =>
      do
      let i3 ← Slice.index_usize a 2#usize
      let x1 ← lift (x ^^^ i3)
      ok (as_mut_back (some x1))
  opt o2

/-- [model_test::c_zeroizing_more]:
    Source: 'common/model-test/src/lib.rs' -/
def c_zeroizing_more (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ←
    zeroize.Zeroizing.Insts.CoreDefaultDefault.default
      Own.Insts.CoreDefaultDefault (zeroize.Zeroize.Blanket
      Own.Insts.ZeroizeDefaultIsZeroes)
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let y ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let z ←
    zeroize.Zeroizing.Insts.CoreCloneClone.clone
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) (core.clone.CloneallocvecVec
      core.clone.CloneU64) y
  let o ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
      Own.Insts.ZeroizeDefaultIsZeroes) x
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ o ] : Array Std.U64
      1#usize))
  let ret := alloc.slice.Slice.into_vec y1
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret s1

/-- [model_test::c_marks]:
    Source: 'common/model-test/src/lib.rs' -/
def c_marks (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  ct.open_slice core.marker.CopyU64 s
  zeroize.stack.zeroize_stack 64#usize
  let i ← Slice.index_usize a 0#usize
  let i1 ← ct.open core.marker.CopyU64 i
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← ct.secret core.marker.CopyU64 i2
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i1, i3 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_resize]:
    Source: 'common/model-test/src/lib.rs' -/
def c_resize (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 7#usize
  let i3 ← Slice.index_usize a 1#usize
  let v1 ← alloc.vec.Vec.resize core.clone.CloneU64 v i2 i3
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 2#usize }
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
  let b ← alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU64 v1 v2
  let i4 ← lift (core.convert.num.FromU64Bool.from b)
  alloc.vec.Vec.push v1 i4

/-- [model_test::c_swap_reverse]:
    Source: 'common/model-test/src/lib.rs' -/
def c_swap_reverse (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Std.U64)
      v ()
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 6#usize
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (UScalar.cast .Usize i3)
  let i5 ← i4 % 6#usize
  let s1 ← core.slice.Slice.swap s i2 i5
  let s2 ← lift (core.slice.Slice.reverse s1)
  ok (index_mut_back s2)

/-- [model_test::c_replace]:
    Source: 'common/model-test/src/lib.rs' -/
def c_replace (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let i ← Slice.index_usize a 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i ] : Array Std.U64
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (old, v1) := core.mem.replace v ret
  let s1 := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 old s1

/-- [model_test::c_isqrt]:
    Source: 'common/model-test/src/lib.rs' -/
def c_isqrt (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← wide i i1
  let i3 ← core.num.U128.isqrt i2
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← Slice.index_usize a 2#usize
  let i6 ← lift (UScalar.cast .U128 i5)
  let i7 ← core.num.U128.isqrt i6
  let i8 ← lift (UScalar.cast .U64 i7)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i4, i8 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_signed_neg]:
    Source: 'common/model-test/src/lib.rs' -/
def c_signed_neg (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 1#usize
  let i1 ← Slice.index_usize a 2#usize
  let i2 ← wide i i1
  let i3 ← lift (UScalar.hcast .I128 i2)
  let i4 ← core.num.I128.wrapping_neg i3
  let w ← lift (IScalar.hcast .U128 i4)
  let i5 ← Slice.index_usize a 0#usize
  let i6 ← lift (UScalar.hcast .I64 i5)
  let i7 ← core.num.I64.wrapping_neg i6
  let i8 ← lift (IScalar.hcast .U64 i7)
  let i9 ← lift (UScalar.cast .U64 w)
  let i10 ← w >>> 64#i32
  let i11 ← lift (UScalar.cast .U64 i10)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i8, i9, i11 ] : Array
      Std.U64 3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_count_ones]:
    Source: 'common/model-test/src/lib.rs' -/
def c_count_ones (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← core.num.U32.count_ones i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_swap_remove]:
    Source: 'common/model-test/src/lib.rs' -/
def c_swap_remove (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 7#u64)
  let i2 ← lift (UScalar.cast .Usize i1)
  let (x, v1) ← alloc.vec.Vec.swap_remove Global v i2
  alloc.vec.Vec.push v1 x

/-- [model_test::c_slice_vec_ne]:
    Source: 'common/model-test/src/lib.rs' -/
def c_slice_vec_ne (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 2#usize }
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 2#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i, i1 ] : Array Std.U64
      2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let b ←
    Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global core.cmp.PartialEqU64 s
      ret
  let i2 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ←
    Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global core.cmp.PartialEqU64 a
      ret
  let i3 ← lift (core.convert.num.FromU64Bool.from b1)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i2, i3 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_try_reserve]:
    Source: 'common/model-test/src/lib.rs' -/
def c_try_reserve (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 255#u64)
  let i2 ← lift (UScalar.cast .Usize i1)
  let (r, v1) ← alloc.vec.Vec.try_reserve_exact Global v i2
  let room ← core.result.Result.is_ok r
  let i3 ← lift (core.convert.num.FromU64Bool.from room)
  alloc.vec.Vec.push v1 i3

/-- [model_test::c_result_and]:
    Source: 'common/model-test/src/lib.rs' -/
def c_result_and (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let x ←
    if i1 = 1#u64
    then do
         let i2 ← Slice.index_usize a 1#usize
         ok (core.result.Result.Ok i2)
    else do
         let i2 ← Slice.index_usize a 1#usize
         ok (core.result.Result.Err i2)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 1#u64)
  let y ←
    if i3 = 1#u64
    then do
         let i4 ← Slice.index_usize a 3#usize
         ok (core.result.Result.Ok i4)
    else do
         let i4 ← Slice.index_usize a 3#usize
         ok (core.result.Result.Err i4)
  let r ← core.result.Result.and x y
  match r with
  | core.result.Result.Ok v =>
    let y1 ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 1#u64, v ] : Array Std.U64
        2#usize))
    ok (alloc.slice.Slice.into_vec y1)
  | core.result.Result.Err e =>
    let y1 ←
      lift (Std.Array.to_slice (Array.make 2#usize [ 0#u64, e ] : Array Std.U64
        2#usize))
    ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_vec_eq_more]:
    Source: 'common/model-test/src/lib.rs' -/
def c_vec_eq_more (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 3#u64)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (i2 &&& 3#u64)
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← lift (i4 &&& 1#u64)
  let v ←
    if i5 = 1#u64
    then
      do
      let s ← lift (Array.to_slice (Array.make 2#usize [ i1, i3 ]))
      alloc.slice.Slice.to_vec core.clone.CloneU64 s
    else
      do
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
          { start := 4#usize }
      alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U64))
      (Array.make 2#usize [ i1, i3 ]) ()
  let b ←
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Array.eq Global
      core.cmp.PartialEqU64 v (Array.make 2#usize [ i1, i3 ])
  let i6 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ←
    alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.ne Global core.cmp.PartialEqU64 v
      s
  let i7 ← lift (core.convert.num.FromU64Bool.from b1)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i6, i7 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_isqrt_words]:
    Source: 'common/model-test/src/lib.rs' -/
def c_isqrt_words (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← core.num.U64.isqrt i
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← core.num.Usize.isqrt i3
  let i5 ← lift (UScalar.cast .U64 i4)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i1, i5 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_wrapping_128]:
    Source: 'common/model-test/src/lib.rs' -/
def c_wrapping_128 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let p ← wide i i1
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← Slice.index_usize a 3#usize
  let q ← wide i2 i3
  let x ← lift (UScalar.hcast .I128 p)
  let y ← lift (UScalar.hcast .I128 q)
  let i4 ← lift (core.num.U128.wrapping_add p q)
  let out ← halves i4
  let i5 ← lift (core.num.I128.wrapping_add x y)
  let i6 ← lift (IScalar.hcast .U128 i5)
  let v ← halves i6
  let s := alloc.vec.Vec.deref v
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
  let i7 ← lift (core.num.I128.wrapping_sub x y)
  let i8 ← lift (IScalar.hcast .U128 i7)
  let v1 ← halves i8
  let s1 := alloc.vec.Vec.deref v1
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out1 s1
  let i9 ← lift (core.num.I128.wrapping_mul x y)
  let i10 ← lift (IScalar.hcast .U128 i9)
  let v2 ← halves i10
  let s2 := alloc.vec.Vec.deref v2
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out2 s2
  let i11 ← lift (core.num.U128.leading_zeros p)
  let i12 ← lift (UScalar.cast .U64 i11)
  let out4 ← alloc.vec.Vec.push out3 i12
  let a1 ← lift (core.num.U128.to_le_bytes q)
  let s3 ← lift (Array.to_slice a1)
  widen out4 s3

/-- [model_test::c_checked_128]:
    Source: 'common/model-test/src/lib.rs' -/
def c_checked_128 (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let p ← wide i i1
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← Slice.index_usize a 3#usize
  let i4 ← i3 >>> 32#i32
  let q ← wide i2 i4
  let x ← lift (UScalar.hcast .I128 p)
  let y ← lift (UScalar.hcast .I128 q)
  let i5 ← Slice.index_usize a 2#usize
  let i6 ← i5 % 8#u64
  match i6 with
  | 0#uscalar => let i7 ← p + q
                 halves i7
  | 1#uscalar => let i7 ← p - q
                 halves i7
  | 2#uscalar =>
    let i7 ← Slice.index_usize a 3#usize
    let i8 ← lift (UScalar.cast .U128 i7)
    let i9 ← p * i8
    halves i9
  | 3#uscalar =>
    let i7 ← x + y
    let i8 ← lift (IScalar.hcast .U128 i7)
    halves i8
  | 4#uscalar =>
    let i7 ← x - y
    let i8 ← lift (IScalar.hcast .U128 i7)
    halves i8
  | 5#uscalar =>
    let i7 ← Slice.index_usize a 3#usize
    let i8 ← lift (UScalar.hcast .I64 i7)
    let i9 ← lift (IScalar.cast .I128 i8)
    let i10 ← x * i9
    let i11 ← lift (IScalar.hcast .U128 i10)
    halves i11
  | 6#uscalar =>
    let i7 ← Slice.index_usize a 3#usize
    let i8 ← lift (UScalar.hcast .I64 i7)
    let i9 ← lift (IScalar.cast .I128 i8)
    let i10 ← x / i9
    let i11 ← lift (IScalar.hcast .U128 i10)
    halves i11
  | _ =>
    let i7 ← Slice.index_usize a 3#usize
    let i8 ← lift (UScalar.cast .U128 i7)
    let i9 ← p % i8
    halves i9

/-- [model_test::c_wrapping_small]:
    Source: 'common/model-test/src/lib.rs' -/
def c_wrapping_small (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let x ← Slice.index_usize a 0#usize
  let y ← Slice.index_usize a 1#usize
  let i ← lift (UScalar.cast .U8 x)
  let i1 ← lift (UScalar.cast .U8 y)
  let i2 ← lift (core.num.U8.wrapping_add i i1)
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← lift (UScalar.cast .U8 x)
  let i5 ← lift (UScalar.cast .U8 y)
  let i6 ← lift (core.num.U8.wrapping_sub i4 i5)
  let i7 ← lift (UScalar.cast .U64 i6)
  let i8 ← lift (UScalar.cast .U8 x)
  let i9 ← lift (UScalar.cast .U8 y)
  let i10 ← lift (core.num.U8.saturating_add i8 i9)
  let i11 ← lift (UScalar.cast .U64 i10)
  let i12 ← lift (UScalar.cast .U8 x)
  let i13 ← lift (UScalar.cast .U8 y)
  let i14 ← lift (core.num.U8.saturating_sub i12 i13)
  let i15 ← lift (UScalar.cast .U64 i14)
  let i16 ← lift (UScalar.cast .U16 x)
  let i17 ← lift (UScalar.cast .U16 y)
  let i18 ← lift (core.num.U16.wrapping_sub i16 i17)
  let i19 ← lift (UScalar.cast .U64 i18)
  let i20 ← lift (UScalar.cast .U16 x)
  let i21 ← lift (UScalar.cast .U16 y)
  let i22 ← lift (core.num.U16.wrapping_mul i20 i21)
  let i23 ← lift (UScalar.cast .U64 i22)
  let i24 ← lift (UScalar.cast .U16 x)
  let i25 ← lift (UScalar.cast .U16 y)
  let i26 ← lift (core.num.U16.saturating_sub i24 i25)
  let i27 ← lift (UScalar.cast .U64 i26)
  let i28 ← lift (UScalar.hcast .I16 x)
  let i29 ← lift (UScalar.hcast .I16 y)
  let i30 ← lift (core.num.I16.wrapping_add i28 i29)
  let i31 ← lift (IScalar.hcast .U64 i30)
  let i32 ← lift (UScalar.hcast .I16 x)
  let i33 ← lift (UScalar.hcast .I16 y)
  let i34 ← lift (core.num.I16.wrapping_sub i32 i33)
  let i35 ← lift (IScalar.hcast .U64 i34)
  let i36 ← lift (UScalar.hcast .I16 x)
  let i37 ← lift (UScalar.hcast .I16 y)
  let i38 ← lift (core.num.I16.wrapping_mul i36 i37)
  let i39 ← lift (IScalar.hcast .U64 i38)
  let i40 ← lift (UScalar.cast .U32 x)
  let i41 ← lift (UScalar.cast .U32 y)
  let i42 ← lift (core.num.U32.wrapping_mul i40 i41)
  let i43 ← lift (UScalar.cast .U64 i42)
  let i44 ← lift (UScalar.cast .U32 x)
  let i45 ← lift (core.num.U32.leading_zeros i44)
  let i46 ← lift (UScalar.cast .U64 i45)
  let i47 ← lift (UScalar.hcast .I64 x)
  let i48 ← lift (UScalar.hcast .I64 y)
  let i49 ← lift (core.num.I64.wrapping_add i47 i48)
  let i50 ← lift (IScalar.hcast .U64 i49)
  let i51 ← lift (UScalar.hcast .I64 x)
  let i52 ← lift (UScalar.hcast .I64 y)
  let i53 ← lift (core.num.I64.wrapping_mul i51 i52)
  let i54 ← lift (IScalar.hcast .U64 i53)
  let i55 ← lift (UScalar.cast .Usize x)
  let i56 ← lift (UScalar.cast .Usize y)
  let i57 ← lift (core.num.Usize.wrapping_sub i55 i56)
  let i58 ← lift (UScalar.cast .U64 i57)
  let i59 ← lift (UScalar.cast .Usize x)
  let i60 ← lift (UScalar.cast .Usize y)
  let i61 ← lift (core.num.Usize.saturating_sub i59 i60)
  let i62 ← lift (UScalar.cast .U64 i61)
  let o ← lift (U64.checked_add x y)
  let i63 ← lift (core.option.Option.unwrap_or o 7#u64)
  let o1 ← lift (U64.checked_mul x y)
  let i64 ← lift (core.option.Option.unwrap_or o1 7#u64)
  let y1 ←
    lift (Std.Array.to_slice
      (Array.make 18#usize [
         i3, i7, i11, i15, i19, i23, i27, i31, i35, i39, i43, i46, i50, i54,
         i58, i62, i63, i64
         ] : Array Std.U64 18#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_more_ranges]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_more_ranges_loop0.body
  (iter : core.ops.range.Range Std.I32) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (IScalar.hcast .U64 j)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_more_ranges]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_more_ranges_loop0
  (iter : core.ops.range.Range Std.I32) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_more_ranges_loop0.body iter1 out1)
    (iter, out)

/-- [model_test::c_more_ranges]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_more_ranges_loop1.body
  (iter : core.ops.range.Range Std.U32) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (UScalar.cast .U64 j)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_more_ranges]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_more_ranges_loop1
  (iter : core.ops.range.Range Std.U32) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_more_ranges_loop1.body iter1 out1)
    (iter, out)

/-- [model_test::c_more_ranges]: loop body 2:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_more_ranges_loop2.body
  (iter : core.ops.range.Range Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done out)
  | some j => let out1 ← alloc.vec.Vec.push out j
              ok (cont (iter1, out1))

/-- [model_test::c_more_ranges]: loop 2:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_more_ranges_loop2
  (iter : core.ops.range.Range Std.U64) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_more_ranges_loop2.body iter1 out1)
    (iter, out)

/-- [model_test::c_more_ranges]:
    Source: 'common/model-test/src/lib.rs' -/
def c_more_ranges (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← lift (UScalar.hcast .I32 i)
  let i1 ← Slice.index_usize a 1#usize
  let y ← lift (UScalar.cast .U32 i1)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (UScalar.hcast .I32 i2)
  let i4 ← i3 % 4#i32
  let i5 ← lift (core.num.I32.saturating_add x i4)
  let out ←
    c_more_ranges_loop0 { start := x, «end» := i5 } (alloc.vec.Vec.new Std.U64)
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← lift (UScalar.cast .U32 i6)
  let i8 ← i7 % 4#u32
  let i9 ← lift (core.num.U32.saturating_add y i8)
  let out1 ← c_more_ranges_loop1 { start := y, «end» := i9 } out
  let i10 ← Slice.index_usize a 1#usize
  let i11 ← Slice.index_usize a 1#usize
  let i12 ← Slice.index_usize a 3#usize
  let i13 ← i12 % 4#u64
  let i14 ← lift (core.num.U64.saturating_add i11 i13)
  c_more_ranges_loop2 { start := i10, «end» := i14 } out1

/-- [model_test::c_more_conversions]:
    Source: 'common/model-test/src/lib.rs' -/
def c_more_conversions
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let zero ← core.default.DefaultArray.default 2#usize core.default.DefaultU32
  let i2 ← lift (core.convert.num.FromU8Bool.from (i1 = 1#u64))
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← lift (core.convert.num.FromU16Bool.from (i1 = 1#u64))
  let i5 ← lift (UScalar.cast .U64 i4)
  let i6 ← Slice.index_usize a 1#usize
  let i7 ← lift (UScalar.cast .U16 i6)
  let i8 ← lift (core.convert.num.FromU32U16.from i7)
  let i9 ← lift (UScalar.cast .U64 i8)
  let i10 ← Slice.index_usize a 1#usize
  let i11 ← lift (core.convert.num.FromU128U64.from i10)
  let i12 ← i11 <<< 1#i32
  let i13 ← i12 >>> 1#i32
  let i14 ← lift (UScalar.cast .U64 i13)
  let i15 ← Slice.index_usize a 1#usize
  let i16 ← lift (UScalar.cast .U8 i15)
  let i17 ← lift (core.convert.num.FromU128U8.from i16)
  let i18 ← lift (UScalar.cast .U64 i17)
  let i19 ← Array.index_usize zero 1#usize
  let i20 ← lift (UScalar.cast .U64 i19)
  let b ← core.default.DefaultBool.default
  let i21 ← lift (core.convert.num.FromU64Bool.from b)
  let r ← result a
  let b1 ← core.result.Result.is_ok r
  let i22 ← lift (core.convert.num.FromU64Bool.from b1)
  let y ←
    lift (Std.Array.to_slice
      (Array.make 8#usize [ i3, i5, i9, i14, i18, i20, i21, i22 ] : Array
      Std.U64 8#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_get_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def c_get_mut (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Std.U64)
      v ()
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 % 4#usize
  let (o, get_mut_back) ←
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) s1
      i2
  match o with
  | none => let s2 := get_mut_back none
            ok (index_mut_back s2)
  | some _ =>
    let x ← Slice.index_usize a 1#usize
    let s2 := get_mut_back (some x)
    ok (index_mut_back s2)

/-- [model_test::c_signed_ranges]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_signed_ranges_loop0.body
  (iter : core.ops.range.RangeInclusive Std.I32) (out : alloc.vec.Vec Std.U64)
  :
  Result (ControlFlow ((core.ops.range.RangeInclusive Std.I32) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (IScalar.hcast .U64 j)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_signed_ranges]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_signed_ranges_loop0
  (iter : core.ops.range.RangeInclusive Std.I32) (out : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_signed_ranges_loop0.body iter1 out1)
    (iter, out)

/-- [model_test::c_signed_ranges]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_signed_ranges_loop1.body
  (iter : core.ops.range.Range Std.I32) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (IScalar.hcast .U64 j)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [model_test::c_signed_ranges]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_signed_ranges_loop1
  (iter : core.ops.range.Range Std.I32) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_signed_ranges_loop1.body iter1 out1)
    (iter, out)

/-- [model_test::c_signed_ranges]:
    Source: 'common/model-test/src/lib.rs' -/
def c_signed_ranges (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← i % 3#u64
  let i2 ← lift (UScalar.hcast .I32 i1)
  let i3 ← core.num.I32.MAX - i2
  let iter ← core.ops.range.RangeInclusive.new i3 core.num.I32.MAX
  let out ← c_signed_ranges_loop0 iter (alloc.vec.Vec.new Std.U64)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.hcast .I32 i4)
  let i6 ← lift (i5 &&& 3#i32)
  let i7 ← -. i6
  c_signed_ranges_loop1 { start := i7, «end» := 2#i32 } out

/-- [model_test::c_checked_div]:
    Source: 'common/model-test/src/lib.rs' -/
def c_checked_div (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.hcast .I64 i2)
  let o ← lift (I64.checked_div i1 i3)
  let o1 ←
    match o with
    | none => ok none
    | some x => do
                let i4 ← lift (IScalar.hcast .U64 x)
                ok (some i4)
  opt o1

/-- [model_test::c_mixed_eq::{impl core::ops::function::FnOnce<(core::cmp::Ordering,), u64> for model_test::c_mixed_eq::{closure}}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_mixed_eq.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64.call_once
  (c : c_mixed_eq.closure) (tupled_args : Ordering) : Result Std.U64 := do
  order tupled_args

/-- Trait implementation: [model_test::c_mixed_eq::{impl core::ops::function::FnOnce<(core::cmp::Ordering,), u64> for model_test::c_mixed_eq::{closure}}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_mixed_eq.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64 :
  core.ops.function.FnOnce c_mixed_eq.closure Ordering Std.U64 := {
  call_once :=
    c_mixed_eq.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64.call_once
}

/-- [model_test::c_mixed_eq]:
    Source: 'common/model-test/src/lib.rs' -/
def c_mixed_eq (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 3#u64)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (i2 &&& 3#u64)
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← lift (i4 &&& 1#u64)
  let v ←
    if i5 = 1#u64
    then
      do
      let s ← lift (Array.to_slice (Array.make 2#usize [ i1, i3 ]))
      alloc.slice.Slice.to_vec core.clone.CloneU64 s
    else
      do
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
          { start := 4#usize }
      alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U64) v
      ()
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i1, i3 ]))
  let w ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
  let b ←
    Array.Insts.CoreCmpPartialEqSlice.eq core.cmp.PartialEqU64
      (Array.make 2#usize [ i1, i3 ]) s
  let i6 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ←
    Array.Insts.CoreCmpPartialEqSlice.ne core.cmp.PartialEqU64
      (Array.make 2#usize [ i1, i3 ]) s
  let i7 ← lift (core.convert.num.FromU64Bool.from b1)
  let b2 ←
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU64 s
      (Array.make 2#usize [ i1, i3 ])
  let i8 ← lift (core.convert.num.FromU64Bool.from b2)
  let b3 ←
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU64 s
      (Array.make 2#usize [ i1, i3 ])
  let i9 ← lift (core.convert.num.FromU64Bool.from b3)
  let b4 ←
    Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU64 s
      (Array.make 2#usize [ i1, i3 ])
  let i10 ← lift (core.convert.num.FromU64Bool.from b4)
  let b5 ← Slice.Insts.CoreCmpPartialEqVec.eq Global core.cmp.PartialEqU64 s w
  let i11 ← lift (core.convert.num.FromU64Bool.from b5)
  let b6 ←
    alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq Global core.cmp.PartialEqU64 v
      (Array.make 2#usize [ i1, i3 ])
  let i12 ← lift (core.convert.num.FromU64Bool.from b6)
  let b7 ←
    alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.eq Global core.cmp.PartialEqU64 w
      s
  let i13 ← lift (core.convert.num.FromU64Bool.from b7)
  let b8 ←
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.ne Global
      core.cmp.PartialEqU64 w s
  let i14 ← lift (core.convert.num.FromU64Bool.from b8)
  let i15 ← Slice.index_usize a 2#usize
  let i16 ← lift (i15 &&& 3#u64)
  let i17 ← Slice.index_usize a 3#usize
  let i18 ← lift (i17 &&& 3#u64)
  let o ←
    Array.Insts.CoreCmpPartialOrdArray.partial_cmp core.cmp.PartialOrdU64
      (Array.make 2#usize [ i1, i3 ]) (Array.make 2#usize [ i16, i18 ])
  let i19 ←
    core.option.Option.map_or
      c_mixed_eq.closure.Insts.CoreOpsFunctionFnOnceTupleOrderingU64 o 9#u64 ()
  let y ←
    lift (Std.Array.to_slice
      (Array.make 10#usize [ i6, i7, i8, i9, i10, i11, i12, i13, i14, i19 ] :
      Array Std.U64 10#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_option_eq]:
    Source: 'common/model-test/src/lib.rs' -/
def c_option_eq (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 1#u64)
  let x ← core.bool.Bool.then_some (i1 = 1#u64) i3
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (i4 &&& 1#u64)
  let i6 ← Slice.index_usize a 3#usize
  let i7 ← lift (i6 &&& 1#u64)
  let y ← core.bool.Bool.then_some (i5 = 1#u64) i7
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 x
      y
  let i8 ← lift (core.convert.num.FromU64Bool.from b)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i8 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_derived_order]:
    Source: 'common/model-test/src/lib.rs' -/
def c_derived_order (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let b ← core.cmp.PartialOrd.lt.trait_default Id.Insts.CoreCmpPartialOrdId i i1
  let i2 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ← core.cmp.PartialOrd.le.trait_default Id.Insts.CoreCmpPartialOrdId i i1
  let i3 ← lift (core.convert.num.FromU64Bool.from b1)
  let b2 ← core.cmp.PartialOrd.gt.trait_default Id.Insts.CoreCmpPartialOrdId i i1
  let i4 ← lift (core.convert.num.FromU64Bool.from b2)
  let b3 ← core.cmp.PartialOrd.ge.trait_default Id.Insts.CoreCmpPartialOrdId i i1
  let i5 ← lift (core.convert.num.FromU64Bool.from b3)
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i2, i3, i4, i5 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_small_calls]:
    Source: 'common/model-test/src/lib.rs' -/
def c_small_calls (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 1#usize
  let i1 ← Slice.index_usize a 2#usize
  let r ←
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneU64
      { start := i, «end» := i1 }
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← lift (i2 &&& 1#u64)
  let text1 ← if i3 = 1#u64
              then ok (Rust.toStr "")
              else ok (Rust.toStr "ab")
  let b ← core.str.Str.is_empty text1
  let i4 ← lift (core.convert.num.FromU64Bool.from b)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ r.start, r.end, i4 ] : Array
      Std.U64 3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i5 ← Slice.index_usize a 0#usize
  let i6 ← lift (i5 &&& 1#u64)
  let i7 ← Slice.index_usize a 1#usize
  let o ← core.bool.Bool.then_some (i6 = 1#u64) i7
  let o1 ← core.option.Option.unwrap_or_default Own.Insts.CoreDefaultDefault o
  let ret1 ← alloc.vec.Vec.push ret o1
  let r1 ← result a
  let o2 ← core.result.Result.err r1
  let v ← opt o2
  let s := alloc.vec.Vec.deref v
  let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret1 s
  let i8 ← Slice.index_usize a 3#usize
  let s1 ← core.slice.raw.from_ref i8
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 ret2 s1

/-- [model_test::c_append]:
    Source: 'common/model-test/src/lib.rs' -/
def c_append (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) a { «end» := 2#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let w ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
  let (v1, w1) ← alloc.vec.Vec.append Global v w
  let i := alloc.vec.Vec.len w1
  let i1 ← lift (UScalar.cast .U64 i)
  alloc.vec.Vec.push v1 i1

/-- [model_test::{impl core::cmp::PartialEq<model_test::Odd> for model_test::Odd}::ne]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Odd.Insts.CoreCmpPartialEqOdd.ne
  (self : Odd) (other : Odd) : Result Bool := do
  let i ← lift (self &&& 2#u64)
  let i1 ← lift (other &&& 2#u64)
  ok (i != i1)

/-- [model_test::{impl core::cmp::PartialEq<model_test::Odd> for model_test::Odd}::eq]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Odd.Insts.CoreCmpPartialEqOdd.eq
  (self : Odd) (other : Odd) : Result Bool := do
  let i ← lift (self &&& 1#u64)
  let i1 ← lift (other &&& 1#u64)
  ok (i = i1)

/-- Trait implementation: [model_test::{impl core::cmp::PartialEq<model_test::Odd> for model_test::Odd}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.Odd.Insts.CoreCmpPartialEqOdd : core.cmp.PartialEq Odd Odd := {
  eq := Odd.Insts.CoreCmpPartialEqOdd.eq
  ne := Odd.Insts.CoreCmpPartialEqOdd.ne
}

/-- [model_test::{impl core::clone::Clone for model_test::Odd}::clone]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Odd.Insts.CoreCloneClone.clone (self : Odd) : Result Odd := do
  let i ← lift (self ^^^ 5#u64)
  ok i

/-- Trait implementation: [model_test::{impl core::clone::Clone for model_test::Odd}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.Odd.Insts.CoreCloneClone : core.clone.Clone Odd := {
  clone := Odd.Insts.CoreCloneClone.clone
}

/-- [model_test::{impl core::cmp::PartialEq<model_test::Bits> for model_test::Bits}::eq]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Bits.Insts.CoreCmpPartialEqBits.eq
  (self : Bits) (other : Bits) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [model_test::{impl core::cmp::PartialEq<model_test::Bits> for model_test::Bits}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
impl_def Bits.Insts.CoreCmpPartialEqBits : core.cmp.PartialEq Bits Bits := {
  eq := Bits.Insts.CoreCmpPartialEqBits.eq
  ne := core.cmp.PartialEq.ne.trait_default Bits.Insts.CoreCmpPartialEqBits
}

/-- [model_test::{impl core::cmp::PartialOrd<model_test::Bits> for model_test::Bits}::partial_cmp]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Bits.Insts.CoreCmpPartialOrdBits.partial_cmp
  (self : Bits) (other : Bits) : Result (Option Ordering) := do
  let both ← lift (self &&& other)
  if self = other
  then ok (some Ordering.eq)
  else
    if both = self
    then ok (some Ordering.lt)
    else if both = other
         then ok (some Ordering.gt)
         else ok none

/-- Trait implementation: [model_test::{impl core::cmp::PartialOrd<model_test::Bits> for model_test::Bits}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
impl_def Bits.Insts.CoreCmpPartialOrdBits : core.cmp.PartialOrd Bits Bits := {
  partialEqInst := Bits.Insts.CoreCmpPartialEqBits
  partial_cmp := Bits.Insts.CoreCmpPartialOrdBits.partial_cmp
  lt := core.cmp.PartialOrd.lt.trait_default Bits.Insts.CoreCmpPartialOrdBits
  le := core.cmp.PartialOrd.le.trait_default Bits.Insts.CoreCmpPartialOrdBits
  gt := core.cmp.PartialOrd.gt.trait_default Bits.Insts.CoreCmpPartialOrdBits
  ge := core.cmp.PartialOrd.ge.trait_default Bits.Insts.CoreCmpPartialOrdBits
}

/-- [model_test::odds]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.odds_loop.body
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Odd) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (alloc.vec.Vec Odd))
    (alloc.vec.Vec Odd))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done out)
  | some x => let out1 ← alloc.vec.Vec.push out x
              ok (cont (iter1, out1))

/-- [model_test::odds]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def odds_loop
  (iter : core.slice.iter.Iter Std.U64) (out : alloc.vec.Vec Odd) :
  Result (alloc.vec.Vec Odd)
  := do
  loop
    (fun (iter1, out1) => odds_loop.body iter1 out1)
    (iter, out)

/-- [model_test::odds]:
    Source: 'common/model-test/src/lib.rs' -/
def odds (a : Slice Std.U64) : Result (alloc.vec.Vec Odd) := do
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a
  odds_loop iter (alloc.vec.Vec.new Odd)

/-- [model_test::small_map]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.small_map_loop.body
  (shift : Std.U64) (iter : core.slice.iter.Iter Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) ×
    (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global))
    (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done m)
  | some x =>
    let i ← x >>> shift
    let i1 ← lift (i &&& 3#u64)
    let i2 ← x >>> 8#i32
    let i3 ← lift (i2 &&& 1#u64)
    let (_, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m i1 i3
    ok (cont (iter1, m1))

/-- [model_test::small_map]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def small_map_loop
  (iter : core.slice.iter.Iter Std.U64) (shift : Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global) :
  Result (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  := do
  loop
    (fun (iter1, m1) => small_map_loop.body shift iter1 m1)
    (iter, m)

/-- [model_test::small_map]:
    Source: 'common/model-test/src/lib.rs' -/
def small_map
  (a : Slice Std.U64) (shift : Std.U64) :
  Result (alloc.collections.btree.map.BTreeMap Std.U64 Std.U64 Global)
  := do
  let m ← alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U64 Std.U64
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a
  small_map_loop iter shift m

/-- [model_test::odd_map]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.odd_map_loop.body
  (shift : Std.U64) (iter : core.slice.iter.Iter Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Odd Global) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) ×
    (alloc.collections.btree.map.BTreeMap Std.U64 Odd Global))
    (alloc.collections.btree.map.BTreeMap Std.U64 Odd Global))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done m)
  | some x =>
    let i ← lift (x &&& 15#u64)
    let i1 ← x >>> shift
    let i2 ← lift (i1 &&& 7#u64)
    let (_, m1) ←
      alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
        core.cmp.OrdU64 m i i2
    ok (cont (iter1, m1))

/-- [model_test::odd_map]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def odd_map_loop
  (iter : core.slice.iter.Iter Std.U64) (shift : Std.U64)
  (m : alloc.collections.btree.map.BTreeMap Std.U64 Odd Global) :
  Result (alloc.collections.btree.map.BTreeMap Std.U64 Odd Global)
  := do
  loop
    (fun (iter1, m1) => odd_map_loop.body shift iter1 m1)
    (iter, m)

/-- [model_test::odd_map]:
    Source: 'common/model-test/src/lib.rs' -/
def odd_map
  (a : Slice Std.U64) (shift : Std.U64) :
  Result (alloc.collections.btree.map.BTreeMap Std.U64 Odd Global)
  := do
  let m ← alloc.collections.btree.map.BTreeMapKVGlobal.new Std.U64 Odd
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a
  odd_map_loop iter shift m

/-- [model_test::c_box_ne]:
    Source: 'common/model-test/src/lib.rs' -/
def c_box_ne (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (UScalar.cast .U8 i2)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.cast .U8 i4)
  let i6 ← Slice.index_usize a 3#usize
  let i7 ← lift (UScalar.cast .U8 i6)
  let b ←
    Box.Insts.CoreCmpPartialEqBox.ne Global (Array.Insts.CoreCmpPartialEqArray
      2#usize core.cmp.PartialEqU8) (Array.make 2#usize [ i1, i3 ])
      (Array.make 2#usize [ i5, i7 ])
  let i8 ← lift (core.convert.num.FromU64Bool.from b)
  let i9 ← Slice.index_usize a 0#usize
  let i10 ← Slice.index_usize a 1#usize
  let b1 ←
    Box.Insts.CoreCmpPartialEqBox.ne Global Odd.Insts.CoreCmpPartialEqOdd i9
      i10
  let i11 ← lift (core.convert.num.FromU64Bool.from b1)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i8, i11 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_map_len]:
    Source: 'common/model-test/src/lib.rs' -/
def c_map_len (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let bm ← odd_map s 8#u64
  let i ←
    alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal bm
  let i1 ← lift (UScalar.cast .U64 i)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_map_clone]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_map_clone_loop.body
  (iter : alloc.collections.btree.map.Iter Std.U64 Odd)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((alloc.collections.btree.map.Iter Std.U64 Odd) ×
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

/-- [model_test::c_map_clone]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_map_clone_loop
  (iter : alloc.collections.btree.map.Iter Std.U64 Odd)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_map_clone_loop.body iter1 out1)
    (iter, out)

/-- [model_test::c_map_clone]:
    Source: 'common/model-test/src/lib.rs' -/
def c_map_clone (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let bm ← odd_map s 8#u64
  let m ←
    alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone
      core.clone.CloneU64 Odd.Insts.CoreCloneClone core.core.clone.CloneGlobal
      bm
  let iter ←
    alloc.collections.btree.map.BTreeMap.iter core.core.clone.CloneGlobal m
  c_map_clone_loop iter (alloc.vec.Vec.new Std.U64)

/-- [model_test::c_map_eq]:
    Source: 'common/model-test/src/lib.rs' -/
def c_map_eq (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let b ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let i := Slice.len b
  let k ← i / 8#usize
  let i1 := Slice.len b
  let h ← i1 / 2#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) b { «end» := k }
  let bm ← small_map s 0#u64
  let i2 ← 2#usize * k
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) b { start := k, «end» := i2 }
  let bm1 ← small_map s1 0#u64
  let b1 ←
    alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
      core.cmp.PartialEqU64 core.cmp.PartialEqU64 core.core.clone.CloneGlobal
      bm bm1
  let i3 ← lift (core.convert.num.FromU64Bool.from b1)
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) b { «end» := h }
  let bm2 ← small_map s2 0#u64
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) b { start := h }
  let bm3 ← small_map s3 0#u64
  let b2 ←
    alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
      core.cmp.PartialEqU64 core.cmp.PartialEqU64 core.core.clone.CloneGlobal
      bm2 bm3
  let i4 ← lift (core.convert.num.FromU64Bool.from b2)
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) b { «end» := k }
  let bm4 ← small_map s4 0#u64
  let s5 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) b { «end» := k }
  let bm5 ← small_map s5 2#u64
  let b3 ←
    alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
      core.cmp.PartialEqU64 core.cmp.PartialEqU64 core.core.clone.CloneGlobal
      bm4 bm5
  let i5 ← lift (core.convert.num.FromU64Bool.from b3)
  let s6 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) b { «end» := k }
  let bm6 ← small_map s6 0#u64
  let s7 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) b { «end» := h }
  let bm7 ← small_map s7 0#u64
  let b4 ←
    alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
      core.cmp.PartialEqU64 core.cmp.PartialEqU64 core.core.clone.CloneGlobal
      bm6 bm7
  let i6 ← lift (core.convert.num.FromU64Bool.from b4)
  let s8 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) b { «end» := k }
  let bm8 ← odd_map s8 8#u64
  let s9 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) b { «end» := k }
  let bm9 ← odd_map s9 9#u64
  let b5 ←
    alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
      core.cmp.PartialEqU64 Odd.Insts.CoreCmpPartialEqOdd
      core.core.clone.CloneGlobal bm8 bm9
  let i7 ← lift (core.convert.num.FromU64Bool.from b5)
  let y ←
    lift (Std.Array.to_slice (Array.make 5#usize [ i3, i4, i5, i6, i7 ] : Array
      Std.U64 5#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_map_debug]:
    Source: 'common/model-test/src/lib.rs' -/
def c_map_debug (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let i1 ← lift (i &&& 1#usize)
  let r ←
    if i1 = 1#usize
    then do
         let i2 ← Slice.index_usize a 0#usize
         ok (core.result.Result.Ok i2)
    else
      do
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
          { start := 4#usize }
      let bm ← small_map s 0#u64
      ok (core.result.Result.Err bm)
  let i2 ←
    core.result.Result.unwrap
      (alloc.collections.btree.map.BTreeMap.Insts.CoreFmtDebug
      core.fmt.DebugU64 core.fmt.DebugU64 core.core.clone.CloneGlobal) r
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_boxed_slice]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_boxed_slice_loop0.body
  (y : Slice Odd) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ← Slice.index_usize y i
    let out1 ← alloc.vec.Vec.push out o1
    ok (cont (iter1, out1))

/-- [model_test::c_boxed_slice]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_boxed_slice_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Slice Odd)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_boxed_slice_loop0.body y iter1 out1)
    (iter, out)

/-- [model_test::c_boxed_slice]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_boxed_slice_loop1.body
  (z : Slice Odd) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ← Slice.index_usize z i
    let out1 ← alloc.vec.Vec.push out o1
    ok (cont (iter1, out1))

/-- [model_test::c_boxed_slice]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_boxed_slice_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Slice Odd)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_boxed_slice_loop1.body z iter1 out1)
    (iter, out)

/-- [model_test::c_boxed_slice]:
    Source: 'common/model-test/src/lib.rs' -/
def c_boxed_slice (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let b ← bytes a
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8) b ()
  let x ←
    core.convert.IntoFrom.into (BoxSlice.Insts.CoreConvertFromShared0Slice
      core.clone.CloneU8) s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← odds s1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Odd) v ()
  let y ←
    BoxSlice.Insts.CoreConvertFromShared0Slice.from Odd.Insts.CoreCloneClone s2
  let z ←
    BoxSlice.Insts.CoreCloneClone.clone Odd.Insts.CoreCloneClone
      core.core.clone.CloneGlobal y
  let out ← widen (alloc.vec.Vec.new Std.U64) x
  let s3 ←
    BoxSlice.Insts.CoreCloneClone.clone core.clone.CloneU8
      core.core.clone.CloneGlobal x
  let out1 ← widen out s3
  let i := Slice.len y
  let out2 ← c_boxed_slice_loop0 { start := 0#usize, «end» := i } y out1
  let i1 := Slice.len z
  c_boxed_slice_loop1 { start := 0#usize, «end» := i1 } z out2

/-- [model_test::c_arc_eq]:
    Source: 'common/model-test/src/lib.rs' -/
def c_arc_eq (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← alloc.sync.Arc.new i
  let i1 ← Slice.index_usize a 1#usize
  let y ← alloc.sync.Arc.new i1
  let i2 ← Slice.index_usize a 0#usize
  let p ← alloc.sync.Arc.new i2
  let i3 ← Slice.index_usize a 1#usize
  let q ← alloc.sync.Arc.new i3
  let z ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone x
  let b ←
    alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq Global core.cmp.PartialEqU64 x
      y
  let i4 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ←
    alloc.sync.Arc.Insts.CoreCmpPartialEqArc.ne Global core.cmp.PartialEqU64 x
      y
  let i5 ← lift (core.convert.num.FromU64Bool.from b1)
  let b2 ←
    alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq Global core.cmp.PartialEqU64 x
      z
  let i6 ← lift (core.convert.num.FromU64Bool.from b2)
  let b3 ←
    alloc.sync.Arc.Insts.CoreCmpPartialEqArc.ne Global core.cmp.PartialEqU64 x
      z
  let i7 ← lift (core.convert.num.FromU64Bool.from b3)
  let b4 ←
    alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq Global
      Odd.Insts.CoreCmpPartialEqOdd p q
  let i8 ← lift (core.convert.num.FromU64Bool.from b4)
  let b5 ←
    alloc.sync.Arc.Insts.CoreCmpPartialEqArc.ne Global
      Odd.Insts.CoreCmpPartialEqOdd p q
  let i9 ← lift (core.convert.num.FromU64Bool.from b5)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 6#usize [ i4, i5, i6, i7, i8, i9 ] :
      Array Std.U64 6#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_triples]:
    Source: 'common/model-test/src/lib.rs' -/
def c_triples (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← lift (i1 &&& 1#u8)
  let i3 ← Slice.index_usize a 0#usize
  let i4 ← lift (UScalar.cast .U32 i3)
  let i5 ← i4 >>> 1#i32
  let i6 ← lift (i5 &&& 1#u32)
  let i7 ← Slice.index_usize a 2#usize
  let i8 ← Slice.index_usize a 1#usize
  let i9 ← lift (UScalar.cast .U8 i8)
  let i10 ← lift (i9 &&& 1#u8)
  let i11 ← Slice.index_usize a 1#usize
  let i12 ← lift (UScalar.cast .U32 i11)
  let i13 ← i12 >>> 1#i32
  let i14 ← lift (i13 &&& 1#u32)
  let i15 ← Slice.index_usize a 3#usize
  let b ←
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq core.cmp.PartialEqU8
      core.cmp.PartialEqU32 Odd.Insts.CoreCmpPartialEqOdd (i2, i6, i7) (i10,
      i14, i15)
  let i16 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ←
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqU8
      core.cmp.PartialEqU32 Odd.Insts.CoreCmpPartialEqOdd (i2, i6, i7) (i10,
      i14, i15)
  let i17 ← lift (core.convert.num.FromU64Bool.from b1)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i16, i17 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_option_cmp]:
    Source: 'common/model-test/src/lib.rs' -/
def c_option_cmp (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let i2 ← Slice.index_usize a 2#usize
  let x ← core.bool.Bool.then_some (i1 = 1#u64) i2
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (i3 &&& 1#u64)
  let i5 ← Slice.index_usize a 3#usize
  let y ← core.bool.Bool.then_some (i4 = 1#u64) i5
  let o ← core.option.Option.Insts.CoreCmpOrd.cmp core.cmp.OrdU64 x y
  let i6 ← order o
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_pair_ge]:
    Source: 'common/model-test/src/lib.rs' -/
def c_pair_ge (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 3#u64)
  let i2 ← Slice.index_usize a 2#usize
  let i3 ← lift (i2 &&& 3#u64)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (i4 &&& 3#u64)
  let i6 ← Slice.index_usize a 3#usize
  let i7 ← lift (i6 &&& 3#u64)
  let i8 ← Slice.index_usize a 0#usize
  let i9 ← Slice.index_usize a 2#usize
  let i10 ← Slice.index_usize a 1#usize
  let i11 ← Slice.index_usize a 3#usize
  let b ←
    Pair.Insts.CoreCmpPartialOrdPair.ge core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 (i8, i9) (i10, i11)
  let i12 ← lift (core.convert.num.FromU64Bool.from b)
  let b1 ←
    Pair.Insts.CoreCmpPartialOrdPair.ge Bits.Insts.CoreCmpPartialOrdBits
      Bits.Insts.CoreCmpPartialOrdBits (i1, i3) (i5, i7)
  let i13 ← lift (core.convert.num.FromU64Bool.from b1)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i12, i13 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_trailing_words]:
    Source: 'common/model-test/src/lib.rs' -/
def c_trailing_words (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← core.num.Usize.trailing_zeros i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.cast .U32 i4)
  let i6 ← core.num.U32.trailing_zeros i5
  let i7 ← lift (UScalar.cast .U64 i6)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i3, i7 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_saturating_pow]:
    Source: 'common/model-test/src/lib.rs' -/
def c_saturating_pow (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← i3 % 130#u32
  let i5 ← core.num.Usize.saturating_pow i1 i4
  let i6 ← lift (UScalar.cast .U64 i5)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_power_of_two]:
    Source: 'common/model-test/src/lib.rs' -/
def c_power_of_two (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let b ← core.num.U32.is_power_of_two i1
  let i2 ← lift (core.convert.num.FromU64Bool.from b)
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← lift (UScalar.cast .U32 i3)
  let i5 ← core.num.U32.ilog2 i4
  let i6 ← lift (UScalar.cast .U64 i5)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i2, i6 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_str_len]:
    Source: 'common/model-test/src/lib.rs' -/
def c_str_len (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 3#u64)
  let text1 ←
    match i1 with
    | 0#uscalar => ok (Rust.toStr "")
    | 1#uscalar => ok (Rust.toStr "a")
    | 2#uscalar => ok (Rust.toStr "label/ab")
    | _ => ok (Rust.toStr "a b c")
  let i2 ← core.str.Str.len text1
  let i3 ← lift (UScalar.cast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_sort_unstable]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_sort_unstable_loop.body
  (a : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (w : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let i1 := Slice.len a
    let i2 ← i % i1
    let i3 ← Slice.index_usize a i2
    let i4 ← lift (UScalar.cast .U64 i)
    let i5 ← i4 + 1#u64
    let i6 ← lift (core.num.U64.wrapping_mul i3 i5)
    let i7 ← Slice.index_usize a 2#usize
    let i8 ← lift (i7 &&& 63#u64)
    let i9 ← i6 >>> i8
    let w1 ← alloc.vec.Vec.push w i9
    ok (cont (iter1, w1))

/-- [model_test::c_sort_unstable]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_sort_unstable_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (w : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, w1) => c_sort_unstable_loop.body a iter1 w1)
    (iter, w)

/-- [model_test::c_sort_unstable]:
    Source: 'common/model-test/src/lib.rs' -/
def c_sort_unstable (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let s2 ← core.slice.Slice.sort_unstable core.cmp.OrdU64 s1
  let v1 := deref_mut_back s2
  let w ←
    c_sort_unstable_loop { start := 0#usize, «end» := 40#usize } a
      (alloc.vec.Vec.new Std.U64)
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut w)
  let s4 ← core.slice.Slice.sort_unstable core.cmp.OrdU64 s3
  let w1 := deref_mut_back1 s4
  let s5 := alloc.vec.Vec.deref w1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 s5

/-- [model_test::{impl core::cmp::PartialEq<model_test::Next> for model_test::Next}::eq]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.Next.Insts.CoreCmpPartialEqNext.eq
  (self : Next) (other : Next) : Result Bool := do
  let i ← lift (self &&& 3#u64)
  let i1 ← lift (other &&& 3#u64)
  let i2 ← i1 + 1#u64
  ok (i = i2)

/-- Trait implementation: [model_test::{impl core::cmp::PartialEq<model_test::Next> for model_test::Next}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
impl_def Next.Insts.CoreCmpPartialEqNext : core.cmp.PartialEq Next Next := {
  eq := Next.Insts.CoreCmpPartialEqNext.eq
  ne := core.cmp.PartialEq.ne.trait_default Next.Insts.CoreCmpPartialEqNext
}

/-- [model_test::c_dedup]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_dedup_loop0.body
  (iter : core.slice.iter.Iter Std.U64) (w : alloc.vec.Vec Next) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (alloc.vec.Vec Next))
    (alloc.vec.Vec Next))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done w)
  | some x => let w1 ← alloc.vec.Vec.push w x
              ok (cont (iter1, w1))

/-- [model_test::c_dedup]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_dedup_loop0
  (iter : core.slice.iter.Iter Std.U64) (w : alloc.vec.Vec Next) :
  Result (alloc.vec.Vec Next)
  := do
  loop
    (fun (iter1, w1) => c_dedup_loop0.body iter1 w1)
    (iter, w)

/-- [model_test::c_dedup]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_dedup_loop1.body
  (w : alloc.vec.Vec Next) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Next) w i
    let v1 ← alloc.vec.Vec.push v n
    ok (cont (iter1, v1))

/-- [model_test::c_dedup]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_dedup_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (w : alloc.vec.Vec Next) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => c_dedup_loop1.body w iter1 v1)
    (iter, v)

/-- [model_test::c_dedup]:
    Source: 'common/model-test/src/lib.rs' -/
def c_dedup (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let v1 ← alloc.vec.Vec.dedup Global core.cmp.PartialEqU64 v
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter a
  let w ← c_dedup_loop0 iter (alloc.vec.Vec.new Next)
  let w1 ← alloc.vec.Vec.dedup Global Next.Insts.CoreCmpPartialEqNext w
  let v2 ← alloc.vec.Vec.push v1 99#u64
  let i := alloc.vec.Vec.len w1
  c_dedup_loop1 { start := 0#usize, «end» := i } v2 w1

/-- [model_test::c_vec_remove]:
    Source: 'common/model-test/src/lib.rs' -/
def c_vec_remove (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 7#u64)
  let i2 ← lift (UScalar.cast .Usize i1)
  let (x, v1) ← alloc.vec.Vec.remove Global v i2
  alloc.vec.Vec.push v1 x

/-- [model_test::c_vec_clear]:
    Source: 'common/model-test/src/lib.rs' -/
def c_vec_clear (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let v1 ← alloc.vec.Vec.clear Global v
  let i ← Slice.index_usize a 0#usize
  alloc.vec.Vec.push v1 i

/-- [model_test::c_as_flattened_mut]: loop body 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_as_flattened_mut_loop0.body
  (a : Slice Std.U64) (iter : core.slice.iter.Iter Std.U64)
  (rows : alloc.vec.Vec (Array Std.U64 3#usize)) :
  Result (ControlFlow ((core.slice.iter.Iter Std.U64) × (alloc.vec.Vec (Array
    Std.U64 3#usize))) (alloc.vec.Vec (Array Std.U64 3#usize)))
  := do
  let (o, iter1) ← core.slice.iter.IteratorSliceIter.next iter
  match o with
  | none => ok (done rows)
  | some x =>
    let i ← Slice.index_usize a 1#usize
    let i1 ← lift (x ^^^ 1#u64)
    let rows1 ←
      alloc.vec.Vec.push rows (Array.make 3#usize [ x, i, i1 ] : Array Std.U64
        3#usize)
    ok (cont (iter1, rows1))

/-- [model_test::c_as_flattened_mut]: loop 0:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_as_flattened_mut_loop0
  (iter : core.slice.iter.Iter Std.U64) (a : Slice Std.U64)
  (rows : alloc.vec.Vec (Array Std.U64 3#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 3#usize))
  := do
  loop
    (fun (iter1, rows1) => c_as_flattened_mut_loop0.body a iter1 rows1)
    (iter, rows)

/-- [model_test::c_as_flattened_mut]: loop body 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop_body]
def _root_.model_test.c_as_flattened_mut_loop1.body
  (rows : alloc.vec.Vec (Array Std.U64 3#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        3#usize)) rows i
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s
    ok (cont (iter1, out1))

/-- [model_test::c_as_flattened_mut]: loop 1:
    Source: 'common/model-test/src/lib.rs' -/
@[rust_loop]
def c_as_flattened_mut_loop1
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (Array Std.U64 3#usize)) (out : alloc.vec.Vec Std.U64)
  :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => c_as_flattened_mut_loop1.body rows iter1 out1)
    (iter, out)

/-- [model_test::c_as_flattened_mut]:
    Source: 'common/model-test/src/lib.rs' -/
def c_as_flattened_mut
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let iter ←
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s
  let rows ←
    c_as_flattened_mut_loop0 iter a (alloc.vec.Vec.new (Array Std.U64 3#usize))
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
  let (flat, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s1
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU64 flat
  let flat1 ← flip flat
  let i ← Slice.index_usize a 2#usize
  let i1 ← Slice.index_usize a 0#usize
  let i2 ← lift (i1 &&& 7#u64)
  let i3 ← lift (UScalar.cast .Usize i2)
  let flat2 ← Slice.update flat1 i3 i
  let s2 := as_flattened_mut_back flat2
  let rows1 := deref_mut_back s2
  let i4 := alloc.vec.Vec.len rows1
  let out1 ←
    c_as_flattened_mut_loop1 { start := 0#usize, «end» := i4 } rows1 out
  let none1 := Array.repeat 2#usize (Std.Array.empty Std.U64)
  let (s3, _) ← lift (Array.to_slice_mut none1)
  let (s4, _) ← core.slice.SliceArray.as_flattened_mut s3
  let i5 := Slice.len s4
  let i6 ← lift (UScalar.cast .U64 i5)
  alloc.vec.Vec.push out1 i6

/-- [model_test::c_slice_default]:
    Source: 'common/model-test/src/lib.rs' -/
def c_slice_default (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ← Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 1#u64)
  let s1 ←
    if i1 = 1#u64
    then
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
        { start := 4#usize }
    else ok s
  alloc.slice.Slice.to_vec core.clone.CloneU64 s1

/-- [model_test::c_zeroize_zeroizing]:
    Source: 'common/model-test/src/lib.rs' -/
def c_zeroize_zeroizing
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let x ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 2#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 2#usize [ i, i1 ])
  let i2 ← Slice.index_usize a 2#usize
  let y ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      Own.Insts.ZeroizeDefaultIsZeroes) i2
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let x1 ←
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      2#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) x
  let y1 ←
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      Own.Insts.ZeroizeDefaultIsZeroes) y
  let z1 ←
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      2#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) x1
  let i3 ← Array.index_usize a1 0#usize
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      2#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) x1
  let i4 ← Array.index_usize a2 1#usize
  let o ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
      Own.Insts.ZeroizeDefaultIsZeroes) y1
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z1
  let i5 := alloc.vec.Vec.len v1
  let i6 ← lift (UScalar.cast .U64 i5)
  let y2 ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i3, i4, o, i6 ] : Array
      Std.U64 4#usize))
  ok (alloc.slice.Slice.into_vec y2)

/-- [model_test::c_count_ones_size]:
    Source: 'common/model-test/src/lib.rs' -/
def c_count_ones_size
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← core.num.Usize.count_ones i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_neg_byte]:
    Source: 'common/model-test/src/lib.rs' -/
def c_neg_byte (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← core.num.U8.wrapping_neg i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_signed_from]:
    Source: 'common/model-test/src/lib.rs' -/
def c_signed_from (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← I128.Insts.CoreConvertFromU64.from i
  let w ← lift (IScalar.hcast .U128 i1)
  let i2 ← lift (UScalar.cast .U64 w)
  let i3 ← w >>> 64#i32
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← Slice.index_usize a 1#usize
  let i6 ← lift (UScalar.cast .U8 i5)
  let i7 ← I32.Insts.CoreConvertFromU8.from i6
  let i8 ← lift (IScalar.hcast .U64 i7)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i2, i4, i8 ] : Array Std.U64
      3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_shared_mul]:
    Source: 'common/model-test/src/lib.rs' -/
def c_shared_mul (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let x ← lift (UScalar.cast .Usize i)
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← Shared0Usize.Insts.CoreOpsArithMulUsizeUsize.mul x i2
  let i4 ← lift (UScalar.cast .U64 i3)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i4 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_abs_wide]:
    Source: 'common/model-test/src/lib.rs' -/
def c_abs_wide (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← wide i i1
  let i3 ← lift (UScalar.hcast .I128 i2)
  let i4 ← core.num.I128.abs i3
  let i5 ← lift (IScalar.hcast .U128 i4)
  halves i5

/-- [model_test::c_unsigned_abs_wide]:
    Source: 'common/model-test/src/lib.rs' -/
def c_unsigned_abs_wide
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← wide i i1
  let i3 ← lift (UScalar.hcast .I128 i2)
  let i4 ← core.num.I128.unsigned_abs i3
  halves i4

/-- [model_test::c_signed_from_short]:
    Source: 'common/model-test/src/lib.rs' -/
def c_signed_from_short
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← I64.Insts.CoreConvertFromU8.from i1
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.cast .U16 i4)
  let i6 ← I64.Insts.CoreConvertFromU16.from i5
  let i7 ← lift (IScalar.hcast .U64 i6)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i3, i7 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_reverse_more]:
    Source: 'common/model-test/src/lib.rs' -/
def c_reverse_more (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U16 i)
  let i2 ← core.num.U16.reverse_bits i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← core.num.U64.reverse_bits i4
  let i6 ← Slice.index_usize a 2#usize
  let i7 ← lift (UScalar.cast .Usize i6)
  let i8 ← core.num.Usize.reverse_bits i7
  let i9 ← lift (UScalar.cast .U64 i8)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i3, i5, i9 ] : Array Std.U64
      3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_pow_size]:
    Source: 'common/model-test/src/lib.rs' -/
def c_pow_size (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← i3 % 70#u32
  let i5 ← core.num.Usize.pow i1 i4
  let i6 ← lift (UScalar.cast .U64 i5)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i6 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_pow_wide]:
    Source: 'common/model-test/src/lib.rs' -/
def c_pow_wide (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 2#usize
  let i1 ← lift (i &&& 1#u64)
  let x ←
    if i1 = 1#u64
    then
      do
      let i2 ← Slice.index_usize a 0#usize
      let i3 ← Slice.index_usize a 3#usize
      wide i2 i3
    else do
         let i2 ← Slice.index_usize a 0#usize
         ok (UScalar.cast .U128 i2)
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← i3 % 140#u32
  let i5 ← core.num.U128.pow x i4
  halves i5

/-- [model_test::c_neg_short]:
    Source: 'common/model-test/src/lib.rs' -/
def c_neg_short (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U16 i)
  let i2 ← core.num.U16.wrapping_neg i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← Slice.index_usize a 1#usize
  let i5 ← lift (UScalar.hcast .I32 i4)
  let i6 ← core.num.I32.wrapping_abs i5
  let i7 ← lift (IScalar.hcast .U64 i6)
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i3, i7 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_isqrt_signed]:
    Source: 'common/model-test/src/lib.rs' -/
def c_isqrt_signed (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← core.num.I64.isqrt i1
  let i3 ← lift (IScalar.hcast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_trailing_signed]:
    Source: 'common/model-test/src/lib.rs' -/
def c_trailing_signed
  (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← core.num.I64.trailing_zeros i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i3 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_signed_bytes]:
    Source: 'common/model-test/src/lib.rs' -/
def c_signed_bytes (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let a1 ← lift (core.num.I64.to_le_bytes i1)
  let s ← lift (Array.to_slice a1)
  let out ← widen (alloc.vec.Vec.new Std.U64) s
  let i2 ← Slice.index_usize a 1#usize
  let i3 ← Slice.index_usize a 2#usize
  let i4 ← wide i2 i3
  let i5 ← lift (UScalar.hcast .I128 i4)
  let a2 ← lift (core.num.I128.to_le_bytes i5)
  let s1 ← lift (Array.to_slice a2)
  widen out s1

/-- [model_test::c_zeroize_tuples]:
    Source: 'common/model-test/src/lib.rs' -/
def c_zeroize_tuples (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ← Slice.index_usize a 0#usize
  let i3 ← Slice.index_usize a 1#usize
  let i4 ← Slice.index_usize a 2#usize
  let i5 ← lift (UScalar.cast .U8 i4)
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let x ←
    Pair.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      Own.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) (i, i1)
  let y ←
    TupleABCD.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
      Own.Insts.ZeroizeDefaultIsZeroes) (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) (i2, i3, i5,
      v)
  let (o, i6) := x
  let (i7, o1, i8, v1) := y
  let i9 ← lift (UScalar.cast .U64 i8)
  let i10 := alloc.vec.Vec.len v1
  let i11 ← lift (UScalar.cast .U64 i10)
  let y1 ←
    lift (Std.Array.to_slice (Array.make 6#usize [ o, i6, i7, o1, i9, i11 ] :
      Array Std.U64 6#usize))
  ok (alloc.slice.Slice.into_vec y1)

/-- [model_test::c_default_triple]:
    Source: 'common/model-test/src/lib.rs' -/
def c_default_triple (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let (o, i, b) ←
    TupleVUT.Insts.CoreDefaultDefault.default Own.Insts.CoreDefaultDefault
      core.default.DefaultU64 Bool.Insts.CoreDefaultDefault
  let i1 ← Slice.index_usize a 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← lift (core.convert.num.FromU64Bool.from b)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ o, i2, i3 ] : Array Std.U64
      3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_reserve_exact]:
    Source: 'common/model-test/src/lib.rs' -/
def c_reserve_exact (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let i ← Slice.index_usize a 0#usize
  let i1 ← lift (i &&& 255#u64)
  let i2 ← lift (UScalar.cast .Usize i1)
  let v1 ← alloc.vec.Vec.reserve_exact Global v i2
  let i3 ← Slice.index_usize a 1#usize
  alloc.vec.Vec.push v1 i3

/-- [model_test::c_spare_capacity]:
    Source: 'common/model-test/src/lib.rs' -/
def c_spare_capacity (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len a
  let i1 ← Slice.index_usize a 0#usize
  let i2 ← lift (i1 &&& 7#u64)
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← i + i3
  let v := alloc.vec.Vec.with_capacity Std.U64 i4
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v s
  let (s1, spare_capacity_mut_back) ←
    alloc.vec.Vec.spare_capacity_mut Global v1
  let s2 ← SliceMaybeUninit.Insts.ZeroizeZeroize.zeroize s1
  let v2 := spare_capacity_mut_back s2
  let i5 ← Slice.index_usize a 1#usize
  alloc.vec.Vec.push v2 i5

/-- [model_test::c_array_from_vec]:
    Source: 'common/model-test/src/lib.rs' -/
def c_array_from_vec (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
      { start := 4#usize }
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let r ← Array.Insts.CoreConvertTryFromVecVec.try_from Global 2#usize v
  match r with
  | core.result.Result.Ok x =>
    let i ← Array.index_usize x 1#usize
    let i1 ← Array.index_usize x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ i, i1 ] : Array Std.U64
        2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | core.result.Result.Err v1 => ok v1

/-- [model_test::c_nonzero_min]:
    Source: 'common/model-test/src/lib.rs' -/
def c_nonzero_min (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let nz ← core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN
  let i ←
    core.num.nonzero.NonZero.get
      U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner nz
  let i1 ← Slice.index_usize a 0#usize
  let i2 ← lift (i ^^^ i1)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.U64
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_arc_from_box]:
    Source: 'common/model-test/src/lib.rs' -/
def c_arc_from_box (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let x ←
    alloc.sync.Arc.Insts.CoreConvertFromBox.from Global
      (Array.make 2#usize [ i, i1 ] : Array Std.U64 2#usize)
  let a1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global x
  let i2 ← Array.index_usize a1 1#usize
  let a2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global x
  let i3 ← Array.index_usize a2 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ i2, i3 ] : Array Std.U64
      2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_select_nth]:
    Source: 'common/model-test/src/lib.rs' -/
def c_select_nth (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 a
  let i ← Slice.index_usize a 0#usize
  let i1 ← i % 9#u64
  let n ← lift (UScalar.cast .Usize i1)
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
  let ((low, x, high), select_nth_unstable_back) ←
    core.slice.Slice.select_nth_unstable core.cmp.OrdU64 s n
  let low1 ← core.slice.Slice.sort_unstable core.cmp.OrdU64 low
  let high1 ← core.slice.Slice.sort_unstable core.cmp.OrdU64 high
  let i2 := Slice.len low1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 := Slice.len high1
  let i5 ← lift (UScalar.cast .U64 i4)
  let low2 ← flip low1
  let x1 ← lift (x ^^^ 1#u64)
  let high2 ← flip high1
  let s1 := select_nth_unstable_back (low2, x1, high2)
  let v1 := deref_mut_back s1
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ i3, x, i5 ]))
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 v1 s2

/-- [model_test::c_once_lock::{impl core::ops::function::FnOnce<(), u64> for model_test::c_once_lock::{closure#2}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_once_lock.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_once_lock.closure_2) (_ : Unit) : Result Std.U64 := do
  Slice.index_usize c 2#usize

/-- Trait implementation: [model_test::c_once_lock::{impl core::ops::function::FnOnce<(), u64> for model_test::c_once_lock::{closure#2}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_once_lock.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_once_lock.closure_2 Unit Std.U64 := {
  call_once :=
    c_once_lock.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [model_test::c_once_lock::{impl core::ops::function::FnOnce<(), u64> for model_test::c_once_lock::{closure#1}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_once_lock.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_once_lock.closure_1) (_ : Unit) : Result Std.U64 := do
  let i ← Slice.index_usize c 0#usize
  ok (i ^^^ 1#u64)

/-- Trait implementation: [model_test::c_once_lock::{impl core::ops::function::FnOnce<(), u64> for model_test::c_once_lock::{closure#1}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_once_lock.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_once_lock.closure_1 Unit Std.U64 := {
  call_once :=
    c_once_lock.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [model_test::c_once_lock::{impl core::ops::function::FnOnce<(), u64> for model_test::c_once_lock::{closure}<'_0>}::call_once]:
    Source: 'common/model-test/src/lib.rs' -/
def _root_.model_test.c_once_lock.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
  (c : c_once_lock.closure) (_ : Unit) : Result Std.U64 := do
  let i ← Slice.index_usize c 0#usize
  ok (i ^^^ 1#u64)

/-- Trait implementation: [model_test::c_once_lock::{impl core::ops::function::FnOnce<(), u64> for model_test::c_once_lock::{closure}<'_0>}]
    Source: 'common/model-test/src/lib.rs' -/
@[reducible]
def _root_.model_test.c_once_lock.closure.Insts.CoreOpsFunctionFnOnceTupleU64 :
  core.ops.function.FnOnce c_once_lock.closure Unit Std.U64 := {
  call_once :=
    c_once_lock.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
}

/-- [model_test::c_once_lock]:
    Source: 'common/model-test/src/lib.rs' -/
def c_once_lock (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let cell ← std.sync.once_lock.OnceLock.new Std.U64
  let first ←
    std.sync.once_lock.OnceLock.get_or_init
      c_once_lock.closure.Insts.CoreOpsFunctionFnOnceTupleU64 cell a
  let i ← Slice.index_usize a 1#usize
  let full ← std.sync.once_lock.OnceLock.Insts.CoreConvertFrom.from i
  let i1 ←
    std.sync.once_lock.OnceLock.get_or_init
      c_once_lock.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64 cell a
  let i2 ←
    std.sync.once_lock.OnceLock.get_or_init
      c_once_lock.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64 full a
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ first, i1, i2 ] : Array
      Std.U64 3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::c_vec_of_branch]:
    Source: 'common/model-test/src/lib.rs' -/
def c_vec_of_branch (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let mu ← alloc.boxed.Box.new_uninit (Array Std.U64 1#usize)
  let i ← Slice.index_usize a 0#usize
  let i1 ← Slice.index_usize a 1#usize
  let i2 ←
    if i = i1
    then Slice.index_usize a 2#usize
    else Slice.index_usize a 3#usize
  let x ←
    alloc.boxed.BoxMaybeUninit.write Global mu (Array.make 1#usize [ i2 ] :
      Array Std.U64 1#usize)
  let y ← lift (Std.Array.to_slice x)
  ok (alloc.slice.Slice.into_vec y)

/-- [model_test::run]:
    Source: 'common/model-test/src/lib.rs' -/
def run
  (case : Std.U32) (a : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  match case with
  | 0#uscalar => c_then_some a
  | 1#uscalar => c_then a
  | 2#uscalar => c_option_try a
  | 3#uscalar => c_result_try a
  | 4#uscalar => c_is_ok_and a
  | 5#uscalar => c_unwrap_or a
  | 6#uscalar => c_result_ok a
  | 7#uscalar => c_map_err a
  | 8#uscalar => c_expect_unwrap a
  | 9#uscalar => c_u8_try_from a
  | 10#uscalar => c_usize_try_from a
  | 11#uscalar => c_u32_try_from a
  | 12#uscalar => c_contains a
  | 13#uscalar => c_contains_spent a
  | 14#uscalar => c_range_inclusive a
  | 15#uscalar => c_ranges a
  | 16#uscalar => c_slice_all a
  | 17#uscalar => c_slice_any a
  | 18#uscalar => c_range_any a
  | 19#uscalar => c_windows_all a
  | 20#uscalar => c_windows a
  | 21#uscalar => c_chunks a
  | 22#uscalar => c_chunks_large a
  | 23#uscalar => c_chunks_map_collect a
  | 24#uscalar => c_chunks_exact a
  | 25#uscalar => c_zip_enumerate a
  | 26#uscalar => c_position a
  | 27#uscalar => c_filter_map_collect a
  | 28#uscalar => c_array_into_iter a
  | 29#uscalar => c_split_first_chunk a
  | 30#uscalar => c_as_chunks a
  | 31#uscalar => c_as_flattened a
  | 32#uscalar => c_first_last a
  | 33#uscalar => c_split a
  | 34#uscalar => c_split_at_mut a
  | 35#uscalar => c_slice_index a
  | 36#uscalar => c_array_index_mut a
  | 37#uscalar => c_try_into_array a
  | 38#uscalar => c_iter_mut a
  | 39#uscalar => c_from_fn a
  | 40#uscalar => c_from_fn_order a
  | 41#uscalar => c_map_or a
  | 42#uscalar => c_option_calls a
  | 43#uscalar => c_sum_i64 a
  | 44#uscalar => c_sum_u128 a
  | 45#uscalar => c_sum_u64 a
  | 46#uscalar => c_reverse_bits a
  | 47#uscalar => c_abs a
  | 48#uscalar => c_wrapping_neg a
  | 49#uscalar => c_div_ceil a
  | 50#uscalar => c_black_box a
  | 51#uscalar => c_wrapping_i32 a
  | 52#uscalar => c_wrapping_unsigned a
  | 53#uscalar => c_saturating_checked a
  | 54#uscalar => c_min_max a
  | 55#uscalar => c_bits a
  | 56#uscalar => c_byte_orders a
  | 57#uscalar => c_casts a
  | 58#uscalar => c_add a
  | 59#uscalar => c_sub a
  | 60#uscalar => c_mul a
  | 61#uscalar => c_div_rem_signed a
  | 62#uscalar => c_div_rem_i32 a
  | 63#uscalar => c_div_rem_unsigned a
  | 64#uscalar => c_negate a
  | 65#uscalar => c_shift_left a
  | 66#uscalar => c_shift_right a
  | 67#uscalar => c_bitwise a
  | 68#uscalar => c_zeroize_values a
  | 69#uscalar => c_zeroize_containers a
  | 70#uscalar => c_zeroizing a
  | 71#uscalar => c_own_default a
  | 72#uscalar => c_choice_and a
  | 73#uscalar => c_bool_choice a
  | 74#uscalar => c_option_map a
  | 75#uscalar => c_more_calls a
  | 76#uscalar => c_bool_casts a
  | 77#uscalar => c_pair_ne a
  | 78#uscalar => c_equalities a
  | 79#uscalar => c_vec_order a
  | 80#uscalar => c_vec_calls a
  | 81#uscalar => c_arc a
  | 82#uscalar => c_map_numbers a
  | 83#uscalar => c_map_bytes a
  | 84#uscalar => c_ct_eq a
  | 85#uscalar => c_clones a
  | 86#uscalar => c_conversions a
  | 87#uscalar => c_nested_index_mut a
  | 88#uscalar => c_asserts a
  | 89#uscalar => c_step_by a
  | 90#uscalar => c_counts a
  | 91#uscalar => c_ilog2 a
  | 92#uscalar => c_next_power_of_two a
  | 93#uscalar => c_div_ceil_small a
  | 94#uscalar => c_signed a
  | 95#uscalar => c_pow a
  | 96#uscalar => c_pairs a
  | 97#uscalar => c_array_order a
  | 98#uscalar => c_defaults a
  | 99#uscalar => c_vec_ends a
  | 100#uscalar => c_result_calls a
  | 101#uscalar => c_and_then a
  | 102#uscalar => c_filter_map a
  | 103#uscalar => c_literal a
  | 104#uscalar => c_unsigned_abs a
  | 105#uscalar => c_try_from_slice a
  | 106#uscalar => c_sum_i32 a
  | 107#uscalar => c_sum_u16 a
  | 108#uscalar => c_sum_usize a
  | 109#uscalar => c_rem_euclid_i32 a
  | 110#uscalar => c_assert_eq a
  | 111#uscalar => c_clamp a
  | 112#uscalar => c_clamp_numbers a
  | 113#uscalar => c_div_euclid a
  | 114#uscalar => c_abs_i64 a
  | 115#uscalar => c_bool_ne a
  | 116#uscalar => c_as_mut a
  | 117#uscalar => c_zeroizing_more a
  | 118#uscalar => c_marks a
  | 119#uscalar => c_resize a
  | 120#uscalar => c_swap_reverse a
  | 121#uscalar => c_replace a
  | 122#uscalar => c_wrapping_128 a
  | 123#uscalar => c_checked_128 a
  | 124#uscalar => c_wrapping_small a
  | 125#uscalar => c_more_ranges a
  | 126#uscalar => c_more_conversions a
  | 127#uscalar => c_get_mut a
  | 128#uscalar => c_signed_ranges a
  | 129#uscalar => c_checked_div a
  | 130#uscalar => c_mixed_eq a
  | 131#uscalar => c_small_calls a
  | 132#uscalar => c_append a
  | 133#uscalar => c_option_eq a
  | 134#uscalar => c_derived_order a
  | 135#uscalar => c_box_ne a
  | 136#uscalar => c_map_len a
  | 137#uscalar => c_map_clone a
  | 138#uscalar => c_map_eq a
  | 139#uscalar => c_map_debug a
  | 140#uscalar => c_boxed_slice a
  | 141#uscalar => c_arc_eq a
  | 142#uscalar => c_triples a
  | 143#uscalar => c_option_cmp a
  | 144#uscalar => c_pair_ge a
  | 145#uscalar => c_isqrt a
  | 146#uscalar => c_zeroize_option a
  | 147#uscalar => c_isqrt_words a
  | 148#uscalar => c_signed_neg a
  | 149#uscalar => c_count_ones a
  | 150#uscalar => c_swap_remove a
  | 151#uscalar => c_slice_vec_ne a
  | 152#uscalar => c_trailing_words a
  | 153#uscalar => c_saturating_pow a
  | 154#uscalar => c_power_of_two a
  | 155#uscalar => c_str_len a
  | 156#uscalar => c_sort_unstable a
  | 157#uscalar => c_dedup a
  | 158#uscalar => c_vec_remove a
  | 159#uscalar => c_vec_clear a
  | 160#uscalar => c_as_flattened_mut a
  | 161#uscalar => c_slice_default a
  | 162#uscalar => c_zeroize_zeroizing a
  | 163#uscalar => c_try_reserve a
  | 164#uscalar => c_result_and a
  | 165#uscalar => c_vec_eq_more a
  | 166#uscalar => c_count_ones_size a
  | 167#uscalar => c_neg_byte a
  | 168#uscalar => c_signed_from a
  | 169#uscalar => c_shared_mul a
  | 170#uscalar => c_abs_wide a
  | 171#uscalar => c_unsigned_abs_wide a
  | 172#uscalar => c_signed_from_short a
  | 173#uscalar => c_reverse_more a
  | 174#uscalar => c_pow_size a
  | 175#uscalar => c_pow_wide a
  | 176#uscalar => c_neg_short a
  | 177#uscalar => c_isqrt_signed a
  | 178#uscalar => c_trailing_signed a
  | 179#uscalar => c_signed_bytes a
  | 180#uscalar => c_zeroize_tuples a
  | 181#uscalar => c_default_triple a
  | 182#uscalar => c_reserve_exact a
  | 183#uscalar => c_spare_capacity a
  | 184#uscalar => c_array_from_vec a
  | 185#uscalar => c_nonzero_min a
  | 186#uscalar => c_arc_from_box a
  | 187#uscalar => c_select_nth a
  | 188#uscalar => c_once_lock a
  | 189#uscalar => c_vec_of_branch a
  | _ => ok (alloc.vec.Vec.new Std.U64)

end model_test
