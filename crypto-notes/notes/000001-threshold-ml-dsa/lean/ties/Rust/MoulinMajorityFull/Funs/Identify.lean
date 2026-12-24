-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcVecMod
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Identify
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::identify::{impl core::clone::Clone for moulin_majority_full::identify::Column}::clone]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Column.Insts.CoreCloneClone.clone
  (self : identify.Column) : Result identify.Column := do
  match self with
  | identify.Column.P __self_0 =>
    let v ← alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone __self_0
    ok (identify.Column.P v)
  | identify.Column.Q __self_0 =>
    let v ← alloc.vec.CloneVec.clone field.Fq.Insts.CoreCloneClone __self_0
    ok (identify.Column.Q v)

/-- Trait implementation: [moulin_majority_full::identify::{impl core::clone::Clone for moulin_majority_full::identify::Column}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Column.Insts.CoreCloneClone : core.clone.Clone identify.Column
  := {
  clone := identify.Column.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::identify::{impl core::marker::StructuralPartialEq for moulin_majority_full::identify::Column}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Column.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq identify.Column := {
}

/-- [moulin_majority_full::identify::{impl core::cmp::PartialEq<moulin_majority_full::identify::Column> for moulin_majority_full::identify::Column}::eq]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Column.Insts.CoreCmpPartialEqColumn.eq
  (self : identify.Column) (other : identify.Column) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | identify.Column.P __self_0 =>
      match other with
      | identify.Column.P __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq field.Fp.Insts.CoreCmpPartialEqFp
          __self_0 __arg1_0
      | identify.Column.Q _ => fail panic
    | identify.Column.Q __self_0 =>
      match other with
      | identify.Column.P _ => fail panic
      | identify.Column.Q __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq field.Fq.Insts.CoreCmpPartialEqFq
          __self_0 __arg1_0
  else ok false

/-- Trait implementation: [moulin_majority_full::identify::{impl core::cmp::PartialEq<moulin_majority_full::identify::Column> for moulin_majority_full::identify::Column}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
impl_def identify.Column.Insts.CoreCmpPartialEqColumn : core.cmp.PartialEq
  identify.Column identify.Column := {
  eq := identify.Column.Insts.CoreCmpPartialEqColumn.eq
  ne := core.cmp.PartialEq.ne.trait_default
    identify.Column.Insts.CoreCmpPartialEqColumn
}

/-- [moulin_majority_full::identify::{impl core::cmp::Eq for moulin_majority_full::identify::Column}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Column.Insts.CoreCmpEq.assert_fields_are_eq
  (self : identify.Column) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::identify::{impl core::cmp::Eq for moulin_majority_full::identify::Column}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Column.Insts.CoreCmpEq : core.cmp.Eq identify.Column := {
  partialEqInst := identify.Column.Insts.CoreCmpPartialEqColumn
  assert_fields_are_eq := identify.Column.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::identify::{impl core::clone::Clone for moulin_majority_full::identify::Misfit}::clone]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Misfit.Insts.CoreCloneClone.clone
  (self : identify.Misfit) : Result identify.Misfit := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.parties
  let i ← lift (core.clone.impls.CloneUsize.clone self.degree)
  let v1 ←
    alloc.vec.CloneVec.clone identify.Column.Insts.CoreCloneClone self.values
  ok { parties := v, degree := i, values := v1 }

/-- Trait implementation: [moulin_majority_full::identify::{impl core::clone::Clone for moulin_majority_full::identify::Misfit}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Misfit.Insts.CoreCloneClone : core.clone.Clone identify.Misfit
  := {
  clone := identify.Misfit.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::identify::{impl core::marker::StructuralPartialEq for moulin_majority_full::identify::Misfit}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Misfit.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq identify.Misfit := {
}

/-- [moulin_majority_full::identify::{impl core::cmp::PartialEq<moulin_majority_full::identify::Misfit> for moulin_majority_full::identify::Misfit}::eq]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Misfit.Insts.CoreCmpPartialEqMisfit.eq
  (self : identify.Misfit) (other : identify.Misfit) : Result Bool := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.parties
      other.parties
  if b
  then
    if self.degree = other.degree
    then
      alloc.vec.partial_eq.PartialEqVec.eq
        identify.Column.Insts.CoreCmpPartialEqColumn self.values other.values
    else ok false
  else ok false

/-- Trait implementation: [moulin_majority_full::identify::{impl core::cmp::PartialEq<moulin_majority_full::identify::Misfit> for moulin_majority_full::identify::Misfit}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
impl_def identify.Misfit.Insts.CoreCmpPartialEqMisfit : core.cmp.PartialEq
  identify.Misfit identify.Misfit := {
  eq := identify.Misfit.Insts.CoreCmpPartialEqMisfit.eq
  ne := core.cmp.PartialEq.ne.trait_default
    identify.Misfit.Insts.CoreCmpPartialEqMisfit
}

/-- [moulin_majority_full::identify::{impl core::cmp::Eq for moulin_majority_full::identify::Misfit}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Misfit.Insts.CoreCmpEq.assert_fields_are_eq
  (self : identify.Misfit) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::identify::{impl core::cmp::Eq for moulin_majority_full::identify::Misfit}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Misfit.Insts.CoreCmpEq : core.cmp.Eq identify.Misfit := {
  partialEqInst := identify.Misfit.Insts.CoreCmpPartialEqMisfit
  assert_fields_are_eq := identify.Misfit.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::identify::{impl core::clone::Clone for moulin_majority_full::identify::Verdict}::clone]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Verdict.Insts.CoreCloneClone.clone
  (self : identify.Verdict) : Result identify.Verdict := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.cheaters
  let b ← lift (core.clone.impls.CloneBool.clone self.misfits)
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.suspects
  ok { cheaters := v, misfits := b, suspects := v1 }

/-- Trait implementation: [moulin_majority_full::identify::{impl core::clone::Clone for moulin_majority_full::identify::Verdict}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Verdict.Insts.CoreCloneClone : core.clone.Clone identify.Verdict
  := {
  clone := identify.Verdict.Insts.CoreCloneClone.clone
}

/-- [moulin_majority_full::identify::{impl core::default::Default for moulin_majority_full::identify::Verdict}::default]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Verdict.Insts.CoreDefaultDefault.default
  : Result identify.Verdict := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  let b ← core.default.DefaultBool.default
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  ok { cheaters := v, misfits := b, suspects := v1 }

/-- Trait implementation: [moulin_majority_full::identify::{impl core::default::Default for moulin_majority_full::identify::Verdict}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Verdict.Insts.CoreDefaultDefault : core.default.Default
  identify.Verdict := {
  default := identify.Verdict.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [moulin_majority_full::identify::{impl core::marker::StructuralPartialEq for moulin_majority_full::identify::Verdict}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Verdict.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq identify.Verdict := {
}

/-- [moulin_majority_full::identify::{impl core::cmp::PartialEq<moulin_majority_full::identify::Verdict> for moulin_majority_full::identify::Verdict}::eq]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Verdict.Insts.CoreCmpPartialEqVerdict.eq
  (self : identify.Verdict) (other : identify.Verdict) : Result Bool := do
  if self.misfits = other.misfits
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.cheaters
        other.cheaters
    if b
    then
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.suspects
        other.suspects
    else ok false
  else ok false

/-- Trait implementation: [moulin_majority_full::identify::{impl core::cmp::PartialEq<moulin_majority_full::identify::Verdict> for moulin_majority_full::identify::Verdict}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
impl_def identify.Verdict.Insts.CoreCmpPartialEqVerdict : core.cmp.PartialEq
  identify.Verdict identify.Verdict := {
  eq := identify.Verdict.Insts.CoreCmpPartialEqVerdict.eq
  ne := core.cmp.PartialEq.ne.trait_default
    identify.Verdict.Insts.CoreCmpPartialEqVerdict
}

/-- [moulin_majority_full::identify::{impl core::cmp::Eq for moulin_majority_full::identify::Verdict}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Verdict.Insts.CoreCmpEq.assert_fields_are_eq
  (self : identify.Verdict) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::identify::{impl core::cmp::Eq for moulin_majority_full::identify::Verdict}]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[reducible]
def _root_.moulin_majority_full.identify.Verdict.Insts.CoreCmpEq : core.cmp.Eq identify.Verdict := {
  partialEqInst := identify.Verdict.Insts.CoreCmpPartialEqVerdict
  assert_fields_are_eq := identify.Verdict.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::identify::zero]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.zero_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some k =>
    let t ← Slice.index_usize a k
    let t1 ← fieldScalarInst.ZERO
    let b ← fieldScalarInst.corecmpPartialEqInst.ne t t1
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority_full::identify::zero]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.zero_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (a : Slice F) :
  Result Bool
  := do
  loop
    (fun iter1 => identify.zero_loop.body fieldScalarInst a iter1)
    iter

/-- [moulin_majority_full::identify::zero]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.zero
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F) :
  Result Bool
  := do
  let i := Slice.len a
  identify.zero_loop fieldScalarInst { start := 0#usize, «end» := i } a

/-- [moulin_majority_full::identify::take]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.take_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (i : Std.Usize) (c : F)
  (m : Slice F) (iter : core.ops.range.Range Std.Usize) (rest : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some k =>
    let i1 ← i + k
    let t ← Slice.index_usize rest i1
    let t1 ← Slice.index_usize m k
    let t2 ← fieldScalarInst.coreopsarithMulInst.mul c t1
    let t3 ← fieldScalarInst.coreopsarithSubInst.sub t t2
    let i2 ← i + k
    let s ← Slice.update rest i2 t3
    ok (cont (iter1, s))

/-- [moulin_majority_full::identify::take]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.take_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (rest : Slice F) (i : Std.Usize)
  (c : F) (m : Slice F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, rest1) => identify.take_loop.body fieldScalarInst i c m iter1
      rest1)
    (iter, rest)

/-- [moulin_majority_full::identify::take]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.take
  {F : Type} (fieldScalarInst : field.Scalar F) (rest : Slice F)
  (i : Std.Usize) (c : F) (m : Slice F) :
  Result (Slice F)
  := do
  let i1 := Slice.len m
  identify.take_loop fieldScalarInst { start := 0#usize, «end» := i1 } rest i c
    m

/-- [moulin_majority_full::identify::divide]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.divide_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (m : Slice F) (d : Std.Usize)
  (rest : alloc.vec.Vec F) (quotient : alloc.vec.Vec F) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec F) × (alloc.vec.Vec F) × Std.Usize)
    ((alloc.vec.Vec F) × (alloc.vec.Vec F)))
  := do
  if i > 0#usize
  then
    let i1 ← i - 1#usize
    let i2 ← i1 + d
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) rest i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F)
        quotient i1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rest)
    let s1 ← identify.take fieldScalarInst s i1 c m
    let rest1 := deref_mut_back s1
    let quotient1 := index_mut_back c
    ok (cont (rest1, quotient1, i1))
  else ok (done (rest, quotient))

/-- [moulin_majority_full::identify::divide]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.divide_loop
  {F : Type} (fieldScalarInst : field.Scalar F) (m : Slice F) (d : Std.Usize)
  (rest : alloc.vec.Vec F) (quotient : alloc.vec.Vec F) (i : Std.Usize) :
  Result ((alloc.vec.Vec F) × (alloc.vec.Vec F))
  := do
  loop
    (fun (rest1, quotient1, i1) => identify.divide_loop.body fieldScalarInst m
      d rest1 quotient1 i1)
    (rest, quotient, i)

/-- [moulin_majority_full::identify::divide]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.divide
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F) (m : Slice F) :
  Result (Option (alloc.vec.Vec F))
  := do
  let i := Slice.len m
  let d ← i - 1#usize
  let i1 := Slice.len a
  if i1 <= d
  then
    let b ← identify.zero fieldScalarInst a
    if b
    then ok (some (alloc.vec.Vec.new F))
    else ok none
  else
    let rest ←
      alloc.slice.Slice.to_vec fieldScalarInst.coremarkerCopyInst.cloneInst a
    let i2 := Slice.len a
    let i3 ← i2 - d
    let t ← fieldScalarInst.ZERO
    let quotient ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i3
    let i4 := alloc.vec.Vec.len quotient
    let (rest1, quotient1) ←
      identify.divide_loop fieldScalarInst m d rest quotient i4
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F)
        rest1 { «end» := d }
    let b ← identify.zero fieldScalarInst s
    if b
    then ok (some quotient1)
    else ok none

/-- [moulin_majority_full::identify::less]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.less_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (row : Slice F) (m : F)
  (pivot : Slice F) (iter : core.ops.range.Range Std.Usize)
  (rest : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some k =>
    let t ← Slice.index_usize row k
    let t1 ← Slice.index_usize pivot k
    let t2 ← fieldScalarInst.coreopsarithMulInst.mul m t1
    let t3 ← fieldScalarInst.coreopsarithSubInst.sub t t2
    let rest1 ← alloc.vec.Vec.push rest t3
    ok (cont (iter1, rest1))

/-- [moulin_majority_full::identify::less]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.less_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (row : Slice F) (m : F)
  (pivot : Slice F) (rest : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rest1) => identify.less_loop.body fieldScalarInst row m pivot
      iter1 rest1)
    (iter, rest)

/-- [moulin_majority_full::identify::less]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.less
  {F : Type} (fieldScalarInst : field.Scalar F) (row : Slice F) (m : F)
  (pivot : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len row
  identify.less_loop fieldScalarInst { start := 0#usize, «end» := i } row m
    pivot (alloc.vec.Vec.new F)

/-- [moulin_majority_full::identify::scaled]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.scaled_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (row : Slice F) (m : F)
  (iter : core.ops.range.Range Std.Usize) (times : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done times)
  | some k =>
    let t ← Slice.index_usize row k
    let t1 ← fieldScalarInst.coreopsarithMulInst.mul t m
    let times1 ← alloc.vec.Vec.push times t1
    ok (cont (iter1, times1))

/-- [moulin_majority_full::identify::scaled]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.scaled_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (row : Slice F) (m : F)
  (times : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, times1) => identify.scaled_loop.body fieldScalarInst row m
      iter1 times1)
    (iter, times)

/-- [moulin_majority_full::identify::scaled]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.scaled
  {F : Type} (fieldScalarInst : field.Scalar F) (row : Slice F) (m : F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len row
  identify.scaled_loop fieldScalarInst { start := 0#usize, «end» := i } row m
    (alloc.vec.Vec.new F)

/-- [moulin_majority_full::identify::eliminated]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.eliminated_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (rows : Slice (alloc.vec.Vec F)) (r : Std.Usize) (c : Std.Usize)
  (pivot : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (cleared : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cleared)
  | some i =>
    if i = r
    then
      let v ←
        alloc.vec.CloneVec.clone fieldScalarInst.coremarkerCopyInst.cloneInst
          pivot
      let cleared1 ← alloc.vec.Vec.push cleared v
      ok (cont (iter1, cleared1))
    else
      let v ← Slice.index_usize rows i
      let s := alloc.vec.Vec.deref v
      let v1 ← Slice.index_usize rows i
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v1 c
      let s1 := alloc.vec.Vec.deref pivot
      let v2 ← identify.less fieldScalarInst s t s1
      let cleared1 ← alloc.vec.Vec.push cleared v2
      ok (cont (iter1, cleared1))

/-- [moulin_majority_full::identify::eliminated]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.eliminated_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (alloc.vec.Vec F))
  (r : Std.Usize) (c : Std.Usize) (pivot : alloc.vec.Vec F)
  (cleared : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, cleared1) => identify.eliminated_loop.body fieldScalarInst
      rows r c pivot iter1 cleared1)
    (iter, cleared)

/-- [moulin_majority_full::identify::eliminated]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.eliminated
  {F : Type} (fieldScalarInst : field.Scalar F)
  (rows : Slice (alloc.vec.Vec F)) (r : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  let v ← Slice.index_usize rows r
  let s := alloc.vec.Vec.deref v
  let v1 ← Slice.index_usize rows r
  let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v1 c
  let t1 ← fieldScalarInst.inv t
  let pivot ← identify.scaled fieldScalarInst s t1
  let i := Slice.len rows
  identify.eliminated_loop fieldScalarInst { start := 0#usize, «end» := i }
    rows r c pivot (alloc.vec.Vec.new (alloc.vec.Vec F))

/-- [moulin_majority_full::identify::lead]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.lead_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (rows : Slice (alloc.vec.Vec F)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => let i := Slice.len rows
            ok (done i)
  | some i =>
    let v ← Slice.index_usize rows i
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v c
    let t1 ← fieldScalarInst.ZERO
    let b ← fieldScalarInst.corecmpPartialEqInst.ne t t1
    if b
    then ok (done i)
    else ok (cont iter1)

/-- [moulin_majority_full::identify::lead]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.lead_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (alloc.vec.Vec F))
  (c : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun iter1 => identify.lead_loop.body fieldScalarInst rows c iter1)
    iter

/-- [moulin_majority_full::identify::lead]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.lead
  {F : Type} (fieldScalarInst : field.Scalar F)
  (rows : Slice (alloc.vec.Vec F)) (r : Std.Usize) (c : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len rows
  identify.lead_loop fieldScalarInst { start := r, «end» := i } rows c

/-- [moulin_majority_full::identify::solve]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.solve_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) (pivots : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    (alloc.vec.Vec F)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, pivots))
  | some c =>
    let r := alloc.vec.Vec.len pivots
    let s := alloc.vec.Vec.deref rows
    let p ← identify.lead fieldScalarInst s r c
    let i := alloc.vec.Vec.len rows
    if p < i
    then
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
      let s2 ← core.slice.Slice.swap s1 r p
      let rows1 := deref_mut_back s2
      let s3 := alloc.vec.Vec.deref rows1
      let rows2 ← identify.eliminated fieldScalarInst s3 r c
      let pivots1 ← alloc.vec.Vec.push pivots c
      ok (cont (iter1, rows2, pivots1))
    else ok (cont (iter1, rows, pivots))

/-- [moulin_majority_full::identify::solve]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.solve_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) (pivots : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec F)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, rows1, pivots1) => identify.solve_loop0.body fieldScalarInst
      iter1 rows1 pivots1)
    (iter, rows, pivots)

/-- [moulin_majority_full::identify::solve]: loop body 1:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.solve_loop1.body
  {F : Type} (rows : alloc.vec.Vec (alloc.vec.Vec F)) (unknowns : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some r =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        F)) rows r
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v unknowns
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pivots r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) x i
    let x1 := index_mut_back t
    ok (cont (iter1, x1))

/-- [moulin_majority_full::identify::solve]: loop 1:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.solve_loop1
  {F : Type} (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) (unknowns : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (x : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, x1) => identify.solve_loop1.body rows unknowns pivots iter1
      x1)
    (iter, x)

/-- [moulin_majority_full::identify::solve]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.solve
  {F : Type} (fieldScalarInst : field.Scalar F)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) (unknowns : Std.Usize) :
  Result (Option (alloc.vec.Vec F))
  := do
  let (rows1, pivots) ←
    identify.solve_loop0 fieldScalarInst
      { start := 0#usize, «end» := unknowns } rows (alloc.vec.Vec.new
      Std.Usize)
  let s := alloc.vec.Vec.deref rows1
  let i := alloc.vec.Vec.len pivots
  let i1 ← identify.lead fieldScalarInst s i unknowns
  let i2 := alloc.vec.Vec.len rows1
  if i1 < i2
  then ok none
  else
    let t ← fieldScalarInst.ZERO
    let x ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t
        unknowns
    let i3 := alloc.vec.Vec.len pivots
    let x1 ←
      identify.solve_loop1 { start := 0#usize, «end» := i3 } rows1 unknowns
        pivots x
    ok (some x1)

/-- [moulin_majority_full::identify::evaluate]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.evaluate_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F) (x : F) 
  (v : F) (k : Std.Usize) :
  Result (ControlFlow (F × Std.Usize) F)
  := do
  if k > 0#usize
  then
    let k1 ← k - 1#usize
    let t ← fieldScalarInst.coreopsarithMulInst.mul v x
    let t1 ← Slice.index_usize a k1
    let v1 ← fieldScalarInst.coreopsarithAddInst.add t t1
    ok (cont (v1, k1))
  else ok (done v)

/-- [moulin_majority_full::identify::evaluate]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.evaluate_loop
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F) (x : F) 
  (v : F) (k : Std.Usize) :
  Result F
  := do
  loop
    (fun (v1, k1) => identify.evaluate_loop.body fieldScalarInst a x v1 k1)
    (v, k)

/-- [moulin_majority_full::identify::evaluate]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.evaluate
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F) (x : F) :
  Result F
  := do
  let k := Slice.len a
  let v ← fieldScalarInst.ZERO
  identify.evaluate_loop fieldScalarInst a x v k

/-- [moulin_majority_full::identify::meets]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.meets_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F) (xs : Slice F)
  (ys : Slice F) (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let t ← Slice.index_usize xs i
    let t1 ← identify.evaluate fieldScalarInst a t
    let t2 ← Slice.index_usize ys i
    let b ← fieldScalarInst.corecmpPartialEqInst.eq t1 t2
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [moulin_majority_full::identify::meets]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.meets_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (a : Slice F) (xs : Slice F)
  (ys : Slice F) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => identify.meets_loop.body fieldScalarInst a xs ys
      iter1 count1)
    (iter, count)

/-- [moulin_majority_full::identify::meets]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.meets
  {F : Type} (fieldScalarInst : field.Scalar F) (a : Slice F) (xs : Slice F)
  (ys : Slice F) :
  Result Std.Usize
  := do
  let i := Slice.len xs
  identify.meets_loop fieldScalarInst { start := 0#usize, «end» := i } a xs ys
    0#usize

/-- [moulin_majority_full::identify::row]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.row_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (x : F)
  (iter : core.ops.range.Range Std.Usize) (powers : alloc.vec.Vec F)
  (power : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    F) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done powers)
  | some _ =>
    let powers1 ← alloc.vec.Vec.push powers power
    let power1 ← fieldScalarInst.coreopsarithMulInst.mul power x
    ok (cont (iter1, powers1, power1))

/-- [moulin_majority_full::identify::row]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.row_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (x : F) (powers : alloc.vec.Vec F)
  (power : F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, powers1, power1) => identify.row_loop0.body fieldScalarInst x
      iter1 powers1 power1)
    (iter, powers, power)

/-- [moulin_majority_full::identify::row]: loop body 1:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.row_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (y : F)
  (powers : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some k =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) powers k
    let t1 ← fieldScalarInst.coreopsarithMulInst.mul y t
    let t2 ← fieldScalarInst.coreopsarithNegInst.neg t1
    let row1 ← alloc.vec.Vec.push row t2
    ok (cont (iter1, row1))

/-- [moulin_majority_full::identify::row]: loop 1:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.row_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (y : F) (powers : alloc.vec.Vec F)
  (row : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1) => identify.row_loop1.body fieldScalarInst y powers
      iter1 row1)
    (iter, row)

/-- [moulin_majority_full::identify::row]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.row
  {F : Type} (fieldScalarInst : field.Scalar F) (x : F) (y : F) (e : Std.Usize)
  (q : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let power ← fieldScalarInst.ONE
  let powers ←
    identify.row_loop0 fieldScalarInst { start := 0#usize, «end» := q } x
      (alloc.vec.Vec.new F) power
  let row ←
    identify.row_loop1 fieldScalarInst { start := 0#usize, «end» := e } y
      powers (alloc.vec.Vec.new F)
  let s := alloc.vec.Vec.deref powers
  let row1 ←
    alloc.vec.Vec.extend_from_slice
      fieldScalarInst.coremarkerCopyInst.cloneInst row s
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) powers e
  let t1 ← fieldScalarInst.coreopsarithMulInst.mul y t
  alloc.vec.Vec.push row1 t1

/-- [moulin_majority_full::identify::decode]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.decode_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (xs : Slice F) (ys : Slice F)
  (errors : Std.Usize) (q : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let t ← Slice.index_usize xs i
    let t1 ← Slice.index_usize ys i
    let v ← identify.row fieldScalarInst t t1 errors q
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::identify::decode]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.decode_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (xs : Slice F) (ys : Slice F)
  (errors : Std.Usize) (q : Std.Usize) (rows : alloc.vec.Vec (alloc.vec.Vec F))
  :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) => identify.decode_loop.body fieldScalarInst xs ys
      errors q iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::identify::decode]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.decode
  {F : Type} (fieldScalarInst : field.Scalar F) (xs : Slice F) (ys : Slice F)
  (degree : Std.Usize) (errors : Std.Usize) :
  Result (Option (alloc.vec.Vec F))
  := do
  let n := Slice.len xs
  let i := Slice.len ys
  if i != n
  then ok none
  else
    let i1 ← degree + 1#usize
    let i2 ← 2#usize * errors
    let i3 ← i1 + i2
    if n < i3
    then ok none
    else
      let i4 ← errors + degree
      let q ← i4 + 1#usize
      let rows ←
        identify.decode_loop fieldScalarInst { start := 0#usize, «end» := n }
          xs ys errors q (alloc.vec.Vec.new (alloc.vec.Vec F))
      let i5 ← errors + q
      let o ← identify.solve fieldScalarInst rows i5
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F)
            val { «end» := errors }
        let locator ←
          alloc.slice.Slice.to_vec fieldScalarInst.coremarkerCopyInst.cloneInst
            s
        let t ← fieldScalarInst.ONE
        let locator1 ← alloc.vec.Vec.push locator t
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            F) val { start := errors }
        let s2 := alloc.vec.Vec.deref locator1
        let o1 ← identify.divide fieldScalarInst s1 s2
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s3 := alloc.vec.Vec.deref val1
          let i6 ← identify.meets fieldScalarInst s3 xs ys
          let i7 ← n - i6
          if i7 <= errors
          then ok (some val1)
          else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec F) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec F) residual

/-- [moulin_majority_full::identify::weighed]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.weighed_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (weights : Slice F)
  (ys : Slice F) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let t ← Slice.index_usize weights i
    let i1 ← Slice.index_usize places i
    let t1 ← Slice.index_usize ys i1
    let t2 ← fieldScalarInst.coreopsarithMulInst.mul t t1
    let sum1 ← fieldScalarInst.coreopsarithAddInst.add sum t2
    ok (cont (iter1, sum1))

/-- [moulin_majority_full::identify::weighed]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.weighed_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (weights : Slice F) (ys : Slice F)
  (places : Slice Std.Usize) (sum : F) :
  Result F
  := do
  loop
    (fun (iter1, sum1) => identify.weighed_loop.body fieldScalarInst weights ys
      places iter1 sum1)
    (iter, sum)

/-- [moulin_majority_full::identify::weighed]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.weighed
  {F : Type} (fieldScalarInst : field.Scalar F) (weights : Slice F)
  (ys : Slice F) (places : Slice Std.Usize) :
  Result F
  := do
  let sum ← fieldScalarInst.ZERO
  let i := Slice.len weights
  identify.weighed_loop fieldScalarInst { start := 0#usize, «end» := i }
    weights ys places sum

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Fit<F>}::holds_at]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.Fit.holds_at_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec F)) (ys : Slice F)
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some j =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        F)) v j
    let s := alloc.vec.Vec.deref v1
    let t ← identify.weighed fieldScalarInst s ys places
    let i1 ← i + j
    let i2 ← Slice.index_usize places i1
    let t1 ← Slice.index_usize ys i2
    let b ← fieldScalarInst.corecmpPartialEqInst.ne t t1
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Fit<F>}::holds_at]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.Fit.holds_at_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec F)) (ys : Slice F)
  (places : Slice Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => identify.Fit.holds_at_loop.body fieldScalarInst i v ys places
      iter1)
    iter

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Fit<F>}::holds_at]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Fit.holds_at
  {F : Type} (fieldScalarInst : field.Scalar F) (self : identify.Fit F)
  (ys : Slice F) (places : Slice Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.weights
  identify.Fit.holds_at_loop fieldScalarInst { start := 0#usize, «end» := i }
    self.base self.weights ys places

/-- [moulin_majority_full::identify::product]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.product_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (b : Slice F) (i : Std.Usize)
  (x : F) (iter : core.ops.range.Range Std.Usize) (p : F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × F) F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k =>
    if k != i
    then
      let t ← Slice.index_usize b k
      let t1 ← fieldScalarInst.coreopsarithSubInst.sub x t
      let p1 ← fieldScalarInst.coreopsarithMulInst.mul p t1
      ok (cont (iter1, p1))
    else ok (cont (iter1, p))

/-- [moulin_majority_full::identify::product]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.product_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (b : Slice F) (i : Std.Usize) 
  (x : F) (p : F) :
  Result F
  := do
  loop
    (fun (iter1, p1) => identify.product_loop.body fieldScalarInst b i x iter1
      p1)
    (iter, p)

/-- [moulin_majority_full::identify::product]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.product
  {F : Type} (fieldScalarInst : field.Scalar F) (b : Slice F) (i : Std.Usize)
  (x : F) :
  Result F
  := do
  let p ← fieldScalarInst.ONE
  let i1 := Slice.len b
  identify.product_loop fieldScalarInst { start := 0#usize, «end» := i1 } b i x
    p

/-- [moulin_majority_full::identify::weights_at]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.weights_at_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (b : Slice F)
  (inverse : Slice F) (x : F) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let t ← identify.product fieldScalarInst b i x
    let t1 ← Slice.index_usize inverse i
    let t2 ← fieldScalarInst.coreopsarithMulInst.mul t t1
    let weights1 ← alloc.vec.Vec.push weights t2
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::identify::weights_at]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.weights_at_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (b : Slice F) (inverse : Slice F)
  (x : F) (weights : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, weights1) => identify.weights_at_loop.body fieldScalarInst b
      inverse x iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::identify::weights_at]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.weights_at
  {F : Type} (fieldScalarInst : field.Scalar F) (b : Slice F)
  (inverse : Slice F) (x : F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len b
  identify.weights_at_loop fieldScalarInst { start := 0#usize, «end» := i } b
    inverse x (alloc.vec.Vec.new F)

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Fit<F>}::new]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.Fit.new_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (b : Slice F)
  (iter : core.ops.range.Range Std.Usize) (inverse : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inverse)
  | some i =>
    let t ← Slice.index_usize b i
    let t1 ← identify.product fieldScalarInst b i t
    let t2 ← fieldScalarInst.inv t1
    let inverse1 ← alloc.vec.Vec.push inverse t2
    ok (cont (iter1, inverse1))

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Fit<F>}::new]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.Fit.new_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (b : Slice F)
  (inverse : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, inverse1) => identify.Fit.new_loop0.body fieldScalarInst b
      iter1 inverse1)
    (iter, inverse)

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Fit<F>}::new]: loop body 1:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.Fit.new_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (xs : Slice F) (b : Slice F)
  (inverse : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some j =>
    let s := alloc.vec.Vec.deref inverse
    let t ← Slice.index_usize xs j
    let v ← identify.weights_at fieldScalarInst b s t
    let weights1 ← alloc.vec.Vec.push weights v
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Fit<F>}::new]: loop 1:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.Fit.new_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (xs : Slice F) (b : Slice F)
  (inverse : alloc.vec.Vec F) (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => identify.Fit.new_loop1.body fieldScalarInst xs b
      inverse iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Fit<F>}::new]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Fit.new
  {F : Type} (fieldScalarInst : field.Scalar F) (xs : Slice F)
  (degree : Std.Usize) :
  Result (identify.Fit F)
  := do
  let i := Slice.len xs
  let i1 ← degree + 1#usize
  let base ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let b ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      F) xs { «end» := base }
  let inverse ←
    identify.Fit.new_loop0 fieldScalarInst { start := 0#usize, «end» := base }
      b (alloc.vec.Vec.new F)
  let i2 := Slice.len xs
  let weights ←
    identify.Fit.new_loop1 fieldScalarInst { start := base, «end» := i2 } xs b
      inverse (alloc.vec.Vec.new (alloc.vec.Vec F))
  ok { base, weights }

/-- [moulin_majority_full::identify::point]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.point
  {F : Type} (fieldScalarInst : field.Scalar F) (party : Std.U8) :
  Result F
  := do
  let i ← lift (UScalar.hcast .I64 party)
  fieldScalarInst.small i

/-- [moulin_majority_full::identify::points_at]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.points_at_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (places : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (xs : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xs)
  | some k =>
    let i ← Slice.index_usize places k
    let i1 ← Slice.index_usize parties i
    let t ← identify.point fieldScalarInst i1
    let xs1 ← alloc.vec.Vec.push xs t
    ok (cont (iter1, xs1))

/-- [moulin_majority_full::identify::points_at]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.points_at_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (places : Slice Std.Usize) (xs : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, xs1) => identify.points_at_loop.body fieldScalarInst parties
      places iter1 xs1)
    (iter, xs)

/-- [moulin_majority_full::identify::points_at]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.points_at
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (places : Slice Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len places
  identify.points_at_loop fieldScalarInst { start := 0#usize, «end» := i }
    parties places (alloc.vec.Vec.new F)

/-- [moulin_majority_full::identify::first_misfit]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.first_misfit_loop.body
  (v : alloc.vec.Vec identify.Column) (places : Slice Std.Usize)
  (p : identify.Fit field.Fp) (q : identify.Fit field.Fq)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        identify.Column) v k
    let holds1 ←
      match c with
      | identify.Column.P v1 =>
        let s := alloc.vec.Vec.deref v1
        identify.Fit.holds_at field.Fp.Insts.Moulin_majority_fullFieldScalar p
          s places
      | identify.Column.Q v1 =>
        let s := alloc.vec.Vec.deref v1
        identify.Fit.holds_at field.Fq.Insts.Moulin_majority_fullFieldScalar q
          s places
    if holds1
    then ok (cont iter1)
    else ok (done o)

/-- [moulin_majority_full::identify::first_misfit]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.first_misfit_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec identify.Column)
  (places : Slice Std.Usize) (p : identify.Fit field.Fp)
  (q : identify.Fit field.Fq) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => identify.first_misfit_loop.body v places p q iter1)
    iter

/-- [moulin_majority_full::identify::first_misfit]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.first_misfit
  (misfit : identify.Misfit) (places : Slice Std.Usize) :
  Result (Option Std.Usize)
  := do
  let s := alloc.vec.Vec.deref misfit.parties
  let v ←
    identify.points_at field.Fp.Insts.Moulin_majority_fullFieldScalar s places
  let s1 := alloc.vec.Vec.deref v
  let p ←
    identify.Fit.new field.Fp.Insts.Moulin_majority_fullFieldScalar s1
      misfit.degree
  let s2 := alloc.vec.Vec.deref misfit.parties
  let v1 ←
    identify.points_at field.Fq.Insts.Moulin_majority_fullFieldScalar s2 places
  let s3 := alloc.vec.Vec.deref v1
  let q ←
    identify.Fit.new field.Fq.Insts.Moulin_majority_fullFieldScalar s3
      misfit.degree
  let i := alloc.vec.Vec.len misfit.values
  identify.first_misfit_loop { start := 0#usize, «end» := i } misfit.values
    places p q

/-- [moulin_majority_full::identify::values_at]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.values_at_loop.body
  {F : Type} (values : Slice F) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ys : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ys)
  | some k =>
    let i ← Slice.index_usize places k
    let t ← Slice.index_usize values i
    let ys1 ← alloc.vec.Vec.push ys t
    ok (cont (iter1, ys1))

/-- [moulin_majority_full::identify::values_at]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.values_at_loop
  {F : Type} (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (places : Slice Std.Usize) (ys : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, ys1) => identify.values_at_loop.body values places iter1 ys1)
    (iter, ys)

/-- [moulin_majority_full::identify::values_at]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.values_at
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F)
  (places : Slice Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len places
  identify.values_at_loop { start := 0#usize, «end» := i } values places
    (alloc.vec.Vec.new F)

/-- [moulin_majority_full::identify::off_at]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.off_at_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (points : Slice F) (a : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize) (off : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some i =>
    let s := alloc.vec.Vec.deref a
    let i1 ← Slice.index_usize parties i
    let t ← identify.point fieldScalarInst i1
    let t1 ← identify.evaluate fieldScalarInst s t
    let t2 ← Slice.index_usize points i
    let b ← fieldScalarInst.corecmpPartialEqInst.ne t1 t2
    if b
    then
      let i2 ← Slice.index_usize parties i
      let off1 ← alloc.vec.Vec.push off i2
      ok (cont (iter1, off1))
    else ok (cont (iter1, off))

/-- [moulin_majority_full::identify::off_at]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.off_at_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (points : Slice F) (off : alloc.vec.Vec Std.U8) (a : alloc.vec.Vec F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, off1) => identify.off_at_loop.body fieldScalarInst parties
      points a iter1 off1)
    (iter, off)

/-- [moulin_majority_full::identify::off_at]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.off_at
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (points : Slice F) (places : Slice Std.Usize) (f : Std.Usize)
  (need : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len places
  if i <= f
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let xs ← identify.points_at fieldScalarInst parties places
    let ys ← identify.values_at fieldScalarInst points places
    let s := alloc.vec.Vec.deref xs
    let s1 := alloc.vec.Vec.deref ys
    let i1 := Slice.len places
    let i2 ← i1 - f
    let i3 ← i2 - 1#usize
    let i4 ← i3 / 2#usize
    let o ← identify.decode fieldScalarInst s s1 f i4
    match o with
    | none => ok (alloc.vec.Vec.new Std.U8)
    | some a =>
      let s2 := alloc.vec.Vec.deref a
      let s3 := alloc.vec.Vec.deref xs
      let s4 := alloc.vec.Vec.deref ys
      let i5 ← identify.meets fieldScalarInst s2 s3 s4
      if i5 < need
      then ok (alloc.vec.Vec.new Std.U8)
      else
        let i6 := Slice.len parties
        identify.off_at_loop fieldScalarInst { start := 0#usize, «end» := i6 }
          parties points (alloc.vec.Vec.new Std.U8) a

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Column}::off]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Column.off
  (self : identify.Column) (parties : Slice Std.U8) (places : Slice Std.Usize)
  (f : Std.Usize) (need : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match self with
  | identify.Column.P v =>
    let s := alloc.vec.Vec.deref v
    identify.off_at field.Fp.Insts.Moulin_majority_fullFieldScalar parties s
      places f need
  | identify.Column.Q v =>
    let s := alloc.vec.Vec.deref v
    identify.off_at field.Fq.Insts.Moulin_majority_fullFieldScalar parties s
      places f need

/-- [moulin_majority_full::identify::paired]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.paired_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (s : Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done false)
  | some k =>
    let (i, _) ← Slice.index_usize pairs k
    if i = s
    then ok (done true)
    else
      let (_, i1) ← Slice.index_usize pairs k
      if i1 = s
      then ok (done true)
      else ok (cont iter1)

/-- [moulin_majority_full::identify::paired]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.paired_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice (Std.U8 × Std.U8))
  (s : Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => identify.paired_loop.body pairs s iter1)
    iter

/-- [moulin_majority_full::identify::paired]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.paired
  (pairs : Slice (Std.U8 × Std.U8)) (s : Std.U8) : Result Bool := do
  let i := Slice.len pairs
  identify.paired_loop { start := 0#usize, «end» := i } pairs s

/-- [moulin_majority_full::identify::unpaired]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.unpaired_loop.body
  (parties : Slice Std.U8) (places : Slice Std.Usize)
  (pairs : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some k =>
    let i ← Slice.index_usize places k
    let i1 ← Slice.index_usize parties i
    let b ← identify.paired pairs i1
    if b
    then ok (cont (iter1, kept))
    else
      let i2 ← Slice.index_usize places k
      let kept1 ← alloc.vec.Vec.push kept i2
      ok (cont (iter1, kept1))

/-- [moulin_majority_full::identify::unpaired]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.unpaired_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (places : Slice Std.Usize) (pairs : Slice (Std.U8 × Std.U8))
  (kept : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, kept1) => identify.unpaired_loop.body parties places pairs
      iter1 kept1)
    (iter, kept)

/-- [moulin_majority_full::identify::unpaired]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.unpaired
  (parties : Slice Std.U8) (places : Slice Std.Usize)
  (pairs : Slice (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len places
  identify.unpaired_loop { start := 0#usize, «end» := i } parties places pairs
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority_full::identify::lists]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.lists_loop.body
  (list : Slice Std.U8) (s : Std.U8) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done false)
  | some k =>
    let i ← Slice.index_usize list k
    if i = s
    then ok (done true)
    else ok (cont iter1)

/-- [moulin_majority_full::identify::lists]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.lists_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U8) (s : Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => identify.lists_loop.body list s iter1)
    iter

/-- [moulin_majority_full::identify::lists]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.lists (list : Slice Std.U8) (s : Std.U8) : Result Bool := do
  let i := Slice.len list
  identify.lists_loop { start := 0#usize, «end» := i } list s

/-- [moulin_majority_full::identify::live]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.live_loop.body
  (pairs : Slice (Std.U8 × Std.U8)) (cheaters : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U8 × Std.U8))) (alloc.vec.Vec (Std.U8 × Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some k =>
    let (i, _) ← Slice.index_usize pairs k
    let b ← identify.lists cheaters i
    if b
    then ok (cont (iter1, kept))
    else
      let (_, i1) ← Slice.index_usize pairs k
      let b1 ← identify.lists cheaters i1
      if b1
      then ok (cont (iter1, kept))
      else
        let p ← Slice.index_usize pairs k
        let kept1 ← alloc.vec.Vec.push kept p
        ok (cont (iter1, kept1))

/-- [moulin_majority_full::identify::live]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.live_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice (Std.U8 × Std.U8))
  (cheaters : Slice Std.U8) (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, kept1) => identify.live_loop.body pairs cheaters iter1 kept1)
    (iter, kept)

/-- [moulin_majority_full::identify::live]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.live
  (pairs : Slice (Std.U8 × Std.U8)) (cheaters : Slice Std.U8) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  let i := Slice.len pairs
  identify.live_loop { start := 0#usize, «end» := i } pairs cheaters
    (alloc.vec.Vec.new (Std.U8 × Std.U8))

/-- [moulin_majority_full::identify::unidentified]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.unidentified_loop.body
  (parties : Slice Std.U8) (cheaters : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some i =>
    let i1 ← Slice.index_usize parties i
    let b ← identify.lists cheaters i1
    if b
    then ok (cont (iter1, places))
    else let places1 ← alloc.vec.Vec.push places i
         ok (cont (iter1, places1))

/-- [moulin_majority_full::identify::unidentified]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.unidentified_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (cheaters : Slice Std.U8) (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1) => identify.unidentified_loop.body parties cheaters
      iter1 places1)
    (iter, places)

/-- [moulin_majority_full::identify::unidentified]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.unidentified
  (parties : Slice Std.U8) (cheaters : Slice Std.U8) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len parties
  identify.unidentified_loop { start := 0#usize, «end» := i } parties cheaters
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority_full::identify::unlisted]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.unlisted_loop.body
  (parties : Slice Std.U8) (list : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (kept : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some i =>
    let i1 ← Slice.index_usize parties i
    let b ← identify.lists list i1
    if b
    then ok (cont (iter1, kept))
    else
      let i2 ← Slice.index_usize parties i
      let kept1 ← alloc.vec.Vec.push kept i2
      ok (cont (iter1, kept1))

/-- [moulin_majority_full::identify::unlisted]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.unlisted_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (list : Slice Std.U8) (kept : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, kept1) => identify.unlisted_loop.body parties list iter1
      kept1)
    (iter, kept)

/-- [moulin_majority_full::identify::unlisted]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.unlisted
  (parties : Slice Std.U8) (list : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parties
  identify.unlisted_loop { start := 0#usize, «end» := i } parties list
    (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority_full::identify::{moulin_majority_full::identify::Column}::len]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.Column.len (self : identify.Column) : Result Std.Usize := do
  match self with
  | identify.Column.P v => ok (alloc.vec.Vec.len v)
  | identify.Column.Q v => ok (alloc.vec.Vec.len v)

/-- [moulin_majority_full::identify::whole]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.whole_loop.body
  (values : Slice identify.Column) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some k =>
    let c ← Slice.index_usize values k
    let i ← identify.Column.len c
    if i != count
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority_full::identify::whole]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.whole_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice identify.Column)
  (count : Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => identify.whole_loop.body values count iter1)
    iter

/-- [moulin_majority_full::identify::whole]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.whole
  (values : Slice identify.Column) (count : Std.Usize) : Result Bool := do
  let i := Slice.len values
  identify.whole_loop { start := 0#usize, «end» := i } values count

/-- [moulin_majority_full::identify::formed]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.formed_loop.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec identify.Column)
  (iter : core.ops.range.Range Std.Usize) (last : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let s := alloc.vec.Vec.deref v1
    let i := alloc.vec.Vec.len v
    let b ← identify.whole s i
    ok (done b)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    if i1 <= last
    then ok (done false)
    else
      let last1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
      ok (cont (iter1, last1))

/-- [moulin_majority_full::identify::formed]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.formed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec identify.Column) (last : Std.U8) :
  Result Bool
  := do
  loop
    (fun (iter1, last1) => identify.formed_loop.body v v1 iter1 last1)
    (iter, last)

/-- [moulin_majority_full::identify::formed]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.formed (misfit : identify.Misfit) : Result Bool := do
  let i := alloc.vec.Vec.len misfit.parties
  identify.formed_loop { start := 0#usize, «end» := i } misfit.parties
    misfit.values 0#u8

/-- [moulin_majority_full::identify::identify]: loop body 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.identify.identify_loop.body
  (misfit : identify.Misfit) (parties : alloc.vec.Vec Std.U8) (f : Std.Usize)
  (v : alloc.vec.Vec identify.Column) (pairs : Slice (Std.U8 × Std.U8))
  (narrow : Bool) (parties1 : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U8) (cheaters : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec Std.U8) × Bool × (alloc.vec.Vec Std.U8)))
  := do
  let s := alloc.vec.Vec.deref parties1
  let s1 := alloc.vec.Vec.deref cheaters
  let places ← identify.unidentified s s1
  let s2 := alloc.vec.Vec.deref places
  let o ← identify.first_misfit { parties, degree := f, values := v } s2
  match o with
  | none => ok (done (v2, false, v1))
  | some k =>
    let value ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        identify.Column) v k
    let s3 := alloc.vec.Vec.deref cheaters
    let x ← identify.live pairs s3
    let s4 := alloc.vec.Vec.deref parties1
    let s5 := alloc.vec.Vec.deref places
    let s6 := alloc.vec.Vec.deref x
    let y ← identify.unpaired s4 s5 s6
    let i ← 2#usize * misfit.degree
    let i1 ← i + 1#usize
    let i2 := alloc.vec.Vec.len cheaters
    let i3 := alloc.vec.Vec.len x
    let i4 ← i2 + i3
    let need ← lift (core.num.Usize.saturating_sub i1 i4)
    let s7 := alloc.vec.Vec.deref parties1
    let s8 := alloc.vec.Vec.deref y
    let v3 ← identify.Column.off value s7 s8 misfit.degree need
    let s9 := alloc.vec.Vec.deref v3
    let s10 := alloc.vec.Vec.deref cheaters
    let off ← identify.unlisted s9 s10
    let b ← alloc.vec.Vec.is_empty Global off
    if b
    then
      if narrow
      then
        let b1 ← alloc.vec.Vec.is_empty Global v2
        if b1
        then
          let s11 := alloc.vec.Vec.deref parties1
          let s12 := alloc.vec.Vec.deref parties1
          let s13 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let v4 ← identify.unidentified s12 s13
          let s14 := alloc.vec.Vec.deref v4
          let v5 ← identify.Column.off value s11 s14 misfit.degree 0#usize
          ok (done (v2, true, v5))
        else ok (done (v2, true, v1))
      else ok (done (v2, true, v1))
    else
      let s11 := alloc.vec.Vec.deref off
      let cheaters1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 cheaters s11
      let s12 := alloc.vec.Vec.deref off
      let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s12
      ok (cont (v4, cheaters1))

/-- [moulin_majority_full::identify::identify]: loop 0:
    Source: 'moulin/majority-full/src/identify.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.identify.identify_loop
  (misfit : identify.Misfit) (parties : alloc.vec.Vec Std.U8) (f : Std.Usize)
  (v : alloc.vec.Vec identify.Column) (pairs : Slice (Std.U8 × Std.U8))
  (narrow : Bool) (parties1 : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U8) (cheaters : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (v3, cheaters1) => identify.identify_loop.body misfit parties f v
      pairs narrow parties1 v2 v3 cheaters1)
    (v1, cheaters)

/-- [moulin_majority_full::identify::identify]:
    Source: 'moulin/majority-full/src/identify.rs' -/
def _root_.moulin_majority_full.identify.identify
  (misfit : identify.Misfit) (identified : Slice Std.U8)
  (pairs : Slice (Std.U8 × Std.U8)) (narrow : Bool) :
  Result identify.Verdict
  := do
  let b ← identify.formed misfit
  if b
  then
    let cheaters ← alloc.slice.Slice.to_vec core.clone.CloneU8 identified
    let (v, b1, v1) ←
      identify.identify_loop misfit misfit.parties misfit.degree misfit.values
        pairs narrow misfit.parties (alloc.vec.Vec.new Std.U8)
        (alloc.vec.Vec.new Std.U8) cheaters
    ok { cheaters := v, misfits := b1, suspects := v1 }
  else
    ok
      {
        cheaters := (alloc.vec.Vec.new Std.U8),
        misfits := false,
        suspects := (alloc.vec.Vec.new Std.U8)
      }

end moulin_majority_full
