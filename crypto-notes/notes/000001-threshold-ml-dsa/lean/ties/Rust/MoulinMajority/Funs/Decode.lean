-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
import Rust.MoulinMajority.Funs.AllocSrcVecMod
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::decode::lists]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.lists_loop.body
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

/-- [moulin_majority::decode::lists]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.lists_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U8) (s : Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => decode.lists_loop.body list s iter1)
    iter

/-- [moulin_majority::decode::lists]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.lists (list : Slice Std.U8) (s : Std.U8) : Result Bool := do
  let i := Slice.len list
  decode.lists_loop { start := 0#usize, «end» := i } list s

/-- [moulin_majority::decode::{impl core::clone::Clone for moulin_majority::decode::Column}::clone]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Column.Insts.CoreCloneClone.clone
  (self : decode.Column) : Result decode.Column := do
  match self with
  | decode.Column.P __self_0 =>
    let v ←
      alloc.vec.CloneVec.clone moulin_core.field.Fp.Insts.CoreCloneClone
        __self_0
    ok (decode.Column.P v)
  | decode.Column.Q __self_0 =>
    let v ←
      alloc.vec.CloneVec.clone moulin_core.field.Fq.Insts.CoreCloneClone
        __self_0
    ok (decode.Column.Q v)

/-- Trait implementation: [moulin_majority::decode::{impl core::clone::Clone for moulin_majority::decode::Column}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Column.Insts.CoreCloneClone : core.clone.Clone decode.Column := {
  clone := decode.Column.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::decode::{impl core::marker::StructuralPartialEq for moulin_majority::decode::Column}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Column.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq decode.Column := {
}

/-- [moulin_majority::decode::{impl core::cmp::PartialEq<moulin_majority::decode::Column> for moulin_majority::decode::Column}::eq]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Column.Insts.CoreCmpPartialEqColumn.eq
  (self : decode.Column) (other : decode.Column) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | decode.Column.P __self_0 =>
      match other with
      | decode.Column.P __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq
          moulin_core.field.Fp.Insts.CoreCmpPartialEqFp __self_0 __arg1_0
      | decode.Column.Q _ => fail panic
    | decode.Column.Q __self_0 =>
      match other with
      | decode.Column.P _ => fail panic
      | decode.Column.Q __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq
          moulin_core.field.Fq.Insts.CoreCmpPartialEqFq __self_0 __arg1_0
  else ok false

/-- Trait implementation: [moulin_majority::decode::{impl core::cmp::PartialEq<moulin_majority::decode::Column> for moulin_majority::decode::Column}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
impl_def decode.Column.Insts.CoreCmpPartialEqColumn : core.cmp.PartialEq
  decode.Column decode.Column := {
  eq := decode.Column.Insts.CoreCmpPartialEqColumn.eq
  ne := core.cmp.PartialEq.ne.trait_default
    decode.Column.Insts.CoreCmpPartialEqColumn
}

/-- [moulin_majority::decode::{impl core::cmp::Eq for moulin_majority::decode::Column}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Column.Insts.CoreCmpEq.assert_fields_are_eq
  (self : decode.Column) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority::decode::{impl core::cmp::Eq for moulin_majority::decode::Column}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Column.Insts.CoreCmpEq : core.cmp.Eq decode.Column := {
  partialEqInst := decode.Column.Insts.CoreCmpPartialEqColumn
  assert_fields_are_eq := decode.Column.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority::decode::{impl core::clone::Clone for moulin_majority::decode::Misfit}::clone]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Misfit.Insts.CoreCloneClone.clone
  (self : decode.Misfit) : Result decode.Misfit := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.parties
  let i ← lift (core.clone.impls.CloneUsize.clone self.degree)
  let v1 ←
    alloc.vec.CloneVec.clone decode.Column.Insts.CoreCloneClone self.values
  ok { parties := v, degree := i, values := v1 }

/-- Trait implementation: [moulin_majority::decode::{impl core::clone::Clone for moulin_majority::decode::Misfit}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Misfit.Insts.CoreCloneClone : core.clone.Clone decode.Misfit := {
  clone := decode.Misfit.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::decode::{impl core::marker::StructuralPartialEq for moulin_majority::decode::Misfit}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Misfit.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq decode.Misfit := {
}

/-- [moulin_majority::decode::{impl core::cmp::PartialEq<moulin_majority::decode::Misfit> for moulin_majority::decode::Misfit}::eq]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Misfit.Insts.CoreCmpPartialEqMisfit.eq
  (self : decode.Misfit) (other : decode.Misfit) : Result Bool := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.parties
      other.parties
  if b
  then
    if self.degree = other.degree
    then
      alloc.vec.partial_eq.PartialEqVec.eq
        decode.Column.Insts.CoreCmpPartialEqColumn self.values other.values
    else ok false
  else ok false

/-- Trait implementation: [moulin_majority::decode::{impl core::cmp::PartialEq<moulin_majority::decode::Misfit> for moulin_majority::decode::Misfit}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
impl_def decode.Misfit.Insts.CoreCmpPartialEqMisfit : core.cmp.PartialEq
  decode.Misfit decode.Misfit := {
  eq := decode.Misfit.Insts.CoreCmpPartialEqMisfit.eq
  ne := core.cmp.PartialEq.ne.trait_default
    decode.Misfit.Insts.CoreCmpPartialEqMisfit
}

/-- [moulin_majority::decode::{impl core::cmp::Eq for moulin_majority::decode::Misfit}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Misfit.Insts.CoreCmpEq.assert_fields_are_eq
  (self : decode.Misfit) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority::decode::{impl core::cmp::Eq for moulin_majority::decode::Misfit}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Misfit.Insts.CoreCmpEq : core.cmp.Eq decode.Misfit := {
  partialEqInst := decode.Misfit.Insts.CoreCmpPartialEqMisfit
  assert_fields_are_eq := decode.Misfit.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority::decode::{impl core::clone::Clone for moulin_majority::decode::Verdict}::clone]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Verdict.Insts.CoreCloneClone.clone
  (self : decode.Verdict) : Result decode.Verdict := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.names
  let b ← lift (core.clone.impls.CloneBool.clone self.misfits)
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.suspects
  ok { names := v, misfits := b, suspects := v1 }

/-- Trait implementation: [moulin_majority::decode::{impl core::clone::Clone for moulin_majority::decode::Verdict}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Verdict.Insts.CoreCloneClone : core.clone.Clone decode.Verdict := {
  clone := decode.Verdict.Insts.CoreCloneClone.clone
}

/-- [moulin_majority::decode::{impl core::fmt::Debug for moulin_majority::decode::Verdict}::fmt]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Verdict.Insts.CoreFmtDebug.fmt
  (self : decode.Verdict) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugU8) self.names
  let dyn1 := Dyn.mk _ core.fmt.DebugBool self.misfits
  let dyn2 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec core.fmt.DebugU8))
      self.suspects
  core.fmt.Formatter.debug_struct_field3_finish f (Rust.toStr "Verdict") (Rust.toStr
    "names") dyn (Rust.toStr "misfits") dyn1 (Rust.toStr "suspects") dyn2

/-- Trait implementation: [moulin_majority::decode::{impl core::fmt::Debug for moulin_majority::decode::Verdict}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Verdict.Insts.CoreFmtDebug : core.fmt.Debug decode.Verdict := {
  fmt := decode.Verdict.Insts.CoreFmtDebug.fmt
}

/-- [moulin_majority::decode::{impl core::default::Default for moulin_majority::decode::Verdict}::default]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Verdict.Insts.CoreDefaultDefault.default
  : Result decode.Verdict := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  let b ← core.default.DefaultBool.default
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U8
  ok { names := v, misfits := b, suspects := v1 }

/-- Trait implementation: [moulin_majority::decode::{impl core::default::Default for moulin_majority::decode::Verdict}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Verdict.Insts.CoreDefaultDefault : core.default.Default
  decode.Verdict := {
  default := decode.Verdict.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [moulin_majority::decode::{impl core::marker::StructuralPartialEq for moulin_majority::decode::Verdict}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Verdict.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq decode.Verdict := {
}

/-- [moulin_majority::decode::{impl core::cmp::PartialEq<moulin_majority::decode::Verdict> for moulin_majority::decode::Verdict}::eq]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Verdict.Insts.CoreCmpPartialEqVerdict.eq
  (self : decode.Verdict) (other : decode.Verdict) : Result Bool := do
  if self.misfits = other.misfits
  then
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.names
        other.names
    if b
    then
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.suspects
        other.suspects
    else ok false
  else ok false

/-- Trait implementation: [moulin_majority::decode::{impl core::cmp::PartialEq<moulin_majority::decode::Verdict> for moulin_majority::decode::Verdict}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
impl_def decode.Verdict.Insts.CoreCmpPartialEqVerdict : core.cmp.PartialEq
  decode.Verdict decode.Verdict := {
  eq := decode.Verdict.Insts.CoreCmpPartialEqVerdict.eq
  ne := core.cmp.PartialEq.ne.trait_default
    decode.Verdict.Insts.CoreCmpPartialEqVerdict
}

/-- [moulin_majority::decode::{impl core::cmp::Eq for moulin_majority::decode::Verdict}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Verdict.Insts.CoreCmpEq.assert_fields_are_eq
  (self : decode.Verdict) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority::decode::{impl core::cmp::Eq for moulin_majority::decode::Verdict}]
    Source: 'moulin/majority/src/decode.rs' -/
@[reducible]
def _root_.moulin_majority.decode.Verdict.Insts.CoreCmpEq : core.cmp.Eq decode.Verdict := {
  partialEqInst := decode.Verdict.Insts.CoreCmpPartialEqVerdict
  assert_fields_are_eq := decode.Verdict.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority::decode::zero]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.zero_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (a : Slice F) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some k =>
    let t ← Slice.index_usize a k
    let t1 ← moulin_corefieldScalarInst.ZERO
    let b ← moulin_corefieldScalarInst.corecmpPartialEqInst.ne t t1
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority::decode::zero]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.zero_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (a : Slice F) :
  Result Bool
  := do
  loop
    (fun iter1 => decode.zero_loop.body moulin_corefieldScalarInst a iter1)
    iter

/-- [moulin_majority::decode::zero]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.zero
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (a : Slice F) :
  Result Bool
  := do
  let i := Slice.len a
  decode.zero_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i }
    a

/-- [moulin_majority::decode::take]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.take_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (i : Std.Usize) (c : F) (m : Slice F) (iter : core.ops.range.Range Std.Usize)
  (rest : Slice F) :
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
    let t2 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul c t1
    let t3 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t t2
    let i2 ← i + k
    let s ← Slice.update rest i2 t3
    ok (cont (iter1, s))

/-- [moulin_majority::decode::take]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.take_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (rest : Slice F) (i : Std.Usize)
  (c : F) (m : Slice F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, rest1) => decode.take_loop.body moulin_corefieldScalarInst i c
      m iter1 rest1)
    (iter, rest)

/-- [moulin_majority::decode::take]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.take
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (rest : Slice F) (i : Std.Usize) (c : F) (m : Slice F) :
  Result (Slice F)
  := do
  let i1 := Slice.len m
  decode.take_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i1 }
    rest i c m

/-- [moulin_majority::decode::divide]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.divide_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (m : Slice F) (d : Std.Usize) (rest : alloc.vec.Vec F)
  (quotient : alloc.vec.Vec F) (i : Std.Usize) :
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
    let s1 ← decode.take moulin_corefieldScalarInst s i1 c m
    let rest1 := deref_mut_back s1
    let quotient1 := index_mut_back c
    ok (cont (rest1, quotient1, i1))
  else ok (done (rest, quotient))

/-- [moulin_majority::decode::divide]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.divide_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (m : Slice F) (d : Std.Usize) (rest : alloc.vec.Vec F)
  (quotient : alloc.vec.Vec F) (i : Std.Usize) :
  Result ((alloc.vec.Vec F) × (alloc.vec.Vec F))
  := do
  loop
    (fun (rest1, quotient1, i1) => decode.divide_loop.body
      moulin_corefieldScalarInst m d rest1 quotient1 i1)
    (rest, quotient, i)

/-- [moulin_majority::decode::divide]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.divide
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (a : Slice F) (m : Slice F) :
  Result (Option (alloc.vec.Vec F))
  := do
  let i := Slice.len m
  let d ← i - 1#usize
  let i1 := Slice.len a
  if i1 <= d
  then
    let b ← decode.zero moulin_corefieldScalarInst a
    if b
    then ok (some (alloc.vec.Vec.new F))
    else ok none
  else
    let rest ←
      alloc.slice.Slice.to_vec
        moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst a
    let i2 := Slice.len a
    let i3 ← i2 - d
    let t ← moulin_corefieldScalarInst.ZERO
    let quotient ←
      alloc.vec.from_elem
        moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst t i3
    let i4 := alloc.vec.Vec.len quotient
    let (rest1, quotient1) ←
      decode.divide_loop moulin_corefieldScalarInst m d rest quotient i4
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F)
        rest1 { «end» := d }
    let b ← decode.zero moulin_corefieldScalarInst s
    if b
    then ok (some quotient1)
    else ok none

/-- [moulin_majority::decode::less]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.less_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (row : Slice F) (m : F) (pivot : Slice F)
  (iter : core.ops.range.Range Std.Usize) (rest : alloc.vec.Vec F) :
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
    let t2 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul m t1
    let t3 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t t2
    let rest1 ← alloc.vec.Vec.push rest t3
    ok (cont (iter1, rest1))

/-- [moulin_majority::decode::less]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.less_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (row : Slice F) (m : F)
  (pivot : Slice F) (rest : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rest1) => decode.less_loop.body moulin_corefieldScalarInst row
      m pivot iter1 rest1)
    (iter, rest)

/-- [moulin_majority::decode::less]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.less
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (row : Slice F) (m : F) (pivot : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len row
  decode.less_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i }
    row m pivot (alloc.vec.Vec.new F)

/-- [moulin_majority::decode::scaled]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.scaled_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (row : Slice F) (m : F) (iter : core.ops.range.Range Std.Usize)
  (times : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done times)
  | some k =>
    let t ← Slice.index_usize row k
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t m
    let times1 ← alloc.vec.Vec.push times t1
    ok (cont (iter1, times1))

/-- [moulin_majority::decode::scaled]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.scaled_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (row : Slice F) (m : F)
  (times : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, times1) => decode.scaled_loop.body moulin_corefieldScalarInst
      row m iter1 times1)
    (iter, times)

/-- [moulin_majority::decode::scaled]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.scaled
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (row : Slice F) (m : F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len row
  decode.scaled_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } row m (alloc.vec.Vec.new F)

/-- [moulin_majority::decode::eliminated]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.eliminated_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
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
        alloc.vec.CloneVec.clone
          moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst pivot
      let cleared1 ← alloc.vec.Vec.push cleared v
      ok (cont (iter1, cleared1))
    else
      let v ← Slice.index_usize rows i
      let s := alloc.vec.Vec.deref v
      let v1 ← Slice.index_usize rows i
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v1 c
      let s1 := alloc.vec.Vec.deref pivot
      let v2 ← decode.less moulin_corefieldScalarInst s t s1
      let cleared1 ← alloc.vec.Vec.push cleared v2
      ok (cont (iter1, cleared1))

/-- [moulin_majority::decode::eliminated]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.eliminated_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (alloc.vec.Vec F))
  (r : Std.Usize) (c : Std.Usize) (pivot : alloc.vec.Vec F)
  (cleared : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, cleared1) => decode.eliminated_loop.body
      moulin_corefieldScalarInst rows r c pivot iter1 cleared1)
    (iter, cleared)

/-- [moulin_majority::decode::eliminated]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.eliminated
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (rows : Slice (alloc.vec.Vec F)) (r : Std.Usize) (c : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  let v ← Slice.index_usize rows r
  let s := alloc.vec.Vec.deref v
  let v1 ← Slice.index_usize rows r
  let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v1 c
  let t1 ← moulin_corefieldScalarInst.inv t
  let pivot ← decode.scaled moulin_corefieldScalarInst s t1
  let i := Slice.len rows
  decode.eliminated_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } rows r c pivot (alloc.vec.Vec.new
    (alloc.vec.Vec F))

/-- [moulin_majority::decode::lead]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.lead_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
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
    let t1 ← moulin_corefieldScalarInst.ZERO
    let b ← moulin_corefieldScalarInst.corecmpPartialEqInst.ne t t1
    if b
    then ok (done i)
    else ok (cont iter1)

/-- [moulin_majority::decode::lead]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.lead_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (rows : Slice (alloc.vec.Vec F))
  (c : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun iter1 => decode.lead_loop.body moulin_corefieldScalarInst rows c
      iter1)
    iter

/-- [moulin_majority::decode::lead]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.lead
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (rows : Slice (alloc.vec.Vec F)) (r : Std.Usize) (c : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len rows
  decode.lead_loop moulin_corefieldScalarInst { start := r, «end» := i } rows c

/-- [moulin_majority::decode::solve]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.solve_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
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
    let p ← decode.lead moulin_corefieldScalarInst s r c
    let i := alloc.vec.Vec.len rows
    if p < i
    then
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
      let s2 ← core.slice.Slice.swap s1 r p
      let rows1 := deref_mut_back s2
      let s3 := alloc.vec.Vec.deref rows1
      let rows2 ← decode.eliminated moulin_corefieldScalarInst s3 r c
      let pivots1 ← alloc.vec.Vec.push pivots c
      ok (cont (iter1, rows2, pivots1))
    else ok (cont (iter1, rows, pivots))

/-- [moulin_majority::decode::solve]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.solve_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) (pivots : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec F)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, rows1, pivots1) => decode.solve_loop0.body
      moulin_corefieldScalarInst iter1 rows1 pivots1)
    (iter, rows, pivots)

/-- [moulin_majority::decode::solve]: loop body 1:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.solve_loop1.body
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

/-- [moulin_majority::decode::solve]: loop 1:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.solve_loop1
  {F : Type} (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) (unknowns : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (x : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, x1) => decode.solve_loop1.body rows unknowns pivots iter1 x1)
    (iter, x)

/-- [moulin_majority::decode::solve]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.solve
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (rows : alloc.vec.Vec (alloc.vec.Vec F)) (unknowns : Std.Usize) :
  Result (Option (alloc.vec.Vec F))
  := do
  let (rows1, pivots) ←
    decode.solve_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := unknowns } rows (alloc.vec.Vec.new
      Std.Usize)
  let s := alloc.vec.Vec.deref rows1
  let i := alloc.vec.Vec.len pivots
  let i1 ← decode.lead moulin_corefieldScalarInst s i unknowns
  let i2 := alloc.vec.Vec.len rows1
  if i1 < i2
  then ok none
  else
    let t ← moulin_corefieldScalarInst.ZERO
    let x ←
      alloc.vec.from_elem
        moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst t unknowns
    let i3 := alloc.vec.Vec.len pivots
    let x1 ←
      decode.solve_loop1 { start := 0#usize, «end» := i3 } rows1 unknowns
        pivots x
    ok (some x1)

/-- [moulin_majority::decode::evaluate]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.evaluate_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (a : Slice F) (x : F) (v : F) (k : Std.Usize) :
  Result (ControlFlow (F × Std.Usize) F)
  := do
  if k > 0#usize
  then
    let k1 ← k - 1#usize
    let t ← moulin_corefieldScalarInst.coreopsarithMulInst.mul v x
    let t1 ← Slice.index_usize a k1
    let v1 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    ok (cont (v1, k1))
  else ok (done v)

/-- [moulin_majority::decode::evaluate]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.evaluate_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (a : Slice F) (x : F) (v : F) (k : Std.Usize) :
  Result F
  := do
  loop
    (fun (v1, k1) => decode.evaluate_loop.body moulin_corefieldScalarInst a x
      v1 k1)
    (v, k)

/-- [moulin_majority::decode::evaluate]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.evaluate
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (a : Slice F) (x : F) :
  Result F
  := do
  let k := Slice.len a
  let v ← moulin_corefieldScalarInst.ZERO
  decode.evaluate_loop moulin_corefieldScalarInst a x v k

/-- [moulin_majority::decode::meets]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.meets_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (a : Slice F) (xs : Slice F) (ys : Slice F)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let t ← Slice.index_usize xs i
    let t1 ← decode.evaluate moulin_corefieldScalarInst a t
    let t2 ← Slice.index_usize ys i
    let b ← moulin_corefieldScalarInst.corecmpPartialEqInst.eq t1 t2
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [moulin_majority::decode::meets]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.meets_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (a : Slice F) (xs : Slice F)
  (ys : Slice F) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => decode.meets_loop.body moulin_corefieldScalarInst a
      xs ys iter1 count1)
    (iter, count)

/-- [moulin_majority::decode::meets]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.meets
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (a : Slice F) (xs : Slice F) (ys : Slice F) :
  Result Std.Usize
  := do
  let i := Slice.len xs
  decode.meets_loop moulin_corefieldScalarInst { start := 0#usize, «end» := i }
    a xs ys 0#usize

/-- [moulin_majority::decode::row]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.row_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F) 
  (x : F) (iter : core.ops.range.Range Std.Usize) (powers : alloc.vec.Vec F)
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
    let power1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul power x
    ok (cont (iter1, powers1, power1))

/-- [moulin_majority::decode::row]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.row_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (x : F) (powers : alloc.vec.Vec F)
  (power : F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, powers1, power1) => decode.row_loop0.body
      moulin_corefieldScalarInst x iter1 powers1 power1)
    (iter, powers, power)

/-- [moulin_majority::decode::row]: loop body 1:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.row_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F) 
  (y : F) (powers : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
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
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul y t
    let t2 ← moulin_corefieldScalarInst.coreopsarithNegInst.neg t1
    let row1 ← alloc.vec.Vec.push row t2
    ok (cont (iter1, row1))

/-- [moulin_majority::decode::row]: loop 1:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.row_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (y : F) (powers : alloc.vec.Vec F)
  (row : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1) => decode.row_loop1.body moulin_corefieldScalarInst y
      powers iter1 row1)
    (iter, row)

/-- [moulin_majority::decode::row]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.row
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F) 
  (x : F) (y : F) (e : Std.Usize) (q : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let power ← moulin_corefieldScalarInst.ONE
  let powers ←
    decode.row_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := q } x (alloc.vec.Vec.new F) power
  let row ←
    decode.row_loop1 moulin_corefieldScalarInst
      { start := 0#usize, «end» := e } y powers (alloc.vec.Vec.new F)
  let s := alloc.vec.Vec.deref powers
  let row1 ←
    alloc.vec.Vec.extend_from_slice
      moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst row s
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) powers e
  let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul y t
  alloc.vec.Vec.push row1 t1

/-- [moulin_majority::decode::decode]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.decode_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (xs : Slice F) (ys : Slice F) (errors : Std.Usize) (q : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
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
    let v ← decode.row moulin_corefieldScalarInst t t1 errors q
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, rows1))

/-- [moulin_majority::decode::decode]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.decode_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (xs : Slice F) (ys : Slice F)
  (errors : Std.Usize) (q : Std.Usize) (rows : alloc.vec.Vec (alloc.vec.Vec F))
  :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, rows1) => decode.decode_loop.body moulin_corefieldScalarInst
      xs ys errors q iter1 rows1)
    (iter, rows)

/-- [moulin_majority::decode::decode]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.decode
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (xs : Slice F) (ys : Slice F) (degree : Std.Usize) (errors : Std.Usize) :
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
        decode.decode_loop moulin_corefieldScalarInst
          { start := 0#usize, «end» := n } xs ys errors q (alloc.vec.Vec.new
          (alloc.vec.Vec F))
      let i5 ← errors + q
      let o ← decode.solve moulin_corefieldScalarInst rows i5
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice F)
            val { «end» := errors }
        let locator ←
          alloc.slice.Slice.to_vec
            moulin_corefieldScalarInst.coremarkerCopyInst.cloneInst s
        let t ← moulin_corefieldScalarInst.ONE
        let locator1 ← alloc.vec.Vec.push locator t
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            F) val { start := errors }
        let s2 := alloc.vec.Vec.deref locator1
        let o1 ← decode.divide moulin_corefieldScalarInst s1 s2
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s3 := alloc.vec.Vec.deref val1
          let i6 ← decode.meets moulin_corefieldScalarInst s3 xs ys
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

/-- [moulin_majority::decode::weighed]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.weighed_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weights : Slice F) (ys : Slice F) (places : Slice Std.Usize)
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
    let t2 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t t1
    let sum1 ← moulin_corefieldScalarInst.coreopsarithAddInst.add sum t2
    ok (cont (iter1, sum1))

/-- [moulin_majority::decode::weighed]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.weighed_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (weights : Slice F) (ys : Slice F)
  (places : Slice Std.Usize) (sum : F) :
  Result F
  := do
  loop
    (fun (iter1, sum1) => decode.weighed_loop.body moulin_corefieldScalarInst
      weights ys places iter1 sum1)
    (iter, sum)

/-- [moulin_majority::decode::weighed]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.weighed
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (weights : Slice F) (ys : Slice F) (places : Slice Std.Usize) :
  Result F
  := do
  let sum ← moulin_corefieldScalarInst.ZERO
  let i := Slice.len weights
  decode.weighed_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } weights ys places sum

/-- [moulin_majority::decode::{moulin_majority::decode::Fit<F>}::holds_at]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.Fit.holds_at_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec F)) (ys : Slice F)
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
    let t ← decode.weighed moulin_corefieldScalarInst s ys places
    let i1 ← i + j
    let i2 ← Slice.index_usize places i1
    let t1 ← Slice.index_usize ys i2
    let b ← moulin_corefieldScalarInst.corecmpPartialEqInst.ne t t1
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority::decode::{moulin_majority::decode::Fit<F>}::holds_at]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.Fit.holds_at_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec F)) (ys : Slice F)
  (places : Slice Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => decode.Fit.holds_at_loop.body moulin_corefieldScalarInst i v
      ys places iter1)
    iter

/-- [moulin_majority::decode::{moulin_majority::decode::Fit<F>}::holds_at]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Fit.holds_at
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (self : decode.Fit F) (ys : Slice F) (places : Slice Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.weights
  decode.Fit.holds_at_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } self.base self.weights ys places

/-- [moulin_majority::decode::product]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.product_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (b : Slice F) (i : Std.Usize) (x : F) (iter : core.ops.range.Range Std.Usize)
  (p : F) :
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
      let t1 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub x t
      let p1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul p t1
      ok (cont (iter1, p1))
    else ok (cont (iter1, p))

/-- [moulin_majority::decode::product]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.product_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (b : Slice F) (i : Std.Usize) 
  (x : F) (p : F) :
  Result F
  := do
  loop
    (fun (iter1, p1) => decode.product_loop.body moulin_corefieldScalarInst b i
      x iter1 p1)
    (iter, p)

/-- [moulin_majority::decode::product]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.product
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (b : Slice F) (i : Std.Usize) (x : F) :
  Result F
  := do
  let p ← moulin_corefieldScalarInst.ONE
  let i1 := Slice.len b
  decode.product_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i1 } b i x p

/-- [moulin_majority::decode::weights_at]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.weights_at_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (b : Slice F) (inverse : Slice F) (x : F)
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let t ← decode.product moulin_corefieldScalarInst b i x
    let t1 ← Slice.index_usize inverse i
    let t2 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t t1
    let weights1 ← alloc.vec.Vec.push weights t2
    ok (cont (iter1, weights1))

/-- [moulin_majority::decode::weights_at]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.weights_at_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (b : Slice F) (inverse : Slice F)
  (x : F) (weights : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, weights1) => decode.weights_at_loop.body
      moulin_corefieldScalarInst b inverse x iter1 weights1)
    (iter, weights)

/-- [moulin_majority::decode::weights_at]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.weights_at
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (b : Slice F) (inverse : Slice F) (x : F) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len b
  decode.weights_at_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } b inverse x (alloc.vec.Vec.new F)

/-- [moulin_majority::decode::{moulin_majority::decode::Fit<F>}::new]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.Fit.new_loop0.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (b : Slice F) (iter : core.ops.range.Range Std.Usize)
  (inverse : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inverse)
  | some i =>
    let t ← Slice.index_usize b i
    let t1 ← decode.product moulin_corefieldScalarInst b i t
    let t2 ← moulin_corefieldScalarInst.inv t1
    let inverse1 ← alloc.vec.Vec.push inverse t2
    ok (cont (iter1, inverse1))

/-- [moulin_majority::decode::{moulin_majority::decode::Fit<F>}::new]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.Fit.new_loop0
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (b : Slice F)
  (inverse : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, inverse1) => decode.Fit.new_loop0.body
      moulin_corefieldScalarInst b iter1 inverse1)
    (iter, inverse)

/-- [moulin_majority::decode::{moulin_majority::decode::Fit<F>}::new]: loop body 1:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.Fit.new_loop1.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (xs : Slice F) (b : Slice F) (inverse : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize)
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
    let v ← decode.weights_at moulin_corefieldScalarInst b s t
    let weights1 ← alloc.vec.Vec.push weights v
    ok (cont (iter1, weights1))

/-- [moulin_majority::decode::{moulin_majority::decode::Fit<F>}::new]: loop 1:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.Fit.new_loop1
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (xs : Slice F) (b : Slice F)
  (inverse : alloc.vec.Vec F) (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => decode.Fit.new_loop1.body
      moulin_corefieldScalarInst xs b inverse iter1 weights1)
    (iter, weights)

/-- [moulin_majority::decode::{moulin_majority::decode::Fit<F>}::new]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Fit.new
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (xs : Slice F) (degree : Std.Usize) :
  Result (decode.Fit F)
  := do
  let i := Slice.len xs
  let i1 ← degree + 1#usize
  let base ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let b ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      F) xs { «end» := base }
  let inverse ←
    decode.Fit.new_loop0 moulin_corefieldScalarInst
      { start := 0#usize, «end» := base } b (alloc.vec.Vec.new F)
  let i2 := Slice.len xs
  let weights ←
    decode.Fit.new_loop1 moulin_corefieldScalarInst
      { start := base, «end» := i2 } xs b inverse (alloc.vec.Vec.new
      (alloc.vec.Vec F))
  ok { base, weights }

/-- [moulin_majority::decode::point]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.point
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (party : Std.U8) :
  Result F
  := do
  let i ← lift (UScalar.hcast .I64 party)
  moulin_corefieldScalarInst.small i

/-- [moulin_majority::decode::points_at]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.points_at_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (parties : Slice Std.U8) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec F) :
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
    let t ← decode.point moulin_corefieldScalarInst i1
    let xs1 ← alloc.vec.Vec.push xs t
    ok (cont (iter1, xs1))

/-- [moulin_majority::decode::points_at]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.points_at_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (places : Slice Std.Usize) (xs : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, xs1) => decode.points_at_loop.body moulin_corefieldScalarInst
      parties places iter1 xs1)
    (iter, xs)

/-- [moulin_majority::decode::points_at]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.points_at
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (parties : Slice Std.U8) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len places
  decode.points_at_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i } parties places (alloc.vec.Vec.new F)

/-- [moulin_majority::decode::first_misfit]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.first_misfit_loop.body
  (v : alloc.vec.Vec decode.Column) (places : Slice Std.Usize)
  (p : decode.Fit moulin_core.field.Fp) (q : decode.Fit moulin_core.field.Fq)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some k =>
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice decode.Column)
        v k
    let holds ←
      match c with
      | decode.Column.P v1 =>
        let s := alloc.vec.Vec.deref v1
        decode.Fit.holds_at moulin_core.field.Fp.Insts.Moulin_coreFieldScalar p
          s places
      | decode.Column.Q v1 =>
        let s := alloc.vec.Vec.deref v1
        decode.Fit.holds_at moulin_core.field.Fq.Insts.Moulin_coreFieldScalar q
          s places
    if holds
    then ok (cont iter1)
    else ok (done o)

/-- [moulin_majority::decode::first_misfit]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.first_misfit_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec decode.Column)
  (places : Slice Std.Usize) (p : decode.Fit moulin_core.field.Fp)
  (q : decode.Fit moulin_core.field.Fq) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => decode.first_misfit_loop.body v places p q iter1)
    iter

/-- [moulin_majority::decode::first_misfit]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.first_misfit
  (misfit : decode.Misfit) (places : Slice Std.Usize) :
  Result (Option Std.Usize)
  := do
  let s := alloc.vec.Vec.deref misfit.parties
  let v ←
    decode.points_at moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s places
  let s1 := alloc.vec.Vec.deref v
  let p ←
    decode.Fit.new moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
      misfit.degree
  let s2 := alloc.vec.Vec.deref misfit.parties
  let v1 ←
    decode.points_at moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s2
      places
  let s3 := alloc.vec.Vec.deref v1
  let q ←
    decode.Fit.new moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s3
      misfit.degree
  let i := alloc.vec.Vec.len misfit.values
  decode.first_misfit_loop { start := 0#usize, «end» := i } misfit.values
    places p q

/-- [moulin_majority::decode::values_at]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.values_at_loop.body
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

/-- [moulin_majority::decode::values_at]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.values_at_loop
  {F : Type} (iter : core.ops.range.Range Std.Usize) (values : Slice F)
  (places : Slice Std.Usize) (ys : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, ys1) => decode.values_at_loop.body values places iter1 ys1)
    (iter, ys)

/-- [moulin_majority::decode::values_at]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.values_at
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (values : Slice F) (places : Slice Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len places
  decode.values_at_loop { start := 0#usize, «end» := i } values places
    (alloc.vec.Vec.new F)

/-- [moulin_majority::decode::off_at]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.off_at_loop.body
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (parties : Slice Std.U8) (points : Slice F) (a : alloc.vec.Vec F)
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
    let t ← decode.point moulin_corefieldScalarInst i1
    let t1 ← decode.evaluate moulin_corefieldScalarInst s t
    let t2 ← Slice.index_usize points i
    let b ← moulin_corefieldScalarInst.corecmpPartialEqInst.ne t1 t2
    if b
    then
      let i2 ← Slice.index_usize parties i
      let off1 ← alloc.vec.Vec.push off i2
      ok (cont (iter1, off1))
    else ok (cont (iter1, off))

/-- [moulin_majority::decode::off_at]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.off_at_loop
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (points : Slice F) (off : alloc.vec.Vec Std.U8) (a : alloc.vec.Vec F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, off1) => decode.off_at_loop.body moulin_corefieldScalarInst
      parties points a iter1 off1)
    (iter, off)

/-- [moulin_majority::decode::off_at]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.off_at
  {F : Type} (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  (parties : Slice Std.U8) (points : Slice F) (places : Slice Std.Usize)
  (f : Std.Usize) (need : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len places
  if i <= f
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let xs ← decode.points_at moulin_corefieldScalarInst parties places
    let ys ← decode.values_at moulin_corefieldScalarInst points places
    let s := alloc.vec.Vec.deref xs
    let s1 := alloc.vec.Vec.deref ys
    let i1 := Slice.len places
    let i2 ← i1 - f
    let i3 ← i2 - 1#usize
    let i4 ← i3 / 2#usize
    let o ← decode.decode moulin_corefieldScalarInst s s1 f i4
    match o with
    | none => ok (alloc.vec.Vec.new Std.U8)
    | some a =>
      let s2 := alloc.vec.Vec.deref a
      let s3 := alloc.vec.Vec.deref xs
      let s4 := alloc.vec.Vec.deref ys
      let i5 ← decode.meets moulin_corefieldScalarInst s2 s3 s4
      if i5 < need
      then ok (alloc.vec.Vec.new Std.U8)
      else
        let i6 := Slice.len parties
        decode.off_at_loop moulin_corefieldScalarInst
          { start := 0#usize, «end» := i6 } parties points (alloc.vec.Vec.new
          Std.U8) a

/-- [moulin_majority::decode::{moulin_majority::decode::Column}::off]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Column.off
  (self : decode.Column) (parties : Slice Std.U8) (places : Slice Std.Usize)
  (f : Std.Usize) (need : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match self with
  | decode.Column.P v =>
    let s := alloc.vec.Vec.deref v
    decode.off_at moulin_core.field.Fp.Insts.Moulin_coreFieldScalar parties s
      places f need
  | decode.Column.Q v =>
    let s := alloc.vec.Vec.deref v
    decode.off_at moulin_core.field.Fq.Insts.Moulin_coreFieldScalar parties s
      places f need

/-- [moulin_majority::decode::paired]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.paired_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (s : Std.U8)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done false)
  | some k =>
    let (i, _) ← Slice.index_usize pairs1 k
    if i = s
    then ok (done true)
    else
      let (_, i1) ← Slice.index_usize pairs1 k
      if i1 = s
      then ok (done true)
      else ok (cont iter1)

/-- [moulin_majority::decode::paired]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.paired_loop
  (iter : core.ops.range.Range Std.Usize) (pairs1 : Slice (Std.U8 × Std.U8))
  (s : Std.U8) :
  Result Bool
  := do
  loop
    (fun iter1 => decode.paired_loop.body pairs1 s iter1)
    iter

/-- [moulin_majority::decode::paired]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.paired
  (pairs1 : Slice (Std.U8 × Std.U8)) (s : Std.U8) : Result Bool := do
  let i := Slice.len pairs1
  decode.paired_loop { start := 0#usize, «end» := i } pairs1 s

/-- [moulin_majority::decode::unpaired]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.unpaired_loop.body
  (parties : Slice Std.U8) (places : Slice Std.Usize)
  (pairs1 : Slice (Std.U8 × Std.U8)) (iter : core.ops.range.Range Std.Usize)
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
    let b ← decode.paired pairs1 i1
    if b
    then ok (cont (iter1, kept))
    else
      let i2 ← Slice.index_usize places k
      let kept1 ← alloc.vec.Vec.push kept i2
      ok (cont (iter1, kept1))

/-- [moulin_majority::decode::unpaired]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.unpaired_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (places : Slice Std.Usize) (pairs1 : Slice (Std.U8 × Std.U8))
  (kept : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, kept1) => decode.unpaired_loop.body parties places pairs1
      iter1 kept1)
    (iter, kept)

/-- [moulin_majority::decode::unpaired]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.unpaired
  (parties : Slice Std.U8) (places : Slice Std.Usize)
  (pairs1 : Slice (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len places
  decode.unpaired_loop { start := 0#usize, «end» := i } parties places pairs1
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority::decode::live]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.live_loop.body
  (pairs1 : Slice (Std.U8 × Std.U8)) (names : Slice Std.U8)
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
    let (i, _) ← Slice.index_usize pairs1 k
    let b ← decode.lists names i
    if b
    then ok (cont (iter1, kept))
    else
      let (_, i1) ← Slice.index_usize pairs1 k
      let b1 ← decode.lists names i1
      if b1
      then ok (cont (iter1, kept))
      else
        let p ← Slice.index_usize pairs1 k
        let kept1 ← alloc.vec.Vec.push kept p
        ok (cont (iter1, kept1))

/-- [moulin_majority::decode::live]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.live_loop
  (iter : core.ops.range.Range Std.Usize) (pairs1 : Slice (Std.U8 × Std.U8))
  (names : Slice Std.U8) (kept : alloc.vec.Vec (Std.U8 × Std.U8)) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  loop
    (fun (iter1, kept1) => decode.live_loop.body pairs1 names iter1 kept1)
    (iter, kept)

/-- [moulin_majority::decode::live]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.live
  (pairs1 : Slice (Std.U8 × Std.U8)) (names : Slice Std.U8) :
  Result (alloc.vec.Vec (Std.U8 × Std.U8))
  := do
  let i := Slice.len pairs1
  decode.live_loop { start := 0#usize, «end» := i } pairs1 names
    (alloc.vec.Vec.new (Std.U8 × Std.U8))

/-- [moulin_majority::decode::unnamed]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.unnamed_loop.body
  (parties : Slice Std.U8) (names : Slice Std.U8)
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
    let b ← decode.lists names i1
    if b
    then ok (cont (iter1, places))
    else let places1 ← alloc.vec.Vec.push places i
         ok (cont (iter1, places1))

/-- [moulin_majority::decode::unnamed]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.unnamed_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (names : Slice Std.U8) (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1) => decode.unnamed_loop.body parties names iter1
      places1)
    (iter, places)

/-- [moulin_majority::decode::unnamed]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.unnamed
  (parties : Slice Std.U8) (names : Slice Std.U8) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len parties
  decode.unnamed_loop { start := 0#usize, «end» := i } parties names
    (alloc.vec.Vec.new Std.Usize)

/-- [moulin_majority::decode::unlisted]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.unlisted_loop.body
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
    let b ← decode.lists list i1
    if b
    then ok (cont (iter1, kept))
    else
      let i2 ← Slice.index_usize parties i
      let kept1 ← alloc.vec.Vec.push kept i2
      ok (cont (iter1, kept1))

/-- [moulin_majority::decode::unlisted]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.unlisted_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (list : Slice Std.U8) (kept : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, kept1) => decode.unlisted_loop.body parties list iter1 kept1)
    (iter, kept)

/-- [moulin_majority::decode::unlisted]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.unlisted
  (parties : Slice Std.U8) (list : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len parties
  decode.unlisted_loop { start := 0#usize, «end» := i } parties list
    (alloc.vec.Vec.new Std.U8)

/-- [moulin_majority::decode::{moulin_majority::decode::Column}::len]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.Column.len (self : decode.Column) : Result Std.Usize := do
  match self with
  | decode.Column.P v => ok (alloc.vec.Vec.len v)
  | decode.Column.Q v => ok (alloc.vec.Vec.len v)

/-- [moulin_majority::decode::whole]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.whole_loop.body
  (values : Slice decode.Column) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some k =>
    let c ← Slice.index_usize values k
    let i ← decode.Column.len c
    if i != count
    then ok (done false)
    else ok (cont iter1)

/-- [moulin_majority::decode::whole]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.whole_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice decode.Column)
  (count : Std.Usize) :
  Result Bool
  := do
  loop
    (fun iter1 => decode.whole_loop.body values count iter1)
    iter

/-- [moulin_majority::decode::whole]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.whole
  (values : Slice decode.Column) (count : Std.Usize) : Result Bool := do
  let i := Slice.len values
  decode.whole_loop { start := 0#usize, «end» := i } values count

/-- [moulin_majority::decode::formed]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.formed_loop.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec decode.Column)
  (iter : core.ops.range.Range Std.Usize) (last : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let s := alloc.vec.Vec.deref v1
    let i := alloc.vec.Vec.len v
    let b ← decode.whole s i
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

/-- [moulin_majority::decode::formed]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.formed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec decode.Column) (last : Std.U8) :
  Result Bool
  := do
  loop
    (fun (iter1, last1) => decode.formed_loop.body v v1 iter1 last1)
    (iter, last)

/-- [moulin_majority::decode::formed]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.formed (misfit : decode.Misfit) : Result Bool := do
  let i := alloc.vec.Vec.len misfit.parties
  decode.formed_loop { start := 0#usize, «end» := i } misfit.parties
    misfit.values 0#u8

/-- [moulin_majority::decode::judge]: loop body 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.decode.judge_loop.body
  (misfit : decode.Misfit) (parties : alloc.vec.Vec Std.U8) (f : Std.Usize)
  (v : alloc.vec.Vec decode.Column) (pairs1 : Slice (Std.U8 × Std.U8))
  (narrow : Bool) (parties1 : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U8) (names : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec Std.U8) × Bool × (alloc.vec.Vec Std.U8)))
  := do
  let s := alloc.vec.Vec.deref parties1
  let s1 := alloc.vec.Vec.deref names
  let places ← decode.unnamed s s1
  let s2 := alloc.vec.Vec.deref places
  let o ← decode.first_misfit { parties, degree := f, values := v } s2
  match o with
  | none => ok (done (v2, false, v1))
  | some k =>
    let value ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice decode.Column)
        v k
    let s3 := alloc.vec.Vec.deref names
    let x ← decode.live pairs1 s3
    let s4 := alloc.vec.Vec.deref parties1
    let s5 := alloc.vec.Vec.deref places
    let s6 := alloc.vec.Vec.deref x
    let y ← decode.unpaired s4 s5 s6
    let i ← 2#usize * misfit.degree
    let i1 ← i + 1#usize
    let i2 := alloc.vec.Vec.len names
    let i3 := alloc.vec.Vec.len x
    let i4 ← i2 + i3
    let need ← lift (core.num.Usize.saturating_sub i1 i4)
    let s7 := alloc.vec.Vec.deref parties1
    let s8 := alloc.vec.Vec.deref y
    let v3 ← decode.Column.off value s7 s8 misfit.degree need
    let s9 := alloc.vec.Vec.deref v3
    let s10 := alloc.vec.Vec.deref names
    let off ← decode.unlisted s9 s10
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
          let v4 ← decode.unnamed s12 s13
          let s14 := alloc.vec.Vec.deref v4
          let v5 ← decode.Column.off value s11 s14 misfit.degree 0#usize
          ok (done (v2, true, v5))
        else ok (done (v2, true, v1))
      else ok (done (v2, true, v1))
    else
      let s11 := alloc.vec.Vec.deref off
      let names1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 names s11
      let s12 := alloc.vec.Vec.deref off
      let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s12
      ok (cont (v4, names1))

/-- [moulin_majority::decode::judge]: loop 0:
    Source: 'moulin/majority/src/decode.rs' -/
@[rust_loop]
def _root_.moulin_majority.decode.judge_loop
  (misfit : decode.Misfit) (parties : alloc.vec.Vec Std.U8) (f : Std.Usize)
  (v : alloc.vec.Vec decode.Column) (pairs1 : Slice (Std.U8 × Std.U8))
  (narrow : Bool) (parties1 : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U8) (names : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × Bool × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (v3, names1) => decode.judge_loop.body misfit parties f v pairs1
      narrow parties1 v2 v3 names1)
    (v1, names)

/-- [moulin_majority::decode::judge]:
    Source: 'moulin/majority/src/decode.rs' -/
def _root_.moulin_majority.decode.judge
  (misfit : decode.Misfit) (named : Slice Std.U8)
  (pairs1 : Slice (Std.U8 × Std.U8)) (narrow : Bool) :
  Result decode.Verdict
  := do
  let b ← decode.formed misfit
  if b
  then
    let names ← alloc.slice.Slice.to_vec core.clone.CloneU8 named
    let (v, b1, v1) ←
      decode.judge_loop misfit misfit.parties misfit.degree misfit.values
        pairs1 narrow misfit.parties (alloc.vec.Vec.new Std.U8)
        (alloc.vec.Vec.new Std.U8) names
    ok { names := v, misfits := b1, suspects := v1 }
  else
    ok
      {
        names := (alloc.vec.Vec.new Std.U8),
        misfits := false,
        suspects := (alloc.vec.Vec.new Std.U8)
      }

end moulin_majority
