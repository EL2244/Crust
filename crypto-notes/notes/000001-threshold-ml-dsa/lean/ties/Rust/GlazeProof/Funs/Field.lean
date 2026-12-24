-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
import Rust.GlazeProof.Ext
import Rust.GlazeProof.Funs.CoreSrcFmtNum
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

variable [X : Ext]

/-- [glaze_proof::field::P]
    Source: 'glaze/proof/src/field.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.field.P : Std.U64 := 16476570255361#u64

/-- [glaze_proof::field::BITS]
    Source: 'glaze/proof/src/field.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.field.BITS : Std.U32 := 44#u32

/-- [glaze_proof::field::NEG_P_INV]
    Source: 'glaze/proof/src/field.rs' -/
@[global_simps, irreducible]
def _root_.glaze_proof.field.NEG_P_INV : Std.U64 := 15445389008143515647#u64

/-- [glaze_proof::field::R2]
    Source: 'glaze/proof/src/field.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.field.R2 : Std.U64 := 4702848617921#u64

/-- [glaze_proof::field::GENERATOR]
    Source: 'glaze/proof/src/field.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.field.GENERATOR : Std.U64 := 7#u64

/-- [glaze_proof::field::ROOT_2_17]
    Source: 'glaze/proof/src/field.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.field.ROOT_2_17 : Std.U64 := 148483674554#u64

/-- [glaze_proof::field::TWO_ADICITY]
    Source: 'glaze/proof/src/field.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.field.TWO_ADICITY : Std.U32 := 17#u32

/-- [glaze_proof::field::{impl core::clone::Clone for glaze_proof::field::Fp}::clone]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreCloneClone.clone
  (self : field.Fp) : Result field.Fp := do
  ok self

/-- Trait implementation: [glaze_proof::field::{impl core::clone::Clone for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreCloneClone : core.clone.Clone field.Fp := {
  clone := field.Fp.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_proof::field::{impl core::marker::Copy for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreMarkerCopy : core.marker.Copy field.Fp := {
  cloneInst := field.Fp.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_proof::field::{impl core::marker::StructuralPartialEq for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.Fp := {
}

/-- [glaze_proof::field::{impl core::cmp::PartialEq<glaze_proof::field::Fp> for glaze_proof::field::Fp}::eq]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp.eq
  (self : field.Fp) (other : field.Fp) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [glaze_proof::field::{impl core::cmp::PartialEq<glaze_proof::field::Fp> for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
impl_def field.Fp.Insts.CoreCmpPartialEqFp : core.cmp.PartialEq field.Fp
  field.Fp := {
  eq := field.Fp.Insts.CoreCmpPartialEqFp.eq
  ne := core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp
}

/-- [glaze_proof::field::{impl core::cmp::Eq for glaze_proof::field::Fp}::assert_fields_are_eq]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.Fp) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_proof::field::{impl core::cmp::Eq for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreCmpEq : core.cmp.Eq field.Fp := {
  partialEqInst := field.Fp.Insts.CoreCmpPartialEqFp
  assert_fields_are_eq := field.Fp.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_proof::field::{impl core::default::Default for glaze_proof::field::Fp}::default]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreDefaultDefault.default : Result field.Fp := do
  ok (core.default.DefaultU64.default)

/-- Trait implementation: [glaze_proof::field::{impl core::default::Default for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreDefaultDefault : core.default.Default field.Fp := {
  default := field.Fp.Insts.CoreDefaultDefault.default
}

/-- [glaze_proof::field::p_if]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.p_if (flag : Bool) : Result Std.U64 := do
  let i ← lift (UScalar.cast_fromBool .U64 flag)
  let i1 ← lift (core.num.U64.wrapping_sub 0#u64 i)
  ok (field.P &&& i1)

/-- [glaze_proof::field::reduce_once]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.reduce_once (u : Std.U64) : Result Std.U64 := do
  let (t, borrow) ← lift (core.num.U64.overflowing_sub u field.P)
  let i ← field.p_if borrow
  ok (core.num.U64.wrapping_add t i)

/-- [glaze_proof::field::redc]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.redc (t : Std.U128) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 t)
  let m ← lift (core.num.U64.wrapping_mul i field.NEG_P_INV)
  let i1 ← lift (UScalar.cast .U128 m)
  let i2 ← lift (UScalar.cast .U128 field.P)
  let i3 ← i1 * i2
  let i4 ← lift (core.num.U128.wrapping_add t i3)
  let i5 ← i4 >>> 64#i32
  let i6 ← lift (UScalar.cast .U64 i5)
  field.reduce_once i6

/-- [glaze_proof::field::{glaze_proof::field::Fp}::to_u64]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.to_u64 (self : field.Fp) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 self)
  field.redc i

/-- [glaze_proof::field::{impl core::fmt::Debug for glaze_proof::field::Fp}::fmt]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreFmtDebug.fmt
  (self : field.Fp) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let args ← field.Fp.to_u64 self
  let a ← core.fmt.rt.Argument.new_display U64.Insts.CoreFmtDisplay args
  let a1 ←
    core.fmt.Arguments.new (Array.make 2#usize [ 192#u8, 0#u8 ])
      (Array.make 1#usize [ a ])
  core.fmt.Formatter.write_fmt f a1

/-- Trait implementation: [glaze_proof::field::{impl core::fmt::Debug for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreFmtDebug : core.fmt.Debug field.Fp := {
  fmt := field.Fp.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [glaze_proof::field::{impl zeroize::DefaultIsZeroes for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes field.Fp
  := {
  coremarkerCopyInst := field.Fp.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fp.Insts.CoreDefaultDefault
}

/-- [glaze_proof::field::negative]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.negative (x : Std.I64) : Result Std.I64 := do
  let i ← x >>> 63#i32
  core.hint.black_box i

/-- [glaze_proof::field::quotient]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.quotient (x : Std.U64) (d : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.leading_zeros d)
  let s ← 127#u32 - i
  let i1 ← 1#u128 <<< s
  let i2 ← lift (UScalar.cast .U128 d)
  let i3 ← i1 / i2
  let m ← i3 + 1#u128
  let i4 ← lift (UScalar.cast .U128 x)
  let i5 ← lift (core.num.U128.wrapping_mul i4 m)
  let i6 ← i5 >>> s
  ok (UScalar.cast .U64 i6)

/-- [glaze_proof::field::{glaze_proof::field::Fp}::ZERO]
    Source: 'glaze/proof/src/field.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.field.Fp.ZERO : field.Fp := 0#u64

/-- [glaze_proof::field::{glaze_proof::field::Fp}::ONE]
    Source: 'glaze/proof/src/field.rs' -/
@[global_simps, irreducible] def _root_.glaze_proof.field.Fp.ONE : field.Fp := 4406634015402#u64

/-- [glaze_proof::field::{glaze_proof::field::Fp}::new]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.new (x : Std.U64) : Result field.Fp := do
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← lift (UScalar.cast .U128 field.R2)
  let i2 ← i * i1
  let i3 ← field.redc i2
  ok i3

/-- [glaze_proof::field::{glaze_proof::field::Fp}::from_i64]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.from_i64 (x : Std.I64) : Result field.Fp := do
  let i ← lift (IScalar.cast .I128 x)
  let i1 ← lift (UScalar.hcast .I128 field.P)
  let i2 ← i1 <<< 19#i32
  let i3 ← i + i2
  let i4 ← lift (IScalar.hcast .U64 i3)
  field.Fp.new i4

/-- [glaze_proof::field::{glaze_proof::field::Fp}::from_canonical]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.from_canonical (x : Std.U64) : Result (Option field.Fp) := do
  if x < field.P
  then let f ← field.Fp.new x
       ok (some f)
  else ok none

/-- [glaze_proof::field::{glaze_proof::field::Fp}::centered]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.centered (self : field.Fp) : Result Std.I64 := do
  let i ← field.Fp.to_u64 self
  let v ← lift (UScalar.hcast .I64 i)
  let i1 ← lift (UScalar.hcast .I64 field.P)
  let i2 ← field.P / 2#u64
  let i3 ← lift (UScalar.hcast .I64 i2)
  let i4 ← i3 - v
  let i5 ← field.negative i4
  let i6 ← lift (i1 &&& i5)
  v - i6

/-- [glaze_proof::field::{impl core::ops::arith::Mul<glaze_proof::field::Fp, glaze_proof::field::Fp> for glaze_proof::field::Fp}::mul]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  let i ← lift (UScalar.cast .U128 self)
  let i1 ← lift (UScalar.cast .U128 o)
  let i2 ← i * i1
  let i3 ← field.redc i2
  ok i3

/-- [glaze_proof::field::{impl core::ops::arith::MulAssign<glaze_proof::field::Fp> for glaze_proof::field::Fp}::mul_assign]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  field.Fp.Insts.CoreOpsArithMulFpFp.mul self o

/-- [glaze_proof::field::{glaze_proof::field::Fp}::pow]: loop body 0:
    Source: 'glaze/proof/src/field.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.field.Fp.pow_loop.body
  (e : Std.U64) (base : field.Fp) (acc : field.Fp) :
  Result (ControlFlow (Std.U64 × field.Fp × field.Fp) field.Fp)
  := do
  if e > 0#u64
  then
    let i ← lift (e &&& 1#u64)
    let acc1 ←
      if i = 1#u64
      then field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign acc base
      else ok acc
    let base1 ← field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign base base
    let e1 ← e >>> 1#i32
    ok (cont (e1, base1, acc1))
  else ok (done acc)

/-- [glaze_proof::field::{glaze_proof::field::Fp}::pow]: loop 0:
    Source: 'glaze/proof/src/field.rs' -/
@[rust_loop]
def _root_.glaze_proof.field.Fp.pow_loop
  (e : Std.U64) (base : field.Fp) (acc : field.Fp) : Result field.Fp := do
  loop
    (fun (e1, base1, acc1) => field.Fp.pow_loop.body e1 base1 acc1)
    (e, base, acc)

/-- [glaze_proof::field::{glaze_proof::field::Fp}::pow]:
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.pow (self : field.Fp) (e : Std.U64) : Result field.Fp := do
  field.Fp.pow_loop e self field.Fp.ONE

/-- [glaze_proof::field::{glaze_proof::field::Fp}::inverse]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.inverse (self : field.Fp) : Result field.Fp := do
  let i ← field.P - 2#u64
  field.Fp.pow self i

/-- [glaze_proof::field::{glaze_proof::field::Fp}::root_of_unity]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.root_of_unity (n : Std.Usize) : Result field.Fp := do
  let b ← core.num.Usize.is_power_of_two n
  massert b
  let i ← 1#usize <<< field.TWO_ADICITY
  massert (n <= i)
  let f ← field.Fp.new field.ROOT_2_17
  let i1 ← 1#u64 <<< field.TWO_ADICITY
  let i2 ← lift (UScalar.cast .U64 n)
  let i3 ← i1 / i2
  field.Fp.pow f i3

/-- [glaze_proof::field::{glaze_proof::field::Fp}::to_bytes]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.to_bytes (self : field.Fp) : Result (Array Std.U8 8#usize) := do
  let i ← field.Fp.to_u64 self
  ok (core.num.U64.to_le_bytes i)

/-- [glaze_proof::field::batch_inverse]: loop body 0:
    Source: 'glaze/proof/src/field.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.field.batch_inverse_loop0.body
  (v : Slice field.Fp) (iter : core.ops.range.Range Std.Usize)
  («prefix» : alloc.vec.Vec field.Fp) (acc : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp) × field.Fp) ((alloc.vec.Vec field.Fp) × field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («prefix», acc))
  | some i =>
    let prefix1 ← alloc.vec.Vec.push «prefix» acc
    let f ← Slice.index_usize v i
    let acc1 ← field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign acc f
    ok (cont (iter1, prefix1, acc1))

/-- [glaze_proof::field::batch_inverse]: loop 0:
    Source: 'glaze/proof/src/field.rs' -/
@[rust_loop]
def _root_.glaze_proof.field.batch_inverse_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice field.Fp)
  («prefix» : alloc.vec.Vec field.Fp) (acc : field.Fp) :
  Result ((alloc.vec.Vec field.Fp) × field.Fp)
  := do
  loop
    (fun (iter1, prefix1, acc1) => field.batch_inverse_loop0.body v iter1
      prefix1 acc1)
    (iter, «prefix», acc)

/-- [glaze_proof::field::batch_inverse]: loop body 1:
    Source: 'glaze/proof/src/field.rs' -/
@[rust_loop_body]
def _root_.glaze_proof.field.batch_inverse_loop1.body
  (n : Std.Usize) («prefix» : alloc.vec.Vec field.Fp)
  (iter : core.ops.range.Range Std.Usize) (v : Slice field.Fp) (inv : field.Fp)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp) ×
    field.Fp) (Slice field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i ← n - 1#usize
    let i1 ← i - j
    let x ← Slice.index_usize v i1
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        «prefix» i1
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul inv f
    let s ← Slice.update v i1 f1
    let inv1 ← field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign inv x
    ok (cont (iter1, s, inv1))

/-- [glaze_proof::field::batch_inverse]: loop 1:
    Source: 'glaze/proof/src/field.rs' -/
@[rust_loop]
def _root_.glaze_proof.field.batch_inverse_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Slice field.Fp) (n : Std.Usize)
  («prefix» : alloc.vec.Vec field.Fp) (inv : field.Fp) :
  Result (Slice field.Fp)
  := do
  loop
    (fun (iter1, v1, inv1) => field.batch_inverse_loop1.body n «prefix» iter1
      v1 inv1)
    (iter, v, inv)

/-- [glaze_proof::field::batch_inverse]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.batch_inverse (v : Slice field.Fp) : Result (Slice field.Fp) := do
  let n := Slice.len v
  let «prefix» := alloc.vec.Vec.with_capacity field.Fp n
  let (prefix1, acc) ←
    field.batch_inverse_loop0 { start := 0#usize, «end» := n } v «prefix»
      field.Fp.ONE
  let inv ← field.Fp.inverse acc
  field.batch_inverse_loop1 { start := 0#usize, «end» := n } v n prefix1 inv

/-- [glaze_proof::field::{impl core::ops::arith::Add<glaze_proof::field::Fp, glaze_proof::field::Fp> for glaze_proof::field::Fp}::add]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  let i ← lift (core.num.U64.wrapping_add self o)
  let i1 ← field.reduce_once i
  ok i1

/-- Trait implementation: [glaze_proof::field::{impl core::ops::arith::Add<glaze_proof::field::Fp, glaze_proof::field::Fp> for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp : core.ops.arith.Add field.Fp field.Fp
  field.Fp := {
  add := field.Fp.Insts.CoreOpsArithAddFpFp.add
}

/-- [glaze_proof::field::{impl core::ops::arith::Sub<glaze_proof::field::Fp, glaze_proof::field::Fp> for glaze_proof::field::Fp}::sub]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  let (t, borrow) ← lift (core.num.U64.overflowing_sub self o)
  let i ← field.p_if borrow
  let i1 ← lift (core.num.U64.wrapping_add t i)
  ok i1

/-- Trait implementation: [glaze_proof::field::{impl core::ops::arith::Sub<glaze_proof::field::Fp, glaze_proof::field::Fp> for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp : core.ops.arith.Sub field.Fp field.Fp
  field.Fp := {
  sub := field.Fp.Insts.CoreOpsArithSubFpFp.sub
}

/-- [glaze_proof::field::{impl core::ops::arith::Neg<glaze_proof::field::Fp> for glaze_proof::field::Fp}::neg]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithNegFp.neg
  (self : field.Fp) : Result field.Fp := do
  field.Fp.Insts.CoreOpsArithSubFpFp.sub field.Fp.ZERO self

/-- Trait implementation: [glaze_proof::field::{impl core::ops::arith::Neg<glaze_proof::field::Fp> for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithNegFp : core.ops.arith.Neg field.Fp field.Fp
  := {
  neg := field.Fp.Insts.CoreOpsArithNegFp.neg
}

/-- Trait implementation: [glaze_proof::field::{impl core::ops::arith::Mul<glaze_proof::field::Fp, glaze_proof::field::Fp> for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp : core.ops.arith.Mul field.Fp field.Fp
  field.Fp := {
  mul := field.Fp.Insts.CoreOpsArithMulFpFp.mul
}

/-- [glaze_proof::field::{impl core::ops::arith::AddAssign<glaze_proof::field::Fp> for glaze_proof::field::Fp}::add_assign]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  field.Fp.Insts.CoreOpsArithAddFpFp.add self o

/-- Trait implementation: [glaze_proof::field::{impl core::ops::arith::AddAssign<glaze_proof::field::Fp> for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithAddAssignFp : core.ops.arith.AddAssign field.Fp
  field.Fp := {
  add_assign := field.Fp.Insts.CoreOpsArithAddAssignFp.add_assign
}

/-- [glaze_proof::field::{impl core::ops::arith::SubAssign<glaze_proof::field::Fp> for glaze_proof::field::Fp}::sub_assign]:
    Source: 'glaze/proof/src/field.rs' -/
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  field.Fp.Insts.CoreOpsArithSubFpFp.sub self o

/-- Trait implementation: [glaze_proof::field::{impl core::ops::arith::SubAssign<glaze_proof::field::Fp> for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp : core.ops.arith.SubAssign field.Fp
  field.Fp := {
  sub_assign := field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign
}

/-- Trait implementation: [glaze_proof::field::{impl core::ops::arith::MulAssign<glaze_proof::field::Fp> for glaze_proof::field::Fp}]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp.Insts.CoreOpsArithMulAssignFp : core.ops.arith.MulAssign field.Fp
  field.Fp := {
  mul_assign := field.Fp.Insts.CoreOpsArithMulAssignFp.mul_assign
}

end glaze_proof
