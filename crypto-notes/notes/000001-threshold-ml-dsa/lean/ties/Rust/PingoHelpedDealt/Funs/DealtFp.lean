-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::fp::BYTES]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.fp.BYTES : Std.Usize := 10#usize

/-- [glaze_helped::dealt::fp::P]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.fp.P : Result Std.U128 := do let i ← 1#u128 <<< 80#i32
                                                           i - 93#u128

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::decode]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.decode
  (b : Array Std.U8 10#usize) : Result (Option dealt.fp.Fp) := do
  let w := Array.repeat 16#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) w
      { «end» := dealt.fp.BYTES }
  let s1 ← lift (Array.to_slice b)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let w1 := index_mut_back s2
  let x ← lift (core.num.U128.from_le_bytes w1)
  let i ← dealt.fp.P
  if x < i
  then ok (some x)
  else ok none

/-- [glaze_helped::dealt::fp::{impl core::default::Default for glaze_helped::dealt::fp::Fp}::default]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreDefaultDefault.default : Result dealt.fp.Fp := do
  ok (core.default.DefaultU128.default)

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::default::Default for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreDefaultDefault : core.default.Default dealt.fp.Fp
  := {
  default := dealt.fp.Fp.Insts.CoreDefaultDefault.default
}

/-- [glaze_helped::dealt::fp::{impl core::clone::Clone for glaze_helped::dealt::fp::Fp}::clone]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreCloneClone.clone
  (self : dealt.fp.Fp) : Result dealt.fp.Fp := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::clone::Clone for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreCloneClone : core.clone.Clone dealt.fp.Fp := {
  clone := dealt.fp.Fp.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::marker::Copy for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreMarkerCopy : core.marker.Copy dealt.fp.Fp := {
  cloneInst := dealt.fp.Fp.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl zeroize::DefaultIsZeroes for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  dealt.fp.Fp := {
  coremarkerCopyInst := dealt.fp.Fp.Insts.CoreMarkerCopy
  coredefaultDefaultInst := dealt.fp.Fp.Insts.CoreDefaultDefault
}

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::wide]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.wide
  (self : dealt.fp.Fp) (b : dealt.fp.Fp) : Result Std.U128 := do
  let i ← lift (UScalar.cast .U64 self)
  let a0 ← lift (UScalar.cast .U128 i)
  let a1 ← self >>> 64#i32
  let i1 ← lift (UScalar.cast .U64 b)
  let b0 ← lift (UScalar.cast .U128 i1)
  let b1 ← b >>> 64#i32
  let low ← lift (core.num.U128.wrapping_mul a0 b0)
  let i2 ← lift (core.num.U128.wrapping_mul a0 b1)
  let i3 ← lift (core.num.U128.wrapping_mul a1 b0)
  let middle ← lift (core.num.U128.wrapping_add i2 i3)
  let i4 ← low >>> 64#i32
  let i5 ← lift (core.num.U128.wrapping_add i4 middle)
  let i6 ← lift (core.num.U128.wrapping_mul a1 b1)
  let i7 ← i6 <<< 64#i32
  let high ← lift (core.num.U128.wrapping_add i5 i7)
  let i8 ← lift (UScalar.cast .U64 low)
  let i9 ← lift (UScalar.cast .U128 i8)
  let i10 ← lift (high &&& 65535#u128)
  let i11 ← i10 <<< 64#i32
  let below ← lift (i9 ||| i11)
  let i12 ← high >>> 16#i32
  let i13 ← lift (core.num.U128.wrapping_mul i12 93#u128)
  ok (core.num.U128.wrapping_add below i13)

/-- [glaze_helped::dealt::fp::raise]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.raise (x : Std.U128) : Result Std.U128 := do
  let i ← x >>> 64#i32
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← i1 >>> 63#i32
  let i3 ← lift (IScalar.hcast .U64 i2)
  let mask ← core.hint.black_box i3
  let i4 ← lift (mask &&& 65535#u64)
  let i5 ← lift (UScalar.cast .U128 i4)
  let i6 ← i5 <<< 64#i32
  let i7 ← dealt.fp.P
  let i8 ← lift (UScalar.cast .U64 i7)
  let i9 ← lift (mask &&& i8)
  let i10 ← lift (UScalar.cast .U128 i9)
  let i11 ← lift (i6 ||| i10)
  ok (core.num.U128.wrapping_add x i11)

/-- [glaze_helped::dealt::fp::LOW]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.fp.LOW : Result Std.U128 := do let i ← 1#u128 <<< 80#i32
                                                             i - 1#u128

/-- [glaze_helped::dealt::fp::fold]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.fold (x : Std.U128) : Result Std.U128 := do
  let i ← dealt.fp.LOW
  let i1 ← lift (x &&& i)
  let i2 ← x >>> 80#i32
  let i3 ← lift (core.num.U128.wrapping_mul i2 93#u128)
  let once ← lift (core.num.U128.wrapping_add i1 i3)
  let i4 ← dealt.fp.LOW
  let i5 ← lift (once &&& i4)
  let i6 ← once >>> 80#i32
  let i7 ← lift (core.num.U128.wrapping_mul i6 93#u128)
  let twice ← lift (core.num.U128.wrapping_add i5 i7)
  let i8 ← dealt.fp.P
  let i9 ← lift (core.num.U128.wrapping_sub twice i8)
  dealt.fp.raise i9

/-- [glaze_helped::dealt::fp::{impl core::ops::arith::Mul<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}::mul]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul
  (self : dealt.fp.Fp) (b : dealt.fp.Fp) : Result dealt.fp.Fp := do
  let i ← dealt.fp.Fp.wide self b
  let i1 ← dealt.fp.fold i
  ok i1

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::ONE]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.fp.Fp.ONE : dealt.fp.Fp := 1#u128

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::inverse]: loop body 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fp.Fp.inverse_loop.body
  (self : dealt.fp.Fp)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (out : dealt.fp.Fp) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.I32)) × dealt.fp.Fp) dealt.fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      iter
  match o with
  | none => ok (done out)
  | some bit =>
    let out1 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul out out
    let i ← dealt.fp.P
    let i1 ← i - 2#u128
    let i2 ← i1 >>> bit
    let i3 ← lift (i2 &&& 1#u128)
    if i3 = 1#u128
    then
      let out2 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul out1 self
      ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::inverse]: loop 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fp.Fp.inverse_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (self : dealt.fp.Fp) (out : dealt.fp.Fp) :
  Result dealt.fp.Fp
  := do
  loop
    (fun (iter1, out1) => dealt.fp.Fp.inverse_loop.body self iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::inverse]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.inverse (self : dealt.fp.Fp) : Result dealt.fp.Fp := do
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      { start := 0#i32, «end» := 80#i32 }
  dealt.fp.Fp.inverse_loop iter self dealt.fp.Fp.ONE

/-- [glaze_helped::dealt::fp::{impl core::ops::arith::Sub<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}::sub]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub
  (self : dealt.fp.Fp) (b : dealt.fp.Fp) : Result dealt.fp.Fp := do
  let i ← lift (core.num.U128.wrapping_sub self b)
  let i1 ← dealt.fp.raise i
  ok i1

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::ZERO]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.fp.Fp.ZERO : dealt.fp.Fp := 0#u128

/-- [glaze_helped::dealt::fp::{impl core::ops::arith::Neg<glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}::neg]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreOpsArithNegFp.neg
  (self : dealt.fp.Fp) : Result dealt.fp.Fp := do
  dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub dealt.fp.Fp.ZERO self

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::small]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.small (x : Std.U64) : Result dealt.fp.Fp := do
  let i ← lift (UScalar.cast .U128 x)
  ok i

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Loose}::reduce]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Loose.reduce (self : dealt.fp.Loose) : Result dealt.fp.Fp := do
  let i ← dealt.fp.fold self
  ok i

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Loose}::with]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Loose.with
  (self : dealt.fp.Loose) (a : dealt.fp.Fp) (b : dealt.fp.Fp) :
  Result dealt.fp.Loose
  := do
  let i ← dealt.fp.Fp.wide a b
  let i1 ← lift (core.num.U128.wrapping_add self i)
  ok i1

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Loose}::of]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Loose.of (x : dealt.fp.Fp) : Result dealt.fp.Loose := do
  ok x

/-- [glaze_helped::dealt::fp::{impl core::ops::arith::Add<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}::add]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add
  (self : dealt.fp.Fp) (b : dealt.fp.Fp) : Result dealt.fp.Fp := do
  let i ← lift (core.num.U128.wrapping_add self b)
  let i1 ← dealt.fp.P
  let i2 ← lift (core.num.U128.wrapping_sub i i1)
  let i3 ← dealt.fp.raise i2
  ok i3

/-- [glaze_helped::dealt::fp::{impl core::default::Default for glaze_helped::dealt::fp::Loose}::default]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Loose.Insts.CoreDefaultDefault.default
  : Result dealt.fp.Loose := do
  ok (core.default.DefaultU128.default)

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::default::Default for glaze_helped::dealt::fp::Loose}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Loose.Insts.CoreDefaultDefault : core.default.Default
  dealt.fp.Loose := {
  default := dealt.fp.Loose.Insts.CoreDefaultDefault.default
}

/-- [glaze_helped::dealt::fp::{impl core::clone::Clone for glaze_helped::dealt::fp::Loose}::clone]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Loose.Insts.CoreCloneClone.clone
  (self : dealt.fp.Loose) : Result dealt.fp.Loose := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::clone::Clone for glaze_helped::dealt::fp::Loose}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Loose.Insts.CoreCloneClone : core.clone.Clone dealt.fp.Loose := {
  clone := dealt.fp.Loose.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::marker::Copy for glaze_helped::dealt::fp::Loose}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Loose.Insts.CoreMarkerCopy : core.marker.Copy dealt.fp.Loose := {
  cloneInst := dealt.fp.Loose.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl zeroize::DefaultIsZeroes for glaze_helped::dealt::fp::Loose}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Loose.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  dealt.fp.Loose := {
  coremarkerCopyInst := dealt.fp.Loose.Insts.CoreMarkerCopy
  coredefaultDefaultInst := dealt.fp.Loose.Insts.CoreDefaultDefault
}

/-- [glaze_helped::dealt::fp::{impl core::default::Default for glaze_helped::dealt::fp::Ext}::default]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreDefaultDefault.default : Result dealt.fp.Ext := do
  let a ←
    core.default.DefaultArray.default 3#usize
      dealt.fp.Fp.Insts.CoreDefaultDefault
  ok a

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::default::Default for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreDefaultDefault : core.default.Default dealt.fp.Ext
  := {
  default := dealt.fp.Ext.Insts.CoreDefaultDefault.default
}

/-- [glaze_helped::dealt::fp::{impl core::clone::Clone for glaze_helped::dealt::fp::Ext}::clone]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreCloneClone.clone
  (self : dealt.fp.Ext) : Result dealt.fp.Ext := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::clone::Clone for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreCloneClone : core.clone.Clone dealt.fp.Ext := {
  clone := dealt.fp.Ext.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::marker::Copy for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreMarkerCopy : core.marker.Copy dealt.fp.Ext := {
  cloneInst := dealt.fp.Ext.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl zeroize::DefaultIsZeroes for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  dealt.fp.Ext := {
  coremarkerCopyInst := dealt.fp.Ext.Insts.CoreMarkerCopy
  coredefaultDefaultInst := dealt.fp.Ext.Insts.CoreDefaultDefault
}

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::ZERO]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.fp.Ext.ZERO : dealt.fp.Ext :=
  let a := Array.repeat 3#usize dealt.fp.Fp.ZERO
  a

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::of]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.of (x : dealt.fp.Fp) : Result dealt.fp.Ext := do
  ok (Array.make 3#usize [ x, dealt.fp.Fp.ZERO, dealt.fp.Fp.ZERO ])

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::encode]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.encode
  (self : dealt.fp.Fp) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U128.to_le_bytes self)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := dealt.fp.BYTES }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::encode]: loop body 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fp.Ext.encode_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : dealt.fp.Ext)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fp.Ext ×
    (alloc.vec.Vec Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let f ← Array.index_usize self c
    let out1 ← dealt.fp.Fp.encode f out
    ok (cont (iter1, self, out1))

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::encode]: loop 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fp.Ext.encode_loop
  (iter : core.ops.range.Range Std.Usize) (self : dealt.fp.Ext)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, self1, out1) => dealt.fp.Ext.encode_loop.body iter1 self1
      out1)
    (iter, self, out)

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::encode]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.encode
  (self : dealt.fp.Ext) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  dealt.fp.Ext.encode_loop { start := 0#usize, «end» := 3#usize } self out

/-- [glaze_helped::dealt::fp::EXT_BYTES]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.fp.EXT_BYTES : Std.Usize := 30#usize

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::of_word]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.of_word (x : Std.U128) : Result (Option dealt.fp.Fp) := do
  let i ← dealt.fp.LOW
  let x1 ← lift (x &&& i)
  let i1 ← dealt.fp.P
  let i2 ← lift (core.num.U128.wrapping_sub x1 i1)
  let i3 ← i2 >>> 127#i32
  let i4 ← core.hint.black_box i3
  let b ← ct.open core.core.marker.CopyBool (i4 = 1#u128)
  if b
  then ok (some x1)
  else ok none

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::draw]: loop body 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fp.Fp.draw_loop.body
  (s : mldsa.keccak.Stream) :
  Result (ControlFlow mldsa.keccak.Stream (dealt.fp.Fp × mldsa.keccak.Stream))
  := do
  let w := Array.repeat 16#usize 0#u8
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) w
      { «end» := dealt.fp.BYTES }
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let w1 := index_mut_back s3
  let i ← lift (core.num.U128.from_le_bytes w1)
  let o ← dealt.fp.Fp.of_word i
  match o with
  | none => ok (cont s2)
  | some f => ok (done (f, s2))

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::draw]: loop 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fp.Fp.draw_loop
  (s : mldsa.keccak.Stream) : Result (dealt.fp.Fp × mldsa.keccak.Stream) := do
  loop
    (fun s1 => dealt.fp.Fp.draw_loop.body s1)
    s

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::draw]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.draw
  (s : mldsa.keccak.Stream) : Result (dealt.fp.Fp × mldsa.keccak.Stream) := do
  dealt.fp.Fp.draw_loop s

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::draw]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.draw
  (s : mldsa.keccak.Stream) : Result (dealt.fp.Ext × mldsa.keccak.Stream) := do
  let (a, s1) ← dealt.fp.Fp.draw s
  let (b, s2) ← dealt.fp.Fp.draw s1
  let (f, s3) ← dealt.fp.Fp.draw s2
  ok (Array.make 3#usize [ a, b, f ], s3)

/-- [glaze_helped::dealt::fp::{impl core::ops::arith::Mul<glaze_helped::dealt::fp::Ext, glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}::mul]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul
  (self : dealt.fp.Ext) (b : dealt.fp.Ext) : Result dealt.fp.Ext := do
  let three ← dealt.fp.Fp.small 3#u64
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize b 0#usize
  let f2 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize b 2#usize
  let f5 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize b 1#usize
  let f8 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f6 f7
  let f9 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f5 f8
  let f10 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul three f9
  let f11 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f2 f10
  let f12 ← Array.index_usize self 0#usize
  let f13 ← Array.index_usize b 1#usize
  let f14 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f12 f13
  let f15 ← Array.index_usize self 1#usize
  let f16 ← Array.index_usize b 0#usize
  let f17 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f15 f16
  let f18 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f14 f17
  let f19 ← Array.index_usize self 2#usize
  let f20 ← Array.index_usize b 2#usize
  let f21 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f19 f20
  let f22 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul three f21
  let f23 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f18 f22
  let f24 ← Array.index_usize self 0#usize
  let f25 ← Array.index_usize b 2#usize
  let f26 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f24 f25
  let f27 ← Array.index_usize self 1#usize
  let f28 ← Array.index_usize b 1#usize
  let f29 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f27 f28
  let f30 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f26 f29
  let f31 ← Array.index_usize self 2#usize
  let f32 ← Array.index_usize b 0#usize
  let f33 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f31 f32
  let f34 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f30 f33
  ok (Array.make 3#usize [ f11, f23, f34 ])

/-- [glaze_helped::dealt::fp::{impl core::ops::arith::Sub<glaze_helped::dealt::fp::Ext, glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}::sub]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub
  (self : dealt.fp.Ext) (b : dealt.fp.Ext) : Result dealt.fp.Ext := do
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize b 0#usize
  let f2 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize b 1#usize
  let f5 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize b 2#usize
  let f8 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f6 f7
  ok (Array.make 3#usize [ f2, f5, f8 ])

/-- [glaze_helped::dealt::fp::{impl core::ops::arith::Add<glaze_helped::dealt::fp::Ext, glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}::add]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add
  (self : dealt.fp.Ext) (b : dealt.fp.Ext) : Result dealt.fp.Ext := do
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize b 0#usize
  let f2 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize b 1#usize
  let f5 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize b 2#usize
  let f8 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f6 f7
  ok (Array.make 3#usize [ f2, f5, f8 ])

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::at]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.at
  (v : Slice dealt.fp.Fp) («from» : Std.Usize) : Result dealt.fp.Ext := do
  let f ← Slice.index_usize v «from»
  let i ← «from» + 1#usize
  let f1 ← Slice.index_usize v i
  let i1 ← «from» + 2#usize
  let f2 ← Slice.index_usize v i1
  ok (Array.make 3#usize [ f, f1, f2 ])

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::scale]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.scale
  (self : dealt.fp.Ext) (x : dealt.fp.Fp) : Result dealt.fp.Ext := do
  let f ← Array.index_usize self 0#usize
  let f1 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f x
  let f2 ← Array.index_usize self 1#usize
  let f3 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f2 x
  let f4 ← Array.index_usize self 2#usize
  let f5 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul f4 x
  ok (Array.make 3#usize [ f1, f3, f5 ])

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::ONE]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.fp.Ext.ONE : dealt.fp.Ext :=
  Array.make 3#usize [ dealt.fp.Fp.ONE, dealt.fp.Fp.ZERO, dealt.fp.Fp.ZERO ]

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::signed]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.signed (x : Std.I128) : Result dealt.fp.Fp := do
  let i ← lift (IScalar.hcast .U128 x)
  let i1 ← dealt.fp.P
  let i2 ← i1 <<< 41#i32
  let i3 ← lift (core.num.U128.wrapping_add i i2)
  let i4 ← dealt.fp.fold i3
  ok i4

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::marker::StructuralPartialEq for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq dealt.fp.Fp := {
}

/-- [glaze_helped::dealt::fp::{impl core::cmp::PartialEq<glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}::eq]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreCmpPartialEqFp.eq
  (self : dealt.fp.Fp) (other : dealt.fp.Fp) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::cmp::PartialEq<glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreCmpPartialEqFp : core.cmp.PartialEq dealt.fp.Fp
  dealt.fp.Fp := {
  eq := dealt.fp.Fp.Insts.CoreCmpPartialEqFp.eq
}

/-- [glaze_helped::dealt::fp::{impl core::cmp::Eq for glaze_helped::dealt::fp::Fp}::assert_fields_are_eq]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreCmpEq.assert_fields_are_eq
  (self : dealt.fp.Fp) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::cmp::Eq for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreCmpEq : core.cmp.Eq dealt.fp.Fp := {
  partialEqInst := dealt.fp.Fp.Insts.CoreCmpPartialEqFp
  assert_fields_are_eq := dealt.fp.Fp.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Fp}::value]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Fp.value (self : dealt.fp.Fp) : Result Std.U128 := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::ops::arith::Add<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreOpsArithAddFpFp : glaze_proof.core.ops.arith.Add dealt.fp.Fp
  dealt.fp.Fp dealt.fp.Fp := {
  add := dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::ops::arith::Sub<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreOpsArithSubFpFp : glaze_proof.core.ops.arith.Sub dealt.fp.Fp
  dealt.fp.Fp dealt.fp.Fp := {
  sub := dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::ops::arith::Neg<glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreOpsArithNegFp : glaze_proof.core.ops.arith.Neg dealt.fp.Fp
  dealt.fp.Fp := {
  neg := dealt.fp.Fp.Insts.CoreOpsArithNegFp.neg
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::ops::arith::Mul<glaze_helped::dealt::fp::Fp, glaze_helped::dealt::fp::Fp> for glaze_helped::dealt::fp::Fp}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp.Insts.CoreOpsArithMulFpFp : glaze_proof.core.ops.arith.Mul dealt.fp.Fp
  dealt.fp.Fp dealt.fp.Fp := {
  mul := dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::marker::StructuralPartialEq for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq dealt.fp.Ext := {
}

/-- [glaze_helped::dealt::fp::{impl core::cmp::PartialEq<glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}::eq]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreCmpPartialEqExt.eq
  (self : dealt.fp.Ext) (other : dealt.fp.Ext) : Result Bool := do
  core.array.equality.PartialEqArray.eq dealt.fp.Fp.Insts.CoreCmpPartialEqFp
    self other

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::cmp::PartialEq<glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreCmpPartialEqExt : core.cmp.PartialEq dealt.fp.Ext
  dealt.fp.Ext := {
  eq := dealt.fp.Ext.Insts.CoreCmpPartialEqExt.eq
}

/-- [glaze_helped::dealt::fp::{impl core::cmp::Eq for glaze_helped::dealt::fp::Ext}::assert_fields_are_eq]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreCmpEq.assert_fields_are_eq
  (self : dealt.fp.Ext) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::cmp::Eq for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreCmpEq : core.cmp.Eq dealt.fp.Ext := {
  partialEqInst := dealt.fp.Ext.Insts.CoreCmpPartialEqExt
  assert_fields_are_eq := dealt.fp.Ext.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::decode]: loop body 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fp.Ext.decode_loop.body
  (b : Array Std.U8 30#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array dealt.fp.Fp 3#usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array dealt.fp.Fp
    3#usize) × Bool) ((Array dealt.fp.Fp 3#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some c =>
    let w := Array.repeat 10#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut w)
    let i ← dealt.fp.BYTES * c
    let i1 ← c + 1#usize
    let i2 ← dealt.fp.BYTES * i1
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) b
        { start := i, «end» := i2 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let w1 := to_slice_mut_back s2
    let o1 ← dealt.fp.Fp.decode w1
    match o1 with
    | none => ok (cont (iter1, out, false))
    | some x => let a ← Array.update out c x
                ok (cont (iter1, a, fine))

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::decode]: loop 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fp.Ext.decode_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 30#usize)
  (out : Array dealt.fp.Fp 3#usize) (fine : Bool) :
  Result ((Array dealt.fp.Fp 3#usize) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => dealt.fp.Ext.decode_loop.body b iter1 out1
      fine1)
    (iter, out, fine)

/-- [glaze_helped::dealt::fp::{glaze_helped::dealt::fp::Ext}::decode]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.decode
  (b : Array Std.U8 30#usize) : Result (Option dealt.fp.Ext) := do
  let out := Array.repeat 3#usize dealt.fp.Fp.ZERO
  let (out1, fine) ←
    dealt.fp.Ext.decode_loop { start := 0#usize, «end» := 3#usize } b out true
  if fine
  then ok (some out1)
  else ok none

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::ops::arith::Add<glaze_helped::dealt::fp::Ext, glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreOpsArithAddExtExt : glaze_proof.core.ops.arith.Add dealt.fp.Ext
  dealt.fp.Ext dealt.fp.Ext := {
  add := dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::ops::arith::Sub<glaze_helped::dealt::fp::Ext, glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreOpsArithSubExtExt : glaze_proof.core.ops.arith.Sub dealt.fp.Ext
  dealt.fp.Ext dealt.fp.Ext := {
  sub := dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub
}

/-- [glaze_helped::dealt::fp::{impl core::ops::arith::Neg<glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}::neg]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreOpsArithNegExt.neg
  (self : dealt.fp.Ext) : Result dealt.fp.Ext := do
  dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub dealt.fp.Ext.ZERO self

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::ops::arith::Neg<glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreOpsArithNegExt : glaze_proof.core.ops.arith.Neg dealt.fp.Ext
  dealt.fp.Ext := {
  neg := dealt.fp.Ext.Insts.CoreOpsArithNegExt.neg
}

/-- Trait implementation: [glaze_helped::dealt::fp::{impl core::ops::arith::Mul<glaze_helped::dealt::fp::Ext, glaze_helped::dealt::fp::Ext> for glaze_helped::dealt::fp::Ext}]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext.Insts.CoreOpsArithMulExtExt : glaze_proof.core.ops.arith.Mul dealt.fp.Ext
  dealt.fp.Ext dealt.fp.Ext := {
  mul := dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul
}

/-- [glaze_helped::dealt::fp::weights]: loop body 1:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fp.weights_loop0_loop0.body
  (xs : Slice dealt.fp.Fp) (x : dealt.fp.Fp) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (above : dealt.fp.Fp)
  (below : dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fp.Fp ×
    dealt.fp.Fp) (dealt.fp.Fp × dealt.fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some l =>
    if l != j
    then
      let f ← Slice.index_usize xs l
      let f1 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub x f
      let above1 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul above f1
      let f2 ← Slice.index_usize xs j
      let f3 ← Slice.index_usize xs l
      let f4 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
      let below1 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul below f4
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [glaze_helped::dealt::fp::weights]: loop 1:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fp.weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (xs : Slice dealt.fp.Fp)
  (x : dealt.fp.Fp) (j : Std.Usize) (above : dealt.fp.Fp) (below : dealt.fp.Fp)
  :
  Result (dealt.fp.Fp × dealt.fp.Fp)
  := do
  loop
    (fun (iter1, above1, below1) => dealt.fp.weights_loop0_loop0.body xs x j
      iter1 above1 below1)
    (iter, above, below)

/-- [glaze_helped::dealt::fp::weights]: loop body 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fp.weights_loop0.body
  (xs : Slice dealt.fp.Fp) (x : dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Fp)) (alloc.vec.Vec dealt.fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i := Slice.len xs
    let (above, below) ←
      dealt.fp.weights_loop0_loop0 { start := 0#usize, «end» := i } xs x j
        dealt.fp.Fp.ONE dealt.fp.Fp.ONE
    let f ← dealt.fp.Fp.inverse below
    let f1 ← dealt.fp.Fp.Insts.CoreOpsArithMulFpFp.mul above f
    let out1 ← alloc.vec.Vec.push out f1
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::fp::weights]: loop 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fp.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (xs : Slice dealt.fp.Fp)
  (x : dealt.fp.Fp) (out : alloc.vec.Vec dealt.fp.Fp) :
  Result (alloc.vec.Vec dealt.fp.Fp)
  := do
  loop
    (fun (iter1, out1) => dealt.fp.weights_loop0.body xs x iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::fp::weights]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.weights
  (xs : Slice dealt.fp.Fp) (x : dealt.fp.Fp) :
  Result (alloc.vec.Vec dealt.fp.Fp)
  := do
  let i := Slice.len xs
  let out := alloc.vec.Vec.with_capacity dealt.fp.Fp i
  let i1 := Slice.len xs
  dealt.fp.weights_loop0 { start := 0#usize, «end» := i1 } xs x out

/-- [glaze_helped::dealt::fp::lagrange]: loop body 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fp.lagrange_loop.body
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec dealt.fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Fp)) (alloc.vec.Vec dealt.fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xs)
  | some l =>
    let i ← lift (UScalar.cast .U64 l)
    let i1 ← i + 1#u64
    let f ← dealt.fp.Fp.small i1
    let xs1 ← alloc.vec.Vec.push xs f
    ok (cont (iter1, xs1))

/-- [glaze_helped::dealt::fp::lagrange]: loop 0:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fp.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec dealt.fp.Fp) :
  Result (alloc.vec.Vec dealt.fp.Fp)
  := do
  loop
    (fun (iter1, xs1) => dealt.fp.lagrange_loop.body iter1 xs1)
    (iter, xs)

/-- [glaze_helped::dealt::fp::lagrange]:
    Source: 'glaze/helped/src/dealt/fp.rs' -/
def _root_.glaze_helped.dealt.fp.lagrange
  (t : Std.Usize) (j : Std.Usize) : Result dealt.fp.Fp := do
  let xs := alloc.vec.Vec.with_capacity dealt.fp.Fp t
  let xs1 ← dealt.fp.lagrange_loop { start := 0#usize, «end» := t } xs
  let s := alloc.vec.Vec.deref xs1
  let v ← dealt.fp.weights s dealt.fp.Fp.ZERO
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Fp) v j

end glaze_helped
