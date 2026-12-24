-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Clmul
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Clmul
import Rust.AggregateVerify.Types.CoreSrcOpsArith
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::subfield::{impl core::clone::Clone for aggregate_verify::subfield::S2}::clone]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.CoreCloneClone.clone
  (self : subfield.S2) : Result subfield.S2 := do
  ok self

/-- Trait implementation: [aggregate_verify::subfield::{impl core::clone::Clone for aggregate_verify::subfield::S2}]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
def _root_.aggregate_verify.subfield.S2.Insts.CoreCloneClone : core.clone.Clone subfield.S2 := {
  clone := subfield.S2.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_verify::subfield::{impl core::marker::Copy for aggregate_verify::subfield::S2}]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
def _root_.aggregate_verify.subfield.S2.Insts.CoreMarkerCopy : core.marker.Copy subfield.S2 := {
  cloneInst := subfield.S2.Insts.CoreCloneClone
}

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::reduce]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.reduce (self : subfield.Wide2) : Result subfield.S2 := do
  let low ← Array.index_usize self 0#usize
  let cross ← Array.index_usize self 1#usize
  let high ← Array.index_usize self 2#usize
  let v ← clmul.imp.V.xor low high
  let v1 ← clmul.V.times_x high
  let v2 ← clmul.imp.V.xor cross v1
  let v3 ← clmul.V.reduce v v2
  let a ← clmul.imp.V.get v3
  ok a

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::add]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.add
  (self : subfield.Wide2) (o : subfield.Wide2) : Result subfield.Wide2 := do
  let v ← Array.index_usize self 0#usize
  let v1 ← Array.index_usize o 0#usize
  let v2 ← clmul.imp.V.xor v v1
  let v3 ← Array.index_usize self 1#usize
  let v4 ← Array.index_usize o 1#usize
  let v5 ← clmul.imp.V.xor v3 v4
  let v6 ← Array.index_usize self 2#usize
  let v7 ← Array.index_usize o 2#usize
  let v8 ← clmul.imp.V.xor v6 v7
  ok (Array.make 3#usize [ v2, v5, v8 ])

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::S2}::lanes]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.lanes (self : subfield.S2) : Result clmul.imp.V := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize self 1#usize
  clmul.imp.V.new i i1

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::scaled]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.scaled
  (HW : Bool) (a : subfield.S2) (k : Std.U64) : Result subfield.Wide2 := do
  let a1 ← subfield.S2.lanes a
  let k1 ← clmul.imp.V.new k 0#u64
  let v ← clmul.V.mul HW 0#u8 a1 k1
  let v1 ← clmul.V.mul HW 1#u8 a1 k1
  let v2 ← clmul.V.zero
  ok (Array.make 3#usize [ v, v1, v2 ])

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::add_mul_k::slow]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.add_mul_k.slow
  (a : subfield.S2) (k : Std.U64) : Result subfield.Wide2 := do
  subfield.Wide2.scaled false a k

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::add_mul_k]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.add_mul_k
  (self : subfield.Wide2) (a : subfield.S2) (k : Std.U64) :
  Result subfield.Wide2
  := do
  let b ← clmul.hw
  if b
  then let w ← subfield.Wide2.scaled true a k
       subfield.Wide2.add self w
  else let w ← subfield.Wide2.add_mul_k.slow a k
       subfield.Wide2.add self w

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::zero]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.zero : Result subfield.Wide2 := do
  let v ← clmul.V.zero
  let a := Array.repeat 3#usize v
  ok a

/-- [aggregate_verify::subfield::{impl core::cmp::PartialEq<aggregate_verify::subfield::S2> for aggregate_verify::subfield::S2}::eq]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.CoreCmpPartialEqS2.eq
  (self : subfield.S2) (other : subfield.S2) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- Trait implementation: [aggregate_verify::subfield::{impl core::cmp::PartialEq<aggregate_verify::subfield::S2> for aggregate_verify::subfield::S2}]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
impl_def subfield.S2.Insts.CoreCmpPartialEqS2 : core.cmp.PartialEq subfield.S2
  subfield.S2 := {
  eq := subfield.S2.Insts.CoreCmpPartialEqS2.eq
  ne := core.cmp.PartialEq.ne.trait_default
    subfield.S2.Insts.CoreCmpPartialEqS2
}

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::product]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.product
  (HW : Bool) (a : subfield.S2) (b : subfield.S2) : Result subfield.Wide2 := do
  let a1 ← subfield.S2.lanes a
  let b1 ← subfield.S2.lanes b
  let v ← clmul.V.mul HW 1#u8 a1 b1
  let v1 ← clmul.V.mul HW 16#u8 a1 b1
  let cross ← clmul.imp.V.xor v v1
  let v2 ← clmul.V.mul HW 0#u8 a1 b1
  let v3 ← clmul.V.mul HW 17#u8 a1 b1
  ok (Array.make 3#usize [ v2, cross, v3 ])

/-- [aggregate_verify::subfield::{impl core::ops::arith::Mul<aggregate_verify::subfield::S2, aggregate_verify::subfield::S2> for aggregate_verify::subfield::S2}::mul::slow]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.MulS2S2S2.mul.slow
  (a : subfield.S2) (b : subfield.S2) : Result subfield.Wide2 := do
  subfield.Wide2.product false a b

/-- [aggregate_verify::subfield::{impl core::ops::arith::Mul<aggregate_verify::subfield::S2, aggregate_verify::subfield::S2> for aggregate_verify::subfield::S2}::mul]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.CoreOpsArithMulS2S2.mul
  (self : subfield.S2) (b : subfield.S2) : Result subfield.S2 := do
  let b1 ← clmul.hw
  let w ←
    if b1
    then subfield.Wide2.product true self b
    else subfield.MulS2S2S2.mul.slow self b
  subfield.Wide2.reduce w

/-- [aggregate_verify::subfield::{impl core::ops::arith::Add<aggregate_verify::subfield::S2, aggregate_verify::subfield::S2> for aggregate_verify::subfield::S2}::add]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.CoreOpsArithAddS2S2.add
  (self : subfield.S2) (o : subfield.S2) : Result subfield.S2 := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize o 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize self 1#usize
  let i4 ← Array.index_usize o 1#usize
  let i5 ← lift (i3 ^^^ i4)
  ok (Array.make 2#usize [ i2, i5 ])

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::S2}::ZERO]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.subfield.S2.ZERO : subfield.S2 := let a := Array.repeat 2#usize 0#u64
                                                              a

/-- [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}::mul_k::slow]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.FeS2.mul_k.slow
  (a : subfield.S2) (k : Std.U64) : Result subfield.Wide2 := do
  subfield.Wide2.scaled false a k

/-- [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}::mul_k]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.Aggregate_verifySubfieldFe.mul_k
  (self : subfield.S2) (k : Std.U64) : Result subfield.S2 := do
  let b ← clmul.hw
  let w ←
    if b
    then subfield.Wide2.scaled true self k
    else subfield.FeS2.mul_k.slow self k
  subfield.Wide2.reduce w

/-- [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}::coord]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.Aggregate_verifySubfieldFe.coord
  (self : subfield.S2) (t : Std.Usize) : Result Std.U64 := do
  Array.index_usize self t

/-- [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}::from_words]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.Aggregate_verifySubfieldFe.from_words
  (w : Slice Std.U64) : Result subfield.S2 := do
  let b ← core.slice.Slice.is_empty w
  let i ← if b
          then ok 0#u64
          else Slice.index_usize w 0#usize
  let i1 := Slice.len w
  if i1 < 2#usize
  then ok (Array.make 2#usize [ i, 0#u64 ])
  else let i2 ← Slice.index_usize w 1#usize
       ok (Array.make 2#usize [ i, i2 ])

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::square]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.square
  (HW : Bool) (a : subfield.S2) : Result subfield.Wide2 := do
  let a1 ← subfield.S2.lanes a
  let v ← clmul.V.mul HW 0#u8 a1 a1
  let v1 ← clmul.V.zero
  let v2 ← clmul.V.mul HW 17#u8 a1 a1
  ok (Array.make 3#usize [ v, v1, v2 ])

/-- [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}::sq::slow]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.FeS2.sq.slow (a : subfield.S2) : Result subfield.Wide2 := do
  subfield.Wide2.square false a

/-- [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}::sq]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.Aggregate_verifySubfieldFe.sq
  (self : subfield.S2) : Result subfield.S2 := do
  let b ← clmul.hw
  let w ←
    if b
    then subfield.Wide2.square true self
    else subfield.FeS2.sq.slow self
  subfield.Wide2.reduce w

/-- [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}::ED]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.subfield.S2.Insts.Aggregate_verifySubfieldFe.ED : Std.Usize := 2#usize

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::S2}::ONE]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.subfield.S2.ONE : subfield.S2 := Array.make 2#usize [ 1#u64, 0#u64 ]

/-- [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}::ONE]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.subfield.S2.Insts.Aggregate_verifySubfieldFe.ONE : subfield.S2 :=
  subfield.S2.ONE

/-- [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}::ZERO]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.subfield.S2.Insts.Aggregate_verifySubfieldFe.ZERO : subfield.S2 :=
  subfield.S2.ZERO

/-- Trait implementation: [aggregate_verify::subfield::{impl core::ops::arith::Mul<aggregate_verify::subfield::S2, aggregate_verify::subfield::S2> for aggregate_verify::subfield::S2}]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
def _root_.aggregate_verify.subfield.S2.Insts.CoreOpsArithMulS2S2 : core.ops.arith.Mul subfield.S2
  subfield.S2 subfield.S2 := {
  mul := subfield.S2.Insts.CoreOpsArithMulS2S2.mul
}

/-- [aggregate_verify::subfield::{impl core::ops::arith::AddAssign<aggregate_verify::subfield::S2> for aggregate_verify::subfield::S2}::add_assign]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.CoreOpsArithAddAssignS2.add_assign
  (self : subfield.S2) (o : subfield.S2) : Result subfield.S2 := do
  subfield.S2.Insts.CoreOpsArithAddS2S2.add self o

/-- Trait implementation: [aggregate_verify::subfield::{impl core::ops::arith::AddAssign<aggregate_verify::subfield::S2> for aggregate_verify::subfield::S2}]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
def _root_.aggregate_verify.subfield.S2.Insts.CoreOpsArithAddAssignS2 : core.ops.arith.AddAssign
  subfield.S2 subfield.S2 := {
  add_assign := subfield.S2.Insts.CoreOpsArithAddAssignS2.add_assign
}

/-- Trait implementation: [aggregate_verify::subfield::{impl core::ops::arith::Add<aggregate_verify::subfield::S2, aggregate_verify::subfield::S2> for aggregate_verify::subfield::S2}]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
def _root_.aggregate_verify.subfield.S2.Insts.CoreOpsArithAddS2S2 : core.ops.arith.Add subfield.S2
  subfield.S2 subfield.S2 := {
  add := subfield.S2.Insts.CoreOpsArithAddS2S2.add
}

/-- [aggregate_verify::subfield::{impl core::fmt::Debug for aggregate_verify::subfield::S2}::fmt]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.S2.Insts.CoreFmtDebug.fmt
  (self : subfield.S2) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn :=
    Dyn.mk _ (core.fmt.DebugShared (Array.Insts.CoreFmtDebug 2#usize
      core.fmt.DebugU64)) self
  core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "S2") dyn

/-- Trait implementation: [aggregate_verify::subfield::{impl core::fmt::Debug for aggregate_verify::subfield::S2}]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
def _root_.aggregate_verify.subfield.S2.Insts.CoreFmtDebug : core.fmt.Debug subfield.S2 := {
  fmt := subfield.S2.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [aggregate_verify::subfield::{impl aggregate_verify::subfield::Fe for aggregate_verify::subfield::S2}]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
def _root_.aggregate_verify.subfield.S2.Insts.Aggregate_verifySubfieldFe : subfield.Fe subfield.S2 := {
  ZERO := ok subfield.S2.Insts.Aggregate_verifySubfieldFe.ZERO
  ONE := ok subfield.S2.Insts.Aggregate_verifySubfieldFe.ONE
  ED := ok subfield.S2.Insts.Aggregate_verifySubfieldFe.ED
  coremarkerCopyInst := subfield.S2.Insts.CoreMarkerCopy
  corecmpPartialEqInst := subfield.S2.Insts.CoreCmpPartialEqS2
  corefmtDebugInst := subfield.S2.Insts.CoreFmtDebug
  coreopsarithAddInst := subfield.S2.Insts.CoreOpsArithAddS2S2
  coreopsarithAddAssignInst := subfield.S2.Insts.CoreOpsArithAddAssignS2
  coreopsarithMulInst := subfield.S2.Insts.CoreOpsArithMulS2S2
  sq := subfield.S2.Insts.Aggregate_verifySubfieldFe.sq
  from_words := subfield.S2.Insts.Aggregate_verifySubfieldFe.from_words
  coord := subfield.S2.Insts.Aggregate_verifySubfieldFe.coord
  mul_k := subfield.S2.Insts.Aggregate_verifySubfieldFe.mul_k
}

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::add_mul::slow]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.add_mul.slow
  (a : subfield.S2) (b : subfield.S2) : Result subfield.Wide2 := do
  subfield.Wide2.product false a b

/-- [aggregate_verify::subfield::{aggregate_verify::subfield::Wide2}::add_mul]:
    Source: 'aggregate/verify/src/subfield.rs' -/
def _root_.aggregate_verify.subfield.Wide2.add_mul
  (self : subfield.Wide2) (a : subfield.S2) (b : subfield.S2) :
  Result subfield.Wide2
  := do
  let b1 ← clmul.hw
  if b1
  then let w ← subfield.Wide2.product true a b
       subfield.Wide2.add self w
  else let w ← subfield.Wide2.add_mul.slow a b
       subfield.Wide2.add self w

end aggregate_verify
