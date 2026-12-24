-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.CoreSrcOpsArith
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait declaration: [moulin_majority_full::field::Scalar]
    Source: 'moulin/majority-full/src/field.rs' -/
structure field.Scalar (Self : Type) where
  MODULUS : Result Std.U64
  BITS : Result Std.U32
  ZERO : Result Self
  ONE : Result Self
  coremarkerCopyInst : core.marker.Copy Self
  coredefaultDefaultInst : core.default.Default Self
  corecmpPartialEqInst : core.cmp.PartialEq Self Self
  corecmpEqInst : core.cmp.Eq Self
  coreopsarithAddInst : core.ops.arith.Add Self Self Self
  coreopsarithSubInst : core.ops.arith.Sub Self Self Self
  coreopsarithMulInst : core.ops.arith.Mul Self Self Self
  coreopsarithNegInst : core.ops.arith.Neg Self Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  reduce : Std.U64 → Result Self
  residue : Std.U64 → Result Self
  dot : Slice Self → Slice Self → Result Self
  value : Self → Result Std.U64
  small : Std.I64 → Result Self
  inv : Self → Result Self

/-- [moulin_majority_full::field::Fp]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp := Std.U64

/-- [moulin_majority_full::field::Fq]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq := Std.U32

/-- [moulin_majority_full::field::Ext]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Ext (F : Type) (D : Std.Usize) (C : Std.Usize) := Array F D

/-- Trait declaration: [moulin_majority_full::field::Element]
    Source: 'moulin/majority-full/src/field.rs' -/
structure field.Element (Self : Type) (B : Type) where
  DEGREE : Result Std.Usize
  coremarkerCopyInst : core.marker.Copy Self
  corecmpPartialEqInst : core.cmp.PartialEq Self Self
  coreopsarithAddInst : core.ops.arith.Add Self Self Self
  coreopsarithSubInst : core.ops.arith.Sub Self Self Self
  coreopsarithMulInst : core.ops.arith.Mul Self Self Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  zero : Result Self
  one : Result Self
  read : Slice B → Std.Usize → Result Self
  value : Self → Std.Usize → Result B
  values : Self → Result (Slice B)

/-- Trait declaration: [moulin_majority_full::field::Extended]
    Source: 'moulin/majority-full/src/field.rs' -/
structure field.Extended (Self : Type) (Self_Wide : Type) where
  ScalarInst : field.Scalar Self
  ElementInst : field.Element Self_Wide Self

end moulin_majority_full
