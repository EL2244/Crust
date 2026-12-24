-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.Field
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::lift::P]
    Source: 'moulin/core/src/lift.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.lift.P : Result Std.I128 := do let i ← field.P
                                                      ok (UScalar.hcast .I128 i)

/-- [moulin_core::lift::DITHER_BOUND]
    Source: 'moulin/core/src/lift.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.lift.DITHER_BOUND : Result Std.I128 := 1#i128 <<< 62#i32

/-- [moulin_core::lift::residue]:
    Source: 'moulin/core/src/lift.rs' -/
def _root_.moulin_core.lift.residue (x : field.Fp) (dither : Std.I128) : Result field.Fp := do
  let i ← lift (UScalar.hcast .I64 field.Q)
  let f ← field.Fp.from_i64 i
  let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f x
  let f2 ← field.Fp.Insts.CoreOpsArithNegFp.neg f1
  let i1 ← lift.P
  let i2 ← i1 <<< 19#i32
  let i3 ← dither + i2
  let i4 ← lift (IScalar.hcast .U64 i3)
  let f3 ← field.Fp.reduce i4
  field.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3

/-- [moulin_core::lift::round_to_q]:
    Source: 'moulin/core/src/lift.rs' -/
def _root_.moulin_core.lift.round_to_q (x : field.Fp) (dither : Std.I128) : Result field.Fq := do
  let f ← lift.residue x dither
  let e ← field.Fp.centred f
  let i ← lift (IScalar.cast .I128 e)
  let i1 ← dither + i
  let i2 ← lift (UScalar.hcast .I128 field.Q)
  let i3 ← i2 <<< 40#i32
  let i4 ← i1 + i3
  let i5 ← lift (IScalar.hcast .U64 i4)
  field.Fq.reduce i5

/-- [moulin_core::lift::RECIPROCAL]
    Source: 'moulin/core/src/lift.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.lift.RECIPROCAL : Result Std.U64 := do
  let i ← 1#u64 <<< 63#i32
  let i1 ← lift (UScalar.cast .U64 field.Q)
  let i2 ← 2#u64 * i1
  let i3 ← i + i2
  let i4 ← i3 - 1#u64
  let i5 ← lift (UScalar.cast .U64 field.Q)
  let i6 ← 2#u64 * i5
  i4 / i6

/-- [moulin_core::lift::phase]:
    Source: 'moulin/core/src/lift.rs' -/
def _root_.moulin_core.lift.phase (w : field.Fq) : Result Std.U16 := do
  let i ← field.Fq.value w
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← i1 <<< 15#i32
  let i3 ← lift (UScalar.cast .U64 field.Q)
  let n ← i2 + i3
  let i4 ← lift (UScalar.cast .U128 n)
  let i5 ← lift.RECIPROCAL
  let i6 ← lift (UScalar.cast .U128 i5)
  let i7 ← i4 * i6
  let i8 ← i7 >>> 63#i32
  let i9 ← lift (UScalar.cast .U16 i8)
  ok (i9 &&& 16383#u16)

end moulin_core
