-- Written by code/translate.sh from the crate graupel-reshare. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelReshare.Types
import Rust.GraupelReshare.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_reshare

variable [X : Ext]

/-- [graupel_reshare::arith::reduce]:
    Source: 'graupel/reshare/src/arith.rs' -/
def _root_.graupel_reshare.arith.reduce (x : Std.U64) (p : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← core.num.U64.MAX / p
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← lift (core.num.U128.wrapping_mul i i2)
  let i4 ← i3 >>> 64#i32
  let quotient ← lift (UScalar.cast .U64 i4)
  let i5 ← lift (core.num.U64.wrapping_mul quotient p)
  let i6 ← lift (core.num.U64.wrapping_sub x i5)
  let rest ← lift (core.num.U64.wrapping_sub i6 p)
  let i7 ← graupel.arith.if_negative rest p
  ok (core.num.U64.wrapping_add rest i7)

/-- [graupel_reshare::arith::residue]:
    Source: 'graupel/reshare/src/arith.rs' -/
def _root_.graupel_reshare.arith.residue (x : Std.I128) (p : Std.U64) : Result Std.U32 := do
  let i ← lift (IScalar.hcast .U128 x)
  let i1 ← 1#u128 <<< 90#i32
  let moved1 ← lift (core.num.U128.wrapping_add i i1)
  let i2 ← moved1 >>> 60#i32
  let high ← lift (UScalar.cast .U64 i2)
  let i3 ← lift (UScalar.cast .U64 moved1)
  let i4 ← 1#u64 <<< 60#i32
  let i5 ← i4 - 1#u64
  let low ← lift (i3 &&& i5)
  let i6 ← 1#u64 <<< 60#i32
  let i7 ← i6 % p
  let i8 ← lift (core.num.U64.wrapping_mul high i7)
  let i9 ← arith.reduce low p
  let sum ← lift (core.num.U64.wrapping_add i8 i9)
  let i10 ← arith.reduce sum p
  let i11 ← 1#u128 <<< 90#i32
  let i12 ← lift (UScalar.cast .U128 p)
  let i13 ← i11 % i12
  let i14 ← lift (UScalar.cast .U64 i13)
  let i15 ← graupel.arith.sub_mod i10 i14 p
  ok (UScalar.cast .U32 i15)

end graupel_reshare
