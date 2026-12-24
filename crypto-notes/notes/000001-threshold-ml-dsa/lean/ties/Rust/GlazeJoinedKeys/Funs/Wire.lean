-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedKeys.Types
import Rust.GlazeJoinedKeys.Funs.Rows
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::wire::prime::LOW]
    Source: 'glaze/joined/src/wire.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.wire.prime.LOW : Result Std.U64 := do let i ← 1#u64 <<< 20#i32
                                                              i - 1#u64

/-- [glaze_joined::wire::prime::P]
    Source: 'glaze/joined/src/wire.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.wire.prime.P : Result Std.U64 :=
  ok (IScalar.hcast .U64 rows.RESPONSE_PRIME)

/-- [glaze_joined::wire::prime::reduce]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.prime.reduce (x : Std.U64) : Result Std.U32 := do
  let i ← x >>> 20#i32
  let i1 ← 3#u64 * i
  let i2 ← wire.prime.LOW
  let i3 ← lift (x &&& i2)
  let a ← i1 + i3
  let i4 ← a >>> 20#i32
  let i5 ← 3#u64 * i4
  let i6 ← wire.prime.LOW
  let i7 ← lift (a &&& i6)
  let b ← i5 + i7
  let i8 ← b >>> 20#i32
  let i9 ← 3#u64 * i8
  let i10 ← wire.prime.LOW
  let i11 ← lift (b &&& i10)
  let c ← i9 + i11
  let i12 ← wire.prime.P
  let (less, borrow) ← lift (core.num.U64.overflowing_sub c i12)
  let i13 ← lift (UScalar.cast_fromBool .U64 borrow)
  let i14 ← core.hint.black_box i13
  let i15 ← core.num.U64.wrapping_neg i14
  let i16 ← wire.prime.P
  let i17 ← lift (i16 &&& i15)
  let i18 ← lift (core.num.U64.wrapping_add less i17)
  ok (UScalar.cast .U32 i18)

/-- [glaze_joined::wire::prime::reduce_signed]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.prime.reduce_signed (x : Std.I64) : Result Std.U32 := do
  let i ← wire.prime.P
  let i1 ← i <<< 42#i32
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← lift (core.num.I64.wrapping_add x i2)
  let i4 ← lift (IScalar.hcast .U64 i3)
  wire.prime.reduce i4

/-- [glaze_joined::wire::prime::mul]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.prime.mul (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 a)
  let i1 ← lift (UScalar.cast .U64 b)
  let i2 ← i * i1
  wire.prime.reduce i2

/-- [glaze_joined::wire::prime::inverse]: loop body 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.wire.prime.inverse_loop.body
  (base : Std.U32) (e : Std.U64) (acc : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U64 × Std.U32) Std.U32)
  := do
  if e > 0#u64
  then
    let i ← lift (e &&& 1#u64)
    let acc1 ← if i = 1#u64
               then wire.prime.mul acc base
               else ok acc
    let base1 ← wire.prime.mul base base
    let e1 ← e >>> 1#i32
    ok (cont (base1, e1, acc1))
  else ok (done acc)

/-- [glaze_joined::wire::prime::inverse]: loop 0:
    Source: 'glaze/joined/src/wire.rs' -/
@[rust_loop]
def _root_.glaze_joined.wire.prime.inverse_loop
  (base : Std.U32) (e : Std.U64) (acc : Std.U32) : Result Std.U32 := do
  loop
    (fun (base1, e1, acc1) => wire.prime.inverse_loop.body base1 e1 acc1)
    (base, e, acc)

/-- [glaze_joined::wire::prime::inverse]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.prime.inverse (x : Std.I64) : Result Std.U32 := do
  let base ← wire.prime.reduce_signed x
  let i ← wire.prime.P
  let e ← i - 2#u64
  wire.prime.inverse_loop base e 1#u32

/-- [glaze_joined::wire::prime::centre]:
    Source: 'glaze/joined/src/wire.rs' -/
def _root_.glaze_joined.wire.prime.centre (x : Std.U32) : Result Std.I64 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← 2#u64 * i
  let i2 ← wire.prime.P
  if i1 > i2
  then
    let i3 ← lift (UScalar.hcast .I64 x)
    let i4 ← wire.prime.P
    let i5 ← lift (UScalar.hcast .I64 i4)
    i3 - i5
  else ok (UScalar.hcast .I64 x)

end glaze_joined
