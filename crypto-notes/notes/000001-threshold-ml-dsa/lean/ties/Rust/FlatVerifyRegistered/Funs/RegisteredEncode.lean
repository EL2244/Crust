-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::encode::turned]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.turned_loop.body
  (position : Std.U32) (iter : core.ops.range.Range Std.Usize) (turn : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turn)
  | some b =>
    let i ← position >>> b
    let i1 ← lift (i &&& 1#u32)
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← registered.LOG_COSET - 1#usize
    let i4 ← i3 - b
    let i5 ← i2 <<< i4
    let turn1 ← turn + i5
    ok (cont (iter1, turn1))

/-- [aggregate_flat_verify_registered::registered::encode::turned]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.turned_loop
  (iter : core.ops.range.Range Std.Usize) (position : Std.U32) (turn : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, turn1) => registered.encode.turned_loop.body position iter1
      turn1)
    (iter, turn)

/-- [aggregate_flat_verify_registered::registered::encode::turned]:
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.encode.turned (position : Std.U32) : Result Std.U64 := do
  registered.encode.turned_loop
    { start := 0#usize, «end» := registered.LOG_COSET } position 0#u64

/-- [aggregate_flat_verify_registered::registered::encode::Q]
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.encode.Q : Result Std.U64 := ok (UScalar.cast .U64 fq.Q)

/-- [aggregate_flat_verify_registered::registered::encode::base]:
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.base (m : Std.U64) : Result Std.U64 := do
  let i ← registered.encode.Q
  if m = i
  then ok 10#u64
  else ok 3#u64

/-- [aggregate_flat_verify_registered::registered::encode::P]
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.registered.encode.P : Result Std.U64 := fp.P

/-- [aggregate_flat_verify_registered::registered::encode::mul]:
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.mul
  (M : Std.U64) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← registered.encode.P
  if M = i
  then fp.mulp a b
  else let i1 ← a * b
       i1 % M

/-- [aggregate_flat_verify_registered::registered::encode::pow]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.pow_loop.body
  (M : Std.U64) (a : Std.U64) (e1 : Std.U64) (r : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64 × Std.U64) Std.U64)
  := do
  if e1 != 0#u64
  then
    let i ← lift (e1 &&& 1#u64)
    let r1 ← if i = 1#u64
             then registered.encode.mul M r a
             else ok r
    let a1 ← registered.encode.mul M a a
    let e2 ← e1 >>> 1#i32
    ok (cont (a1, e2, r1))
  else ok (done r)

/-- [aggregate_flat_verify_registered::registered::encode::pow]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.pow_loop
  (M : Std.U64) (a : Std.U64) (e1 : Std.U64) (r : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (a1, e2, r1) => registered.encode.pow_loop.body M a1 e2 r1)
    (a, e1, r)

/-- [aggregate_flat_verify_registered::registered::encode::pow]:
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.encode.pow
  (M : Std.U64) (a : Std.U64) (e1 : Std.U64) : Result Std.U64 := do
  registered.encode.pow_loop M a e1 1#u64

/-- [aggregate_flat_verify_registered::registered::encode::point]:
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.point
  (M : Std.U64) (position : Std.U32) : Result Std.U64 := do
  let i ← position >>> registered.LOG_COSET
  let coset ← lift (UScalar.cast .U64 i)
  let i1 ← registered.encode.base M
  let i2 ← registered.encode.turned position
  let i3 ← M - 1#u64
  let i4 ← i3 >>> registered.LOG_COSET
  let i5 ← i2 * i4
  let i6 ← coset + i5
  registered.encode.pow M i1 i6

/-- [aggregate_flat_verify_registered::registered::points]:
    Source: 'aggregate/flat-verify/src/registered.rs' -/
def _root_.aggregate_flat_verify_registered.registered.points (position : Std.U32) : Result (Std.U32 × Std.U64) := do
  let i ← registered.encode.point 8380417#u64 position
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← registered.encode.point 2199021936641#u64 position
  ok (i1, i2)

/-- [aggregate_flat_verify_registered::registered::encode::BLOCKS]
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.encode.BLOCKS : Result Std.Usize := do
  let i ← registered.LOG_COSET - registered.LOG_PLACES
  1#usize <<< i

/-- [aggregate_flat_verify_registered::registered::encode::BLOCK]
    Source: 'aggregate/flat-verify/src/registered/encode.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.encode.BLOCK : Result Std.Usize :=
  1#usize <<< registered.LOG_PLACES

end aggregate_flat_verify_registered
