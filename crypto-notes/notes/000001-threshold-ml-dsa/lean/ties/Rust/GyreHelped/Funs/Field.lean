-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::field::neg]:
    Source: 'gyre-helped/src/field.rs' -/
def _root_.gyre_helped.field.neg (x : Std.U32) : Result Std.U32 := do
  mldsa.ring.sub 0#u32 x

/-- [gyre_helped::field::pow]: loop body 0:
    Source: 'gyre-helped/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.field.pow_loop.body
  (result : Std.U32) (base : Std.U32) (rest : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U32) Std.U32)
  := do
  if rest > 0#u32
  then
    let i ← rest % 2#u32
    let result1 ← if i = 1#u32
                  then mldsa.ring.mul result base
                  else ok result
    let base1 ← mldsa.ring.mul base base
    let rest1 ← rest / 2#u32
    ok (cont (result1, base1, rest1))
  else ok (done result)

/-- [gyre_helped::field::pow]: loop 0:
    Source: 'gyre-helped/src/field.rs' -/
@[rust_loop]
def _root_.gyre_helped.field.pow_loop
  (result : Std.U32) (base : Std.U32) (rest : Std.U32) : Result Std.U32 := do
  loop
    (fun (result1, base1, rest1) => field.pow_loop.body result1 base1 rest1)
    (result, base, rest)

/-- [gyre_helped::field::pow]:
    Source: 'gyre-helped/src/field.rs' -/
@[reducible]
def _root_.gyre_helped.field.pow (a : Std.U32) (e : Std.U32) : Result Std.U32 := do
  field.pow_loop 1#u32 a e

/-- [gyre_helped::field::inverse]:
    Source: 'gyre-helped/src/field.rs' -/
def _root_.gyre_helped.field.inverse (a : Std.U32) : Result Std.U32 := do
  let i ← mldsa.ring.Q - 2#u32
  field.pow a i

end gyre_helped
