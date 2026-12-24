-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::outer::points::CANTOR]: loop body 0:
    Source: 'aggregate/verify/src/outer/points.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.points.CANTOR_loop.body
  (b : Array Std.U64 64#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 64#usize) × Std.Usize) (Array Std.U64
    64#usize))
  := do
  if i > 0#usize
  then
    let i1 ← Array.index_usize b i
    let i2 ← Array.index_usize b i
    let i3 ← field.kmul_const i1 i2
    let i4 ← Array.index_usize b i
    let i5 ← i - 1#usize
    let i6 ← lift (i3 ^^^ i4)
    let a ← Array.update b i5 i6
    let i7 ← i - 1#usize
    ok (cont (a, i7))
  else ok (done b)

/-- [aggregate_verify::outer::points::CANTOR]: loop 0:
    Source: 'aggregate/verify/src/outer/points.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.points.CANTOR_loop
  (b : Array Std.U64 64#usize) (i : Std.Usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (b1, i1) => outer.points.CANTOR_loop.body b1 i1)
    (b, i)

/-- [aggregate_verify::outer::points::CANTOR]
    Source: 'aggregate/verify/src/outer/points.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.outer.points.CANTOR : Result (Array Std.U64 64#usize) :=
  do
  let b := Array.repeat 64#usize 0#u64
  let a ← Array.update b 63#usize 11367992523182059956#u64
  let b1 ← outer.points.CANTOR_loop a 63#usize
  let i ← Array.index_usize b1 0#usize
  massert (i = 1#u64)
  let i1 ← Array.index_usize b1 1#usize
  massert (i1 = 1858076378458151938#u64)
  let i2 ← Array.index_usize b1 2#usize
  massert (i2 = 11637837820279650196#u64)
  let i3 ← Array.index_usize b1 3#usize
  massert (i3 = 6753221685647269128#u64)
  let i4 ← Array.index_usize b1 8#usize
  massert (i4 = 4649888325312328428#u64)
  ok b1

/-- [aggregate_verify::outer::points::omega]: loop body 0:
    Source: 'aggregate/verify/src/outer/points.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.points.omega_loop.body
  (x : Std.U64) (r : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64) Std.U64)
  := do
  if x != 0#u64
  then
    let a ← outer.points.CANTOR
    let i ← core.num.U64.trailing_zeros x
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← Array.index_usize a i1
    let r1 ← lift (r ^^^ i2)
    let i3 ← x - 1#u64
    let x1 ← lift (x &&& i3)
    ok (cont (x1, r1))
  else ok (done r)

/-- [aggregate_verify::outer::points::omega]: loop 0:
    Source: 'aggregate/verify/src/outer/points.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.points.omega_loop (x : Std.U64) (r : Std.U64) : Result Std.U64 := do
  loop
    (fun (x1, r1) => outer.points.omega_loop.body x1 r1)
    (x, r)

/-- [aggregate_verify::outer::points::omega]:
    Source: 'aggregate/verify/src/outer/points.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.points.omega (x : Std.U64) : Result Std.U64 := do
  outer.points.omega_loop x 0#u64

end aggregate_verify
