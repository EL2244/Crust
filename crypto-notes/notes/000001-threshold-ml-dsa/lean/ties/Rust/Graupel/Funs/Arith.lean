-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::arith::if_negative]:
    Source: 'graupel/core/src/arith.rs' -/
def _root_.graupel.arith.if_negative (x : Std.U64) (m : Std.U64) : Result Std.U64 := do
  let i ← x >>> 62#i32
  let i1 ← lift (core.num.U64.wrapping_sub 0#u64 i)
  ok (m &&& i1)

/-- [graupel::arith::sub_mod]:
    Source: 'graupel/core/src/arith.rs' -/
def _root_.graupel.arith.sub_mod
  (a : Std.U64) (b : Std.U64) (m : Std.U64) : Result Std.U64 := do
  let x ← lift (core.num.U64.wrapping_sub a b)
  let i ← arith.if_negative x m
  ok (core.num.U64.wrapping_add x i)

/-- [graupel::arith::add_mod]:
    Source: 'graupel/core/src/arith.rs' -/
def _root_.graupel.arith.add_mod
  (a : Std.U64) (b : Std.U64) (m : Std.U64) : Result Std.U64 := do
  let i ← lift (core.num.U64.wrapping_sub m b)
  arith.sub_mod a i m

/-- [graupel::arith::add_all]: loop body 0:
    Source: 'graupel/core/src/arith.rs' -/
@[rust_loop_body]
def _root_.graupel.arith.add_all_loop.body
  (b : Slice Std.U64) (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← arith.add_mod i1 i2 m
    let s ← Slice.update a i i3
    ok (cont (iter1, s))

/-- [graupel::arith::add_all]: loop 0:
    Source: 'graupel/core/src/arith.rs' -/
@[rust_loop]
def _root_.graupel.arith.add_all_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (m : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => arith.add_all_loop.body b m iter1 a1)
    (iter, a)

/-- [graupel::arith::add_all]:
    Source: 'graupel/core/src/arith.rs' -/
def _root_.graupel.arith.add_all
  (a : Slice Std.U64) (b : Slice Std.U64) (m : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len a
  arith.add_all_loop { start := 0#usize, «end» := i } a b m

/-- [graupel::arith::sub_all]: loop body 0:
    Source: 'graupel/core/src/arith.rs' -/
@[rust_loop_body]
def _root_.graupel.arith.sub_all_loop.body
  (b : Slice Std.U64) (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← arith.sub_mod i1 i2 m
    let s ← Slice.update a i i3
    ok (cont (iter1, s))

/-- [graupel::arith::sub_all]: loop 0:
    Source: 'graupel/core/src/arith.rs' -/
@[rust_loop]
def _root_.graupel.arith.sub_all_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (m : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => arith.sub_all_loop.body b m iter1 a1)
    (iter, a)

/-- [graupel::arith::sub_all]:
    Source: 'graupel/core/src/arith.rs' -/
def _root_.graupel.arith.sub_all
  (a : Slice Std.U64) (b : Slice Std.U64) (m : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len a
  arith.sub_all_loop { start := 0#usize, «end» := i } a b m

end graupel
