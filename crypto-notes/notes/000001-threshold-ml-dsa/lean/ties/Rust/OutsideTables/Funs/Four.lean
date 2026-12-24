-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::four::times]: loop body 1:
    Source: 'outside-tables/src/four.rs' -/
@[rust_loop_body]
def _root_.outside_tables.four.times_loop0_loop0.body
  (a : Slice Std.U64) (b : Slice Std.U64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b j
    let x ← seed_engine.large.mul i1 i2
    let i3 ← i + j
    let i4 ← i3 % 4#usize
    let i5 ← Array.index_usize out i4
    let i6 ← i + j
    let x1 ← if i6 < 4#usize
             then ok x
             else seed_engine.large.mul x 31#u64
    let i7 ← seed_engine.large.add i5 x1
    let i8 ← i + j
    let i9 ← i8 % 4#usize
    let a1 ← Array.update out i9 i7
    ok (cont (iter1, a1))

/-- [outside_tables::four::times]: loop 1:
    Source: 'outside-tables/src/four.rs' -/
@[rust_loop]
def _root_.outside_tables.four.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (out : Array Std.U64 4#usize) (i : Std.Usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => four.times_loop0_loop0.body a b i iter1 out1)
    (iter, out)

/-- [outside_tables::four::times]: loop body 0:
    Source: 'outside-tables/src/four.rs' -/
@[rust_loop_body]
def _root_.outside_tables.four.times_loop0.body
  (a : Slice Std.U64) (b : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      four.times_loop0_loop0 { start := 0#usize, «end» := 4#usize } a b out i
    ok (cont (iter1, out1))

/-- [outside_tables::four::times]: loop 0:
    Source: 'outside-tables/src/four.rs' -/
@[rust_loop]
def _root_.outside_tables.four.times_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => four.times_loop0.body a b iter1 out1)
    (iter, out)

/-- [outside_tables::four::times]:
    Source: 'outside-tables/src/four.rs' -/
def _root_.outside_tables.four.times
  (a : Slice Std.U64) (b : Slice Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let out := Array.repeat 4#usize 0#u64
  four.times_loop0 { start := 0#usize, «end» := 4#usize } a b out

/-- [outside_tables::four::circ]:
    Source: 'outside-tables/src/four.rs' -/
def _root_.outside_tables.four.circ
  (f : Slice Std.U64) (y : Slice Std.U64) :
  Result (Array Std.U64 6#usize)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) f { «end» := 4#usize }
  let a ← four.times s y
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U64) f { start := 4#usize, «end» := 8#usize }
  let b ← four.times s1 y
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize a 1#usize
  let i2 ← Array.index_usize a 2#usize
  let i3 ← Array.index_usize a 3#usize
  let i4 ← Array.index_usize b 0#usize
  let i5 ← Array.index_usize b 1#usize
  ok (Array.make 6#usize [ i, i1, i2, i3, i4, i5 ])

end outside_tables
