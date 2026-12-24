-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedKeys.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::grid::BITS]
    Source: 'glaze/joined/src/grid.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.grid.BITS : Std.U32 := 6#u32

/-- [glaze_joined::grid::bits]:
    Source: 'glaze/joined/src/grid.rs' -/
def _root_.glaze_joined.grid.bits (row : rows.Row) : Result Std.U32 := do
  if row.form.kind = form.LATE
  then if row.core.n > row.core.t
       then ok grid.BITS
       else ok 0#u32
  else ok 0#u32

/-- [glaze_joined::grid::floor]:
    Source: 'glaze/joined/src/grid.rs' -/
def _root_.glaze_joined.grid.floor (row : rows.Row) : Result (Array Std.I64 2#usize) := do
  let b ← glaze.params.Row.recentred row.core
  let on ← lift (IScalar.cast_fromBool .I64 b)
  let i ← glaze.params.Format.l row.core.format
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← glaze.params.Format.k row.core.format
  let i3 ← lift (UScalar.hcast .I64 i2)
  let i4 ← Array.index_usize (Array.make 2#usize [ i1, i3 ]) 0#usize
  let i5 ← on * i4
  let i6 ← i5 * 256#i64
  let i7 ← Array.index_usize row.core.widths 0#usize
  let i8 ← i6 * i7
  let i9 ← Array.index_usize row.core.widths 0#usize
  let i10 ← i8 * i9
  let i11 ← i10 / 20000#i64
  let i12 ← Array.index_usize (Array.make 2#usize [ i1, i3 ]) 1#usize
  let i13 ← on * i12
  let i14 ← i13 * 256#i64
  let i15 ← Array.index_usize row.core.widths 1#usize
  let i16 ← i14 * i15
  let i17 ← Array.index_usize row.core.widths 1#usize
  let i18 ← i16 * i17
  let i19 ← i18 / 20000#i64
  ok (Array.make 2#usize [ i11, i19 ])

/-- [glaze_joined::grid::fine]: loop body 1:
    Source: 'glaze/joined/src/grid.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.grid.fine_loop0_loop0.body
  (centre : Slice (Array Std.I64 256#usize)) (l : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (spare : Array Std.I64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    2#usize)) (Array Std.I64 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spare)
  | some i =>
    let a ← Slice.index_usize centre j
    let i1 ← Array.index_usize a i
    let i2 ← lift (i1 &&& 1#i64)
    let i3 ← 4#i64 * i2
    let i4 ← i3 - 1#i64
    let i5 ← lift (UScalar.cast_fromBool .Usize (j >= l))
    let i6 ← Array.index_usize spare i5
    let i7 ← i6 + i4
    let a1 ← Array.update spare i5 i7
    ok (cont (iter1, a1))

/-- [glaze_joined::grid::fine]: loop 1:
    Source: 'glaze/joined/src/grid.rs' -/
@[rust_loop]
def _root_.glaze_joined.grid.fine_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (centre : Slice (Array Std.I64 256#usize)) (l : Std.Usize)
  (spare : Array Std.I64 2#usize) (j : Std.Usize) :
  Result (Array Std.I64 2#usize)
  := do
  loop
    (fun (iter1, spare1) => grid.fine_loop0_loop0.body centre l j iter1 spare1)
    (iter, spare)

/-- [glaze_joined::grid::fine]: loop body 0:
    Source: 'glaze/joined/src/grid.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.grid.fine_loop0.body
  (centre : Slice (Array Std.I64 256#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (spare : Array Std.I64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    2#usize)) (Array Std.I64 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spare)
  | some j =>
    let spare1 ←
      grid.fine_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N } centre
        l spare j
    ok (cont (iter1, spare1))

/-- [glaze_joined::grid::fine]: loop 0:
    Source: 'glaze/joined/src/grid.rs' -/
@[rust_loop]
def _root_.glaze_joined.grid.fine_loop0
  (iter : core.ops.range.Range Std.Usize)
  (centre : Slice (Array Std.I64 256#usize)) (l : Std.Usize)
  (spare : Array Std.I64 2#usize) :
  Result (Array Std.I64 2#usize)
  := do
  loop
    (fun (iter1, spare1) => grid.fine_loop0.body centre l iter1 spare1)
    (iter, spare)

/-- [glaze_joined::grid::fine]:
    Source: 'glaze/joined/src/grid.rs' -/
def _root_.glaze_joined.grid.fine
  (centre : Slice (Array Std.I64 256#usize)) (l : Std.Usize) :
  Result Bool
  := do
  let spare := Array.repeat 2#usize 0#i64
  let i := Slice.len centre
  let spare1 ← grid.fine_loop0 { start := 0#usize, «end» := i } centre l spare
  let i1 ← Array.index_usize spare1 0#usize
  if i1 >= 0#i64
  then let i2 ← Array.index_usize spare1 1#usize
       ok (i2 >= 0#i64)
  else ok false

end glaze_joined
