-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Draw
import Rust.Glaze.Funs.Normal
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.Tables
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::comb::far]:
    Source: 'glaze/core/src/comb.rs' -/
def _root_.glaze.comb.far (level : Std.I64) (window : Std.I64) : Result Std.U64 := do
  let i ← window / 2#i64
  let i1 ← level + i
  let i2 ← lift (IScalar.hcast .U64 i1)
  let i3 ← params.P
  let i4 ← i3 / 2#u64
  let i5 ← i2 + i4
  let i6 ← params.P
  i5 % i6

/-- [glaze::comb::add]:
    Source: 'glaze/core/src/comb.rs' -/
def _root_.glaze.comb.add (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let f ← glaze_proof.field.Fp.new a
  let f1 ← glaze_proof.field.Fp.new b
  let f2 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  glaze_proof.field.Fp.to_u64 f2

/-- [glaze::comb::exponential]: loop body 0:
    Source: 'glaze/core/src/comb.rs' -/
@[rust_loop_body]
def _root_.glaze.comb.exponential_loop0.body
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw) (k : Std.U64)
  («open» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw × Std.U64 ×
    Std.U64) (draw.Draw × Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, k, «open»))
  | some _ =>
    let (i, d1) ← draw.Draw.u64 d
    let open1 ← lift («open» &&& i)
    let k1 ← k + open1
    ok (cont (iter1, d1, k1, open1))

/-- [glaze::comb::exponential]: loop 0:
    Source: 'glaze/core/src/comb.rs' -/
@[rust_loop]
def _root_.glaze.comb.exponential_loop0
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw) (k : Std.U64)
  («open» : Std.U64) :
  Result (draw.Draw × Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, d1, k1, open1) => comb.exponential_loop0.body iter1 d1 k1
      open1)
    (iter, d, k, «open»)

/-- [glaze::comb::exponential]: loop body 1:
    Source: 'glaze/core/src/comb.rs' -/
@[rust_loop_body]
def _root_.glaze.comb.exponential_loop1.body
  (j : Std.U64) (iter : core.ops.range.Range Std.Usize) (point : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← lift (j ^^^ i1)
    let i3 ← normal.zero i2
    let i4 ← Array.index_usize tables.COMB i
    let i5 ← lift (i3 &&& i4)
    let point1 ← lift (point ||| i5)
    ok (cont (iter1, point1))

/-- [glaze::comb::exponential]: loop 1:
    Source: 'glaze/core/src/comb.rs' -/
@[rust_loop]
def _root_.glaze.comb.exponential_loop1
  (iter : core.ops.range.Range Std.Usize) (j : Std.U64) (point : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, point1) => comb.exponential_loop1.body j iter1 point1)
    (iter, point)

/-- [glaze::comb::exponential]:
    Source: 'glaze/core/src/comb.rs' -/
def _root_.glaze.comb.exponential
  (d : draw.Draw) (chain : Std.Usize) (far : Std.U64) :
  Result (Std.U64 × draw.Draw)
  := do
  let (d1, k, «open») ←
    comb.exponential_loop0 { start := 0#usize, «end» := chain } d 0#u64 1#u64
  let (i, d2) ← draw.Draw.u64 d1
  let j ← lift (i &&& 127#u64)
  let s ← lift (Array.to_slice tables.COMB)
  let i1 := Slice.len s
  let point ← comb.exponential_loop1 { start := 0#usize, «end» := i1 } j 0#u64
  let i2 ← params.UNITS_PER_LN2
  let i3 ← k * i2
  let near ← comb.add i3 point
  let i4 ← lift («open» ^^^ 1#u64)
  let i5 ← normal.zero i4
  let i6 ← lift (near ^^^ far)
  let i7 ← lift (i5 &&& i6)
  let i8 ← lift (near ^^^ i7)
  ok (i8, d2)

/-- [glaze::comb::share]: loop body 0:
    Source: 'glaze/core/src/comb.rs' -/
@[rust_loop_body]
def _root_.glaze.comb.share_loop.body
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec Std.U64) (last : glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec Std.U64) × glaze_proof.field.Fp) (draw.Draw × (alloc.vec.Vec
    Std.U64) × glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out, last))
  | some _ =>
    let i ← params.P
    let (s, d1) ← draw.Draw.below d i
    let f ← glaze_proof.field.Fp.new s
    let last1 ←
      glaze_proof.field.Fp.Insts.CoreOpsArithSubAssignFp.sub_assign last f
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, d1, out1, last1))

/-- [glaze::comb::share]: loop 0:
    Source: 'glaze/core/src/comb.rs' -/
@[rust_loop]
def _root_.glaze.comb.share_loop
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (out : alloc.vec.Vec Std.U64) (last : glaze_proof.field.Fp) :
  Result (draw.Draw × (alloc.vec.Vec Std.U64) × glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, d1, out1, last1) => comb.share_loop.body iter1 d1 out1 last1)
    (iter, d, out, last)

/-- [glaze::comb::share]:
    Source: 'glaze/core/src/comb.rs' -/
def _root_.glaze.comb.share
  (d : draw.Draw) (value : Std.U64) (t : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × draw.Draw)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U64 t
  let last ← glaze_proof.field.Fp.new value
  let (d1, out1, last1) ←
    comb.share_loop { start := 1#usize, «end» := t } d out last
  let i ← glaze_proof.field.Fp.to_u64 last1
  let out2 ← alloc.vec.Vec.push out1 i
  ok (out2, d1)

end glaze
