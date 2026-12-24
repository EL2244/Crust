-- Written by code/translate.sh from the crate moulin-lines. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinLines.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_lines

variable [X : moulin_majority.Ext]

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::length]:
    Source: 'moulin/lines/src/transform.rs' -/
def _root_.moulin_lines.transform.Transform.length
  (self : transform.Transform) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.roots
  2#usize * i

/-- [moulin_lines::transform::join]: loop body 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.transform.join_loop.body
  (m : Std.Usize) (inverse : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let a ← Slice.index_usize x j
    let i ← m + j
    let b ← Slice.index_usize x i
    let f ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add a b
    let x1 ← Slice.update x j f
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub a b
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul inverse f1
    let i1 ← m + j
    let s ← Slice.update x1 i1 f2
    ok (cont (iter1, s))

/-- [moulin_lines::transform::join]: loop 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop]
def _root_.moulin_lines.transform.join_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (m : Std.Usize) (inverse : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => transform.join_loop.body m inverse iter1 x1)
    (iter, x)

/-- [moulin_lines::transform::join]:
    Source: 'moulin/lines/src/transform.rs' -/
@[reducible]
def _root_.moulin_lines.transform.join
  (x : Slice moulin_core.field.Fp) (m : Std.Usize)
  (inverse : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  transform.join_loop { start := 0#usize, «end» := m } x m inverse

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::backward]: loop body 1:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.transform.Transform.backward_loop0_loop0.body
  (self : transform.Transform) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (transform.Transform × (Slice
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some i =>
    let i1 ← 2#usize * m
    let i2 ← i1 * i
    let i3 ← 2#usize * m
    let i4 ← i + 1#usize
    let i5 ← i3 * i4
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) x
        { start := i2, «end» := i5 }
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) self.inverses i
    let s1 ← transform.join s m f
    let x1 := index_mut_back s1
    ok (cont (iter1, x1))

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::backward]: loop 1:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop]
def _root_.moulin_lines.transform.Transform.backward_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : transform.Transform)
  (x : Slice moulin_core.field.Fp) (m : Std.Usize) :
  Result (transform.Transform × (Slice moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, x1) => transform.Transform.backward_loop0_loop0.body self m
      iter1 x1)
    (iter, x)

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::backward]: loop body 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.transform.Transform.backward_loop0.body
  (self : transform.Transform) (x : Slice moulin_core.field.Fp) (m : Std.Usize)
  (blocks : Std.Usize) :
  Result (ControlFlow (transform.Transform × (Slice moulin_core.field.Fp) ×
    Std.Usize × Std.Usize) (Slice moulin_core.field.Fp))
  := do
  if blocks > 0#usize
  then
    let (self1, x1) ←
      transform.Transform.backward_loop0_loop0
        { start := 0#usize, «end» := blocks } self x m
    let m1 ← m * 2#usize
    let blocks1 ← blocks / 2#usize
    ok (cont (self1, x1, m1, blocks1))
  else ok (done x)

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::backward]: loop 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop]
def _root_.moulin_lines.transform.Transform.backward_loop0
  (self : transform.Transform) (x : Slice moulin_core.field.Fp) (m : Std.Usize)
  (blocks : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (self1, x1, m1, blocks1) => transform.Transform.backward_loop0.body
      self1 x1 m1 blocks1)
    (self, x, m, blocks)

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::backward]:
    Source: 'moulin/lines/src/transform.rs' -/
def _root_.moulin_lines.transform.Transform.backward
  (self : transform.Transform) (x : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len x
  let i1 ← transform.Transform.length self
  massert (i = i1)
  let i2 := Slice.len x
  let blocks ← i2 / 2#usize
  transform.Transform.backward_loop0 self x 1#usize blocks

/-- [moulin_lines::transform::split]: loop body 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.transform.split_loop.body
  (m : Std.Usize) (root : moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let a ← Slice.index_usize x j
    let i ← m + j
    let f ← Slice.index_usize x i
    let t ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul root f
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add a t
    let x1 ← Slice.update x j f1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub a t
    let i1 ← m + j
    let s ← Slice.update x1 i1 f2
    ok (cont (iter1, s))

/-- [moulin_lines::transform::split]: loop 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop]
def _root_.moulin_lines.transform.split_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp)
  (m : Std.Usize) (root : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, x1) => transform.split_loop.body m root iter1 x1)
    (iter, x)

/-- [moulin_lines::transform::split]:
    Source: 'moulin/lines/src/transform.rs' -/
@[reducible]
def _root_.moulin_lines.transform.split
  (x : Slice moulin_core.field.Fp) (m : Std.Usize)
  (root : moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  transform.split_loop { start := 0#usize, «end» := m } x m root

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::forward]: loop body 1:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.transform.Transform.forward_loop0_loop0.body
  (self : transform.Transform) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (transform.Transform × (Slice
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some i =>
    let i1 ← 2#usize * m
    let i2 ← i1 * i
    let i3 ← 2#usize * m
    let i4 ← i + 1#usize
    let i5 ← i3 * i4
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp) x
        { start := i2, «end» := i5 }
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) self.roots i
    let s1 ← transform.split s m f
    let x1 := index_mut_back s1
    ok (cont (iter1, x1))

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::forward]: loop 1:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop]
def _root_.moulin_lines.transform.Transform.forward_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : transform.Transform)
  (x : Slice moulin_core.field.Fp) (m : Std.Usize) :
  Result (transform.Transform × (Slice moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, x1) => transform.Transform.forward_loop0_loop0.body self m
      iter1 x1)
    (iter, x)

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::forward]: loop body 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.transform.Transform.forward_loop0.body
  (self : transform.Transform) (x : Slice moulin_core.field.Fp) (m : Std.Usize)
  (blocks : Std.Usize) :
  Result (ControlFlow (transform.Transform × (Slice moulin_core.field.Fp) ×
    Std.Usize × Std.Usize) (Slice moulin_core.field.Fp))
  := do
  if m > 0#usize
  then
    let (self1, x1) ←
      transform.Transform.forward_loop0_loop0
        { start := 0#usize, «end» := blocks } self x m
    let m1 ← m / 2#usize
    let blocks1 ← blocks * 2#usize
    ok (cont (self1, x1, m1, blocks1))
  else ok (done x)

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::forward]: loop 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop]
def _root_.moulin_lines.transform.Transform.forward_loop0
  (self : transform.Transform) (x : Slice moulin_core.field.Fp) (m : Std.Usize)
  (blocks : Std.Usize) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (self1, x1, m1, blocks1) => transform.Transform.forward_loop0.body
      self1 x1 m1 blocks1)
    (self, x, m, blocks)

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::forward]:
    Source: 'moulin/lines/src/transform.rs' -/
def _root_.moulin_lines.transform.Transform.forward
  (self : transform.Transform) (x : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i := Slice.len x
  let i1 ← transform.Transform.length self
  massert (i = i1)
  let i2 := Slice.len x
  let m ← i2 / 2#usize
  transform.Transform.forward_loop0 self x m 1#usize

/-- [moulin_lines::transform::table]: loop body 1:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.transform.table_loop0_loop0.body
  (step : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) out i
    let root ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f step
    let out1 ← alloc.vec.Vec.push out root
    ok (cont (iter1, out1))

/-- [moulin_lines::transform::table]: loop 1:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop]
def _root_.moulin_lines.transform.table_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) (step : moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, out1) => transform.table_loop0_loop0.body step iter1 out1)
    (iter, out)

/-- [moulin_lines::transform::table]: loop body 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop_body]
def _root_.moulin_lines.transform.table_loop0.body
  (no_square : moulin_core.field.Fp) (count : Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) (m : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec moulin_core.field.Fp) × Std.Usize)
    (alloc.vec.Vec moulin_core.field.Fp))
  := do
  if m < count
  then
    let i ← moulin_core.field.P
    let i1 ← i - 1#u64
    let i2 ← lift (UScalar.cast .U64 m)
    let i3 ← 4#u64 * i2
    let i4 ← i1 / i3
    let step ← moulin_core.field.Fp.pow no_square i4
    let out1 ←
      transform.table_loop0_loop0 { start := 0#usize, «end» := m } out step
    let m1 ← m * 2#usize
    ok (cont (out1, m1))
  else ok (done out)

/-- [moulin_lines::transform::table]: loop 0:
    Source: 'moulin/lines/src/transform.rs' -/
@[rust_loop]
def _root_.moulin_lines.transform.table_loop0
  (no_square : moulin_core.field.Fp) (count : Std.Usize)
  (out : alloc.vec.Vec moulin_core.field.Fp) (m : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (out1, m1) => transform.table_loop0.body no_square count out1 m1)
    (out, m)

/-- [moulin_lines::transform::table]:
    Source: 'moulin/lines/src/transform.rs' -/
def _root_.moulin_lines.transform.table
  (no_square : moulin_core.field.Fp) (count : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  let out := alloc.vec.Vec.with_capacity moulin_core.field.Fp count
  let out1 ← alloc.vec.Vec.push out moulin_core.field.Fp.ONE
  transform.table_loop0 no_square count out1 1#usize

/-- [moulin_lines::transform::LONGEST]
    Source: 'moulin/lines/src/transform.rs' -/
@[global_simps, irreducible]
def _root_.moulin_lines.transform.LONGEST : Result Std.Usize := 1#usize <<< 17#i32

/-- [moulin_lines::transform::{moulin_lines::transform::Transform}::new]:
    Source: 'moulin/lines/src/transform.rs' -/
def _root_.moulin_lines.transform.Transform.new
  (length : Std.Usize) : Result transform.Transform := do
  massert (length >= 2#usize)
  let i ← transform.LONGEST
  massert (length <= i)
  let i1 ← length - 1#usize
  let i2 ← lift (length &&& i1)
  massert (i2 = 0#usize)
  let seven ← moulin_core.field.Fp.reduce 7#u64
  let i3 ← length / 2#usize
  let v ← transform.table seven i3
  let f ← moulin_core.field.Fp.inv seven
  let i4 ← length / 2#usize
  let v1 ← transform.table f i4
  ok { roots := v, inverses := v1 }

end moulin_lines
