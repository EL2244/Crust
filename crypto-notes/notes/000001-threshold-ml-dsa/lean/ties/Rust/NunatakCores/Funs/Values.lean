-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::values::scatter]: loop body 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.scatter_loop0_loop0.body
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (places : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (part : Slice T)
  (x : Std.Usize) (iter : core.ops.range.Range Std.Usize) (all : Slice T)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T) ×
    Std.Usize) ((Slice T) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, «at»))
  | some r =>
    let i ← x * places
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let i2 ← i + i1
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice T) all { start := i2 }
    let (_, i3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := i3 }
    let (_, i4) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let i5 ← «at» + i4
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        T) part { start := «at», «end» := i5 }
    let s3 ← core.slice.Slice.copy_from_slice coremarkerCopyInst s1 s2
    let (_, i6) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let at1 ← «at» + i6
    let s4 := index_mut_back1 s3
    let all1 := index_mut_back s4
    ok (cont (iter1, all1, at1))

/-- [nunatak_cores::values::scatter]: loop 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.scatter_loop0_loop0
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (iter : core.ops.range.Range Std.Usize) (all : Slice T) (places : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (part : Slice T)
  («at» : Std.Usize) (x : Std.Usize) :
  Result ((Slice T) × Std.Usize)
  := do
  loop
    (fun (iter1, all1, at1) => values.scatter_loop0_loop0.body
      coremarkerCopyInst places runs part x iter1 all1 at1)
    (iter, all, «at»)

/-- [nunatak_cores::values::scatter]: loop body 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.scatter_loop0.body
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (places : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (part : Slice T)
  (iter : core.ops.range.Range Std.Usize) (all : Slice T) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T) ×
    Std.Usize) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some x =>
    let i := alloc.vec.Vec.len runs
    let (all1, at1) ←
      values.scatter_loop0_loop0 coremarkerCopyInst
        { start := 0#usize, «end» := i } all places runs part «at» x
    ok (cont (iter1, all1, at1))

/-- [nunatak_cores::values::scatter]: loop 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.scatter_loop0
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (iter : core.ops.range.Range Std.Usize) (all : Slice T) (places : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (part : Slice T)
  («at» : Std.Usize) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, all1, at1) => values.scatter_loop0.body coremarkerCopyInst
      places runs part iter1 all1 at1)
    (iter, all, «at»)

/-- [nunatak_cores::values::scatter]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.scatter
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (all : Slice T)
  (places : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (part : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len all
  let i1 ← i / places
  values.scatter_loop0 coremarkerCopyInst { start := 0#usize, «end» := i1 } all
    places runs part 0#usize

/-- [nunatak_cores::values::gather_bits]: loop body 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.gather_bits_loop0_loop0.body
  (all : Slice Std.U64) («from» : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (a : Std.Usize)
  (b : Std.Usize) («at» : Std.Usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (part : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some c =>
    let i ← c * a
    let i1 ← c + 1#usize
    let i2 ← i1 * a
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) part
        { start := i, «end» := i2 }
    let i3 ← c * b
    let i4 ← c + 1#usize
    let i5 ← i4 * b
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) all { start := i3, «end» := i5 }
    let (i6, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let i7 ← «from» + i6
    let (_, i8) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let s2 ← seed_engine.wire.copy_bits s «at» s1 i7 i8
    let part1 := index_mut_back s2
    ok (cont (iter1, part1))

/-- [nunatak_cores::values::gather_bits]: loop 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.gather_bits_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (part : Slice Std.U64)
  (all : Slice Std.U64) («from» : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (a : Std.Usize)
  (b : Std.Usize) («at» : Std.Usize) (r : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, part1) => values.gather_bits_loop0_loop0.body all «from» runs
      a b «at» r iter1 part1)
    (iter, part)

/-- [nunatak_cores::values::gather_bits]: loop body 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.gather_bits_loop0.body
  (all : Slice Std.U64) («from» : Std.Usize) (m : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (a : Std.Usize)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (part : Slice Std.U64) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.Usize) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some r =>
    let part1 ←
      values.gather_bits_loop0_loop0 { start := 0#usize, «end» := m } part all
        «from» runs a b «at» r
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let at1 ← «at» + i
    ok (cont (iter1, part1, at1))

/-- [nunatak_cores::values::gather_bits]: loop 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.gather_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (part : Slice Std.U64)
  (all : Slice Std.U64) («from» : Std.Usize) (m : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (a : Std.Usize)
  (b : Std.Usize) («at» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, part1, at1) => values.gather_bits_loop0.body all «from» m runs
      a b iter1 part1 at1)
    (iter, part, «at»)

/-- [nunatak_cores::values::gather_bits]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.gather_bits
  (part : Slice Std.U64) («to» : Std.Usize) (all : Slice Std.U64)
  («from» : Std.Usize) (m : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len part
  let a ← i / m
  let i1 := Slice.len all
  let b ← i1 / m
  let i2 := alloc.vec.Vec.len runs
  values.gather_bits_loop0 { start := 0#usize, «end» := i2 } part all «from» m
    runs a b «to»

/-- [nunatak_cores::values::weight]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.weight (i : Std.Usize) : Result Std.U32 := do
  if i < 10#usize
  then 1#u32 <<< i
  else let i1 ← 1#u32 <<< i
       let i2 ← i - 10#usize
       let i3 ← 1#u32 <<< i2
       i1 - i3

/-- [nunatak_cores::values::gather]: loop body 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.gather_loop0_loop0.body
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (all : Slice T)
  (places : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (x : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ← x * places
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let i2 ← i + i1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice T) all { start := i2 }
    let (_, i3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := i3 }
    let out1 ←
      alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out s1
    ok (cont (iter1, out1))

/-- [nunatak_cores::values::gather]: loop 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.gather_loop0_loop0
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (iter : core.ops.range.Range Std.Usize) (all : Slice T) (places : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (out : alloc.vec.Vec T)
  (x : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => values.gather_loop0_loop0.body coremarkerCopyInst all
      places runs x iter1 out1)
    (iter, out)

/-- [nunatak_cores::values::gather]: loop body 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.gather_loop0.body
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (all : Slice T)
  (places : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i := alloc.vec.Vec.len runs
    let out1 ←
      values.gather_loop0_loop0 coremarkerCopyInst
        { start := 0#usize, «end» := i } all places runs out x
    ok (cont (iter1, out1))

/-- [nunatak_cores::values::gather]: loop 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.gather_loop0
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (iter : core.ops.range.Range Std.Usize) (all : Slice T) (places : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => values.gather_loop0.body coremarkerCopyInst all
      places runs iter1 out1)
    (iter, out)

/-- [nunatak_cores::values::gather]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.gather
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (all : Slice T)
  (places : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len all
  let i1 ← i / places
  let i2 ← values.count runs
  let i3 ← i1 * i2
  let out := alloc.vec.Vec.with_capacity T i3
  let i4 := Slice.len all
  let i5 ← i4 / places
  values.gather_loop0 coremarkerCopyInst { start := 0#usize, «end» := i5 } all
    places runs out

/-- [nunatak_cores::values::add_plane]: loop body 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.add_plane_loop0_loop0.body
  (weight : Std.U32) (half : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (part : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some i =>
    let i1 ← Slice.index_usize part i
    let i2 ← half >>> i
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← core.num.U32.wrapping_neg i3
    let i5 ← lift (weight &&& i4)
    let i6 ← lift (core.num.U32.wrapping_add i1 i5)
    let s ← Slice.update part i i6
    ok (cont (iter1, s))

/-- [nunatak_cores::values::add_plane]: loop 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.add_plane_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U32) (half : Std.U32)
  (part : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, part1) => values.add_plane_loop0_loop0.body weight half iter1
      part1)
    (iter, part)

/-- [nunatak_cores::values::add_plane]: loop body 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.add_plane_loop0.body
  (bits : Slice Std.U64) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values1)
  | some h =>
    let i ← h / 2#usize
    let i1 ← Slice.index_usize bits i
    let i2 ← h % 2#usize
    let i3 ← 32#usize * i2
    let i4 ← i1 >>> i3
    let half ← lift (UScalar.cast .U32 i4)
    let i5 ← 32#usize * h
    let (part, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) values1
        { start := i5 }
    let i6 := Slice.len part
    let i7 ← if i6 < 32#usize
             then ok (Slice.len part)
             else ok 32#usize
    let part1 ←
      values.add_plane_loop0_loop0 { start := 0#usize, «end» := i7 } weight
        half part
    let values2 := index_mut_back part1
    ok (cont (iter1, values2))

/-- [nunatak_cores::values::add_plane]: loop 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.add_plane_loop0
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  (bits : Slice Std.U64) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values2) => values.add_plane_loop0.body bits weight iter1
      values2)
    (iter, values1)

/-- [nunatak_cores::values::add_plane]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.add_plane
  (values1 : Slice Std.U32) (bits : Slice Std.U64) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len values1
  let i1 ← core.num.Usize.div_ceil i 32#usize
  values.add_plane_loop0 { start := 0#usize, «end» := i1 } values1 bits weight

/-- [nunatak_cores::values::turn]: loop body 2:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.turn_loop0_loop0_loop0.body
  (step : Std.Usize) (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← i1 >>> step
    let i3 ← i + step
    let i4 ← Array.index_usize x i3
    let i5 ← lift (i2 ^^^ i4)
    let t ← lift (i5 &&& mask)
    let i6 ← t <<< step
    let i7 ← Array.index_usize x i
    let i8 ← lift (i7 ^^^ i6)
    let x1 ← Array.update x i i8
    let i9 ← i + step
    let i10 ← Array.index_usize x1 i9
    let i11 ← lift (i10 ^^^ t)
    let a ← Array.update x1 i9 i11
    ok (cont (iter1, a))

/-- [nunatak_cores::values::turn]: loop 2:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.turn_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 32#usize)
  (step : Std.Usize) (mask : Std.U64) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, x1) => values.turn_loop0_loop0_loop0.body step mask iter1 x1)
    (iter, x)

/-- [nunatak_cores::values::turn]: loop body 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.turn_loop0_loop0.body
  (step : Std.Usize) (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some block =>
    let i ← 2#usize * step
    let i1 ← i * block
    let i2 ← 2#usize * step
    let i3 ← i2 * block
    let i4 ← i3 + step
    let x1 ←
      values.turn_loop0_loop0_loop0 { start := i1, «end» := i4 } x step mask
    ok (cont (iter1, x1))

/-- [nunatak_cores::values::turn]: loop 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.turn_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 32#usize)
  (step : Std.Usize) (mask : Std.U64) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, x1) => values.turn_loop0_loop0.body step mask iter1 x1)
    (iter, x)

/-- [nunatak_cores::values::turn]: loop body 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.turn_loop0.body
  (x : Array Std.U64 32#usize) (step : Std.Usize) (mask : Std.U64) :
  Result (ControlFlow ((Array Std.U64 32#usize) × Std.Usize × Std.U64) (Array
    Std.U64 32#usize))
  := do
  if step > 0#usize
  then
    let i ← 16#usize / step
    let x1 ←
      values.turn_loop0_loop0 { start := 0#usize, «end» := i } x step mask
    let step1 ← step / 2#usize
    let i1 ← mask <<< step1
    let mask1 ← lift (mask ^^^ i1)
    ok (cont (x1, step1, mask1))
  else ok (done x)

/-- [nunatak_cores::values::turn]: loop 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.turn_loop0
  (x : Array Std.U64 32#usize) (step : Std.Usize) (mask : Std.U64) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (x1, step1, mask1) => values.turn_loop0.body x1 step1 mask1)
    (x, step, mask)

/-- [nunatak_cores::values::turn]:
    Source: 'nunatak-cores/src/values.rs' -/
@[reducible]
def _root_.nunatak_cores.values.turn
  (x : Array Std.U64 32#usize) : Result (Array Std.U64 32#usize) := do
  values.turn_loop0 x 16#usize 281470681808895#u64

/-- [nunatak_cores::values::planes]: loop body 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.planes_loop0_loop0.body
  (values1 : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize values1 i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (i &&& 32#usize)
    let i4 ← i2 <<< i3
    let i5 ← i % 32#usize
    let i6 ← Array.index_usize x i5
    let i7 ← lift (i6 ||| i4)
    let a ← Array.update x i5 i7
    ok (cont (iter1, a))

/-- [nunatak_cores::values::planes]: loop 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.planes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  (x : Array Std.U64 32#usize) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, x1) => values.planes_loop0_loop0.body values1 iter1 x1)
    (iter, x)

/-- [nunatak_cores::values::planes]: loop body 2:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.planes_loop0_loop1.body
  (x : Array Std.U64 32#usize) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← Array.index_usize x b
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) out b
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        w
    let v1 := index_mut_back1 i
    let out1 := index_mut_back v1
    ok (cont (iter1, out1))

/-- [nunatak_cores::values::planes]: loop 2:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.planes_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 32#usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (w : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => values.planes_loop0_loop1.body x w iter1 out1)
    (iter, out)

/-- [nunatak_cores::values::planes]: loop body 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.planes_loop0.body
  (values1 : Slice Std.U32) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 32#usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))) ((Array Std.U64
    32#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, out))
  | some w =>
    let x1 := Array.repeat 32#usize 0#u64
    let i ← 64#usize * w
    let i1 := Slice.len values1
    let i2 ← w + 1#usize
    let i3 ← 64#usize * i2
    let i4 ←
      if i1 < i3
      then ok (Slice.len values1)
      else do
           let i5 ← w + 1#usize
           64#usize * i5
    let x2 ← values.planes_loop0_loop0 { start := i, «end» := i4 } values1 x1
    let x3 ← values.turn x2
    let out1 ←
      values.planes_loop0_loop1 { start := 0#usize, «end» := count } x3 out w
    ok (cont (iter1, x3, out1))

/-- [nunatak_cores::values::planes]: loop 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.planes_loop0
  (iter : core.ops.range.Range Std.Usize) (values1 : Slice Std.U32)
  (count : Std.Usize) (x : Array Std.U64 32#usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result ((Array Std.U64 32#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, x1, out1) => values.planes_loop0.body values1 count iter1 x1
      out1)
    (iter, x, out)

/-- [nunatak_cores::values::planes]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.planes
  (values1 : Slice Std.U32) (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len values1
  let words ← core.num.Usize.div_ceil i 64#usize
  let x := Array.repeat 32#usize 0#u64
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 words
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v
      count
  let (x1, out1) ←
    values.planes_loop0 { start := 0#usize, «end» := words } values1 count x
      out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) x1
  ok out1

/-- [nunatak_cores::values::preimage]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.preimage (x : Std.U32) : Result Std.U32 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← lift (core.num.U64.wrapping_mul i 8396809#u64)
  let i2 ← i1 >>> 33#i32
  let i3 ← lift (UScalar.cast .U32 i2)
  let b ← lift (core.num.U32.wrapping_add x i3)
  let i4 ← b >>> 23#i32
  ok (core.num.U32.wrapping_sub b i4)

/-- [nunatak_cores::values::grid]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.grid
  (d : Std.U32) (m : Std.Usize) : Result (Std.U32 × Std.I64) := do
  let d1 ← lift (UScalar.cast .U64 d)
  let q ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i ← m + 5#usize
  let i1 ← d1 <<< i
  let i2 ← i1 + q
  let i3 ← 2#u64 * q
  let j ← i2 / i3
  let i4 ← lift (UScalar.cast .U32 j)
  let i5 ← j * q
  let i6 ← lift (UScalar.hcast .I64 i5)
  let i7 ← m + 4#usize
  let i8 ← d1 <<< i7
  let i9 ← lift (UScalar.hcast .I64 i8)
  let i10 ← i6 - i9
  let i11 ← i10 >>> m
  let i12 ← -. i11
  ok (i4, i12)

/-- [nunatak_cores::values::scatter_bits]: loop body 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.scatter_bits_loop0_loop0.body
  («to» : Std.Usize) (part : Slice Std.U64)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (a : Std.Usize)
  (b : Std.Usize) («at» : Std.Usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some c =>
    let i ← c * b
    let i1 ← c + 1#usize
    let i2 ← i1 * b
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) all
        { start := i, «end» := i2 }
    let (i3, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let i4 ← «to» + i3
    let i5 ← c * a
    let i6 ← c + 1#usize
    let i7 ← i6 * a
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) part { start := i5, «end» := i7 }
    let (_, i8) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let s2 ← seed_engine.wire.copy_bits s i4 s1 «at» i8
    let all1 := index_mut_back s2
    ok (cont (iter1, all1))

/-- [nunatak_cores::values::scatter_bits]: loop 1:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.scatter_bits_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U64)
  («to» : Std.Usize) (part : Slice Std.U64)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (a : Std.Usize)
  (b : Std.Usize) («at» : Std.Usize) (r : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, all1) => values.scatter_bits_loop0_loop0.body «to» part runs a
      b «at» r iter1 all1)
    (iter, all)

/-- [nunatak_cores::values::scatter_bits]: loop body 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.values.scatter_bits_loop0.body
  («to» : Std.Usize) (part : Slice Std.U64) (m : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (a : Std.Usize)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U64)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    Std.Usize) (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some r =>
    let all1 ←
      values.scatter_bits_loop0_loop0 { start := 0#usize, «end» := m } all «to»
        part runs a b «at» r
    let (_, i) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let at1 ← «at» + i
    ok (cont (iter1, all1, at1))

/-- [nunatak_cores::values::scatter_bits]: loop 0:
    Source: 'nunatak-cores/src/values.rs' -/
@[rust_loop]
def _root_.nunatak_cores.values.scatter_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U64)
  («to» : Std.Usize) (part : Slice Std.U64) (m : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (a : Std.Usize)
  (b : Std.Usize) («at» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, all1, at1) => values.scatter_bits_loop0.body «to» part m runs
      a b iter1 all1 at1)
    (iter, all, «at»)

/-- [nunatak_cores::values::scatter_bits]:
    Source: 'nunatak-cores/src/values.rs' -/
def _root_.nunatak_cores.values.scatter_bits
  (all : Slice Std.U64) («to» : Std.Usize) (part : Slice Std.U64)
  («from» : Std.Usize) (m : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len part
  let a ← i / m
  let i1 := Slice.len all
  let b ← i1 / m
  let i2 := alloc.vec.Vec.len runs
  values.scatter_bits_loop0 { start := 0#usize, «end» := i2 } all «to» part m
    runs a b «from»

end nunatak_cores
