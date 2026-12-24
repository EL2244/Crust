-- Written by code/translate.sh from the crate aggregate-registry. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Registry.Types
import Rust.Registry.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_registry

variable [X : Ext]

/-- [aggregate_registry::code::Q0]
    Source: 'aggregate/registry/src/code.rs' -/
@[global_simps, irreducible] def _root_.aggregate_registry.code.Q0 : Std.U64 := 8380417#u64

/-- [aggregate_registry::code::Q1]
    Source: 'aggregate/registry/src/code.rs' -/
@[global_simps, irreducible] def _root_.aggregate_registry.code.Q1 : Std.U64 := 8257537#u64

/-- [aggregate_registry::code::G0]
    Source: 'aggregate/registry/src/code.rs' -/
@[global_simps, irreducible] def _root_.aggregate_registry.code.G0 : Std.U32 := 10#u32

/-- [aggregate_registry::code::G1]
    Source: 'aggregate/registry/src/code.rs' -/
@[global_simps, irreducible] def _root_.aggregate_registry.code.G1 : Std.U32 := 5#u32

/-- [aggregate_registry::code::POINTS]
    Source: 'aggregate/registry/src/code.rs' -/
@[global_simps, irreducible] def _root_.aggregate_registry.code.POINTS : Std.Usize := 8192#usize

/-- [aggregate_registry::code::mul]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.mul (Q : Std.U64) (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.convert.num.FromU64U32.from a)
  let i1 ← lift (core.convert.num.FromU64U32.from b)
  let i2 ← i * i1
  let i3 ← i2 % Q
  ok (UScalar.cast .U32 i3)

/-- [aggregate_registry::code::power]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.power_loop.body
  (Q : Std.U64) (out : Std.U32) (square : Std.U32) (rest : Std.U64) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U64) Std.U32)
  := do
  if rest > 0#u64
  then
    let i ← rest % 2#u64
    let out1 ← if i = 1#u64
               then code.mul Q out square
               else ok out
    let square1 ← code.mul Q square square
    let rest1 ← rest / 2#u64
    ok (cont (out1, square1, rest1))
  else ok (done out)

/-- [aggregate_registry::code::power]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.power_loop
  (Q : Std.U64) (out : Std.U32) (square : Std.U32) (rest : Std.U64) :
  Result Std.U32
  := do
  loop
    (fun (out1, square1, rest1) => code.power_loop.body Q out1 square1 rest1)
    (out, square, rest)

/-- [aggregate_registry::code::power]:
    Source: 'aggregate/registry/src/code.rs' -/
@[reducible]
def _root_.aggregate_registry.code.power
  (Q : Std.U64) (a : Std.U32) (exponent : Std.U64) : Result Std.U32 := do
  code.power_loop Q 1#u32 a exponent

/-- [aggregate_registry::code::reversed]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.reversed_loop.body
  (y : Std.Usize) (iter : core.ops.range.Range Std.I32) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 y)
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    let i4 ← 12#i32 - i
    let i5 ← i3 <<< i4
    let out1 ← out + i5
    ok (cont (iter1, out1))

/-- [aggregate_registry::code::reversed]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.reversed_loop
  (iter : core.ops.range.Range Std.I32) (y : Std.Usize) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => code.reversed_loop.body y iter1 out1)
    (iter, out)

/-- [aggregate_registry::code::reversed]:
    Source: 'aggregate/registry/src/code.rs' -/
@[reducible]
def _root_.aggregate_registry.code.reversed (y : Std.Usize) : Result Std.U64 := do
  code.reversed_loop { start := 0#i32, «end» := 13#i32 } y 0#u64

/-- [aggregate_registry::code::push_splits]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.push_splits_loop.body
  (Q : Std.U64) (points : Slice Std.U32) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (splits : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done splits)
  | some j =>
    let i ← j * size
    let i1 ← Slice.index_usize points i
    let i2 ← size / 2#usize
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← code.power Q i1 i3
    let splits1 ← alloc.vec.Vec.push splits i4
    ok (cont (iter1, splits1))

/-- [aggregate_registry::code::push_splits]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.push_splits_loop
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (splits : alloc.vec.Vec Std.U32) (points : Slice Std.U32) (size : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, splits1) => code.push_splits_loop.body Q points size iter1
      splits1)
    (iter, splits)

/-- [aggregate_registry::code::push_splits]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.push_splits
  (Q : Std.U64) (splits : alloc.vec.Vec Std.U32) (points : Slice Std.U32)
  (level : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let size ← code.POINTS >>> level
  let i ← 1#usize <<< level
  code.push_splits_loop Q { start := 0#usize, «end» := i } splits points size

/-- [aggregate_registry::code::coset]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.coset_loop0.body
  (Q : Std.U64) (g : Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some y =>
    let i ← lift (UScalar.cast .U64 k)
    let i1 ← code.reversed y
    let i2 ← Q - 1#u64
    let i3 ← i2 / 8192#u64
    let i4 ← i1 * i3
    let i5 ← i + i4
    let i6 ← code.power Q g i5
    let points1 ← alloc.vec.Vec.push points i6
    ok (cont (iter1, points1))

/-- [aggregate_registry::code::coset]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.coset_loop0
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize) (g : Std.U32)
  (k : Std.Usize) (points : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, points1) => code.coset_loop0.body Q g k iter1 points1)
    (iter, points)

/-- [aggregate_registry::code::coset]: loop body 1:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.coset_loop1.body
  (Q : Std.U64) (points : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (splits : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done splits)
  | some level =>
    let s := alloc.vec.Vec.deref points
    let splits1 ← code.push_splits Q splits s level
    ok (cont (iter1, splits1))

/-- [aggregate_registry::code::coset]: loop 1:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.coset_loop1
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec Std.U32) (splits : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, splits1) => code.coset_loop1.body Q points iter1 splits1)
    (iter, splits)

/-- [aggregate_registry::code::coset]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.coset
  (Q : Std.U64) (g : Std.U32) (k : Std.Usize) : Result code.Coset := do
  let points := alloc.vec.Vec.with_capacity Std.U32 code.POINTS
  let points1 ←
    code.coset_loop0 Q { start := 0#usize, «end» := code.POINTS } g k points
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#u32 ] : Array Std.U32
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let splits ←
    code.coset_loop1 Q { start := 0#usize, «end» := 13#usize } points1 ret
  ok { points := points1, splits }

/-- [aggregate_registry::code::fold]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.fold_loop.body
  (Q : Std.U64) (factor : Std.U32) (rows1 : Slice (Array Std.U32 256#usize))
  (stride : Std.Usize) (row : Std.Usize) (part : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← code.POINTS * b
    let «at» ← i + j
    let i1 ← «at» / 64#usize
    let i2 ← i1 * stride
    let i3 ← i2 + row
    let i4 ← 64#usize * part
    let i5 ← «at» % 64#usize
    let i6 ← i4 + i5
    let a1 ← Slice.index_usize rows1 i3
    let c ← Array.index_usize a1 i6
    let i7 ← Slice.index_usize a j
    let i8 ← code.mul Q i7 factor
    let i9 ← lift (core.convert.num.FromU64U32.from i8)
    let i10 ← lift (core.convert.num.FromU64U32.from c)
    let i11 ← i9 + i10
    let i12 ← i11 % Q
    let i13 ← lift (UScalar.cast .U32 i12)
    let s ← Slice.update a j i13
    ok (cont (iter1, s))

/-- [aggregate_registry::code::fold]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.fold_loop
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (factor : Std.U32) (rows1 : Slice (Array Std.U32 256#usize))
  (stride : Std.Usize) (row : Std.Usize) (part : Std.Usize) (b : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => code.fold_loop.body Q factor rows1 stride row part b
      iter1 a1)
    (iter, a)

/-- [aggregate_registry::code::fold]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.fold
  (Q : Std.U64) (a : Slice Std.U32) (factor : Std.U32)
  (rows1 : Slice (Array Std.U32 256#usize))
  (t : (Std.Usize × Std.Usize × Std.Usize)) (b : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let (stride, row, part) := t
  code.fold_loop Q { start := 0#usize, «end» := code.POINTS } a factor rows1
    stride row part b

/-- [aggregate_registry::code::split]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.split_loop.body
  (Q : Std.U64) (half : Std.Usize) (c : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let low ← lift (core.convert.num.FromU64U32.from i1)
    let i2 ← i + half
    let i3 ← Slice.index_usize a i2
    let i4 ← code.mul Q i3 c
    let high ← lift (core.convert.num.FromU64U32.from i4)
    let i5 ← low + high
    let i6 ← i5 % Q
    let i7 ← lift (UScalar.cast .U32 i6)
    let a1 ← Slice.update a i i7
    let i8 ← low + Q
    let i9 ← i8 - high
    let i10 ← i9 % Q
    let i11 ← i + half
    let i12 ← lift (UScalar.cast .U32 i10)
    let s ← Slice.update a1 i11 i12
    ok (cont (iter1, s))

/-- [aggregate_registry::code::split]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.split_loop
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (half : Std.Usize) (c : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => code.split_loop.body Q half c iter1 a1)
    (iter, a)

/-- [aggregate_registry::code::split]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.split
  (Q : Std.U64) (a : Slice Std.U32) («from» : Std.Usize) (half : Std.Usize)
  (c : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i ← «from» + half
  code.split_loop Q { start := «from», «end» := i } a half c

/-- [aggregate_registry::code::split_level]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.split_level_loop.body
  (Q : Std.U64) (splits : Slice Std.U32) (level : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← j * size
    let i1 ← size / 2#usize
    let i2 ← 1#usize <<< level
    let i3 ← i2 + j
    let i4 ← Slice.index_usize splits i3
    let a1 ← code.split Q a i i1 i4
    ok (cont (iter1, a1))

/-- [aggregate_registry::code::split_level]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.split_level_loop
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (splits : Slice Std.U32) (level : Std.Usize) (size : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => code.split_level_loop.body Q splits level size iter1
      a1)
    (iter, a)

/-- [aggregate_registry::code::split_level]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.split_level
  (Q : Std.U64) (a : Slice Std.U32) (splits : Slice Std.U32)
  (level : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let size ← code.POINTS >>> level
  let i ← 1#usize <<< level
  code.split_level_loop Q { start := 0#usize, «end» := i } a splits level size

/-- [aggregate_registry::code::column]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.column_loop0.body
  (Q : Std.U64) (rows1 : Slice (Array Std.U32 256#usize))
  (place : (Std.Usize × Std.Usize × Std.Usize)) (blocks : Std.Usize)
  (factor : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some b =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
    let i ← blocks - 1#usize
    let i1 ← i - b
    let s1 ← code.fold Q s factor rows1 place i1
    let a1 := deref_mut_back s1
    ok (cont (iter1, a1))

/-- [aggregate_registry::code::column]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.column_loop0
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (rows1 : Slice (Array Std.U32 256#usize))
  (place : (Std.Usize × Std.Usize × Std.Usize)) (blocks : Std.Usize)
  (factor : Std.U32) (a : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, a1) => code.column_loop0.body Q rows1 place blocks factor
      iter1 a1)
    (iter, a)

/-- [aggregate_registry::code::column]: loop body 1:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.column_loop1.body
  (Q : Std.U64) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some level =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
    let s1 := alloc.vec.Vec.deref v
    let s2 ← code.split_level Q s s1 level
    let a1 := deref_mut_back s2
    ok (cont (iter1, a1))

/-- [aggregate_registry::code::column]: loop 1:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.column_loop1
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) (a : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, a1) => code.column_loop1.body Q v iter1 a1)
    (iter, a)

/-- [aggregate_registry::code::column]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.column
  (Q : Std.U64) (coset : code.Coset) (rows1 : Slice (Array Std.U32 256#usize))
  (place : (Std.Usize × Std.Usize × Std.Usize)) (blocks : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      coset.points 0#usize
  let factor ← code.power Q i 8192#u64
  let a ← alloc.vec.from_elem core.clone.CloneU32 0#u32 code.POINTS
  let a1 ←
    code.column_loop0 Q { start := 0#usize, «end» := blocks } rows1 place
      blocks factor a
  code.column_loop1 Q { start := 0#usize, «end» := 13#usize } coset.splits a1

/-- [aggregate_registry::code::push_columns]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.push_columns_loop.body
  (Q : Std.U64) (coset : code.Coset) (rows1 : Slice (Array Std.U32 256#usize))
  (stride : Std.Usize) (blocks : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 4#usize
    let i2 ← i % 4#usize
    let v ← code.column Q coset rows1 (stride, i1, i2) blocks
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [aggregate_registry::code::push_columns]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.push_columns_loop
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (coset : code.Coset)
  (rows1 : Slice (Array Std.U32 256#usize)) (stride : Std.Usize)
  (blocks : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => code.push_columns_loop.body Q coset rows1 stride
      blocks iter1 out1)
    (iter, out)

/-- [aggregate_registry::code::push_columns]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.push_columns
  (Q : Std.U64) (out : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (coset : code.Coset) (rows1 : Slice (Array Std.U32 256#usize))
  (stride : Std.Usize) (blocks : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i ← 4#usize * stride
  code.push_columns_loop Q { start := 0#usize, «end» := i } out coset rows1
    stride blocks

/-- [aggregate_registry::code::raised]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.raised_loop.body
  (Q : Std.U64) (points : Slice Std.U32) (exponent : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let i ← Slice.index_usize points y
    let i1 ← code.power Q i exponent
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [aggregate_registry::code::raised]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.raised_loop
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (points : Slice Std.U32) (exponent : Std.U64) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => code.raised_loop.body Q points exponent iter1 out1)
    (iter, out)

/-- [aggregate_registry::code::raised]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.raised
  (Q : Std.U64) (points : Slice Std.U32) (exponent : Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len points
  code.raised_loop Q { start := 0#usize, «end» := i1 } points exponent out

/-- [aggregate_registry::code::times]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.times_loop.body
  (Q : Std.U64) (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let i ← Slice.index_usize a y
    let i1 ← Slice.index_usize b y
    let i2 ← code.mul Q i i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [aggregate_registry::code::times]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.times_loop
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => code.times_loop.body Q a b iter1 out1)
    (iter, out)

/-- [aggregate_registry::code::times]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.times
  (Q : Std.U64) (a : Slice Std.U32) (b : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len a
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len a
  code.times_loop Q { start := 0#usize, «end» := i1 } a b out

/-- [aggregate_registry::code::push_group]: loop body 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop_body]
def _root_.aggregate_registry.code.push_group_loop.body
  (Q : Std.U64) (base : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (last : alloc.vec.Vec Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)) (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let s := alloc.vec.Vec.deref last
    let s1 := alloc.vec.Vec.deref base
    let last1 ← code.times Q s s1
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 last1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1, last1))

/-- [aggregate_registry::code::push_group]: loop 0:
    Source: 'aggregate/registry/src/code.rs' -/
@[rust_loop]
def _root_.aggregate_registry.code.push_group_loop
  (Q : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (base : alloc.vec.Vec Std.U32)
  (last : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1, last1) => code.push_group_loop.body Q base iter1 out1
      last1)
    (iter, out, last)

/-- [aggregate_registry::code::push_group]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.push_group
  (Q : Std.U64) (out : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (points : Slice Std.U32) (step : Std.U64) (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let base ← code.raised Q points step
  let last ← code.raised Q points 0#u64
  code.push_group_loop Q { start := 0#usize, «end» := count } out base last

/-- [aggregate_registry::code::push_powers]:
    Source: 'aggregate/registry/src/code.rs' -/
def _root_.aggregate_registry.code.push_powers
  (Q : Std.U64) (out : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (coset : code.Coset) (log_size : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  let i ← log_size / 2#usize
  let i1 ← 1#usize <<< i
  let count ← i1 - 1#usize
  let s := alloc.vec.Vec.deref coset.points
  let out1 ← code.push_group Q out s 1#u64 7#usize
  let s1 := alloc.vec.Vec.deref coset.points
  let out2 ← code.push_group Q out1 s1 8#u64 7#usize
  let s2 := alloc.vec.Vec.deref coset.points
  let out3 ← code.push_group Q out2 s2 64#u64 count
  let s3 := alloc.vec.Vec.deref coset.points
  let i2 ← log_size / 2#usize
  let i3 ← 64#u64 <<< i2
  code.push_group Q out3 s3 i3 count

end aggregate_registry
