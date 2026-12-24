-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRings.Types
import Rust.SeedEngineRings.Funs.Gr
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::lifts::root]: loop body 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lifts.root_loop.body
  (square : Std.U64) (iter : core.ops.range.Range Std.I32) (x : Std.U64)
  («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done (x, «over»))
  | some _ =>
    let i ← lift (core.num.U64.wrapping_mul x 2#u64)
    let slope ← lift (core.num.U64.wrapping_add i 1#u64)
    let i1 ← lift (core.num.U64.wrapping_mul slope «over»)
    let i2 ← lift (core.num.U64.wrapping_sub 2#u64 i1)
    let over1 ← lift (core.num.U64.wrapping_mul «over» i2)
    let i3 ← lift (core.num.U64.wrapping_mul slope over1)
    let i4 ← lift (core.num.U64.wrapping_sub 2#u64 i3)
    let over2 ← lift (core.num.U64.wrapping_mul over1 i4)
    let i5 ← lift (core.num.U64.wrapping_mul x x)
    let i6 ← lift (core.num.U64.wrapping_add i5 x)
    let i7 ← lift (core.num.U64.wrapping_sub i6 square)
    let i8 ← lift (core.num.U64.wrapping_mul i7 over2)
    let x1 ← lift (core.num.U64.wrapping_sub x i8)
    ok (cont (iter1, x1, over2))

/-- [seed_engine::lifts::root]: loop 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop]
def _root_.seed_engine.lifts.root_loop
  (iter : core.ops.range.Range Std.I32) (square : Std.U64) (x : Std.U64)
  («over» : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, x1, over1) => lifts.root_loop.body square iter1 x1 over1)
    (iter, x, «over»)

/-- [seed_engine::lifts::root]:
    Source: 'seed-engine/src/lifts.rs' -/
def _root_.seed_engine.lifts.root (square : Std.U64) : Result (Std.U64 × Std.U64) := do
  let (x, «over») ←
    lifts.root_loop { start := 0#i32, «end» := 6#i32 } square 0#u64 1#u64
  let i ← lift (core.num.U64.wrapping_mul x 2#u64)
  let slope ← lift (core.num.U64.wrapping_add i 1#u64)
  let i1 ← lift (core.num.U64.wrapping_mul slope «over»)
  let i2 ← lift (core.num.U64.wrapping_sub 2#u64 i1)
  let over1 ← lift (core.num.U64.wrapping_mul «over» i2)
  let i3 ← core.num.U64.wrapping_neg over1
  ok (x, i3)

/-- [seed_engine::lifts::bit]:
    Source: 'seed-engine/src/lifts.rs' -/
def _root_.seed_engine.lifts.bit
  (kept : Option (Slice Std.U64)) (i : Std.Usize) : Result Std.U64 := do
  match kept with
  | none => ok 0#u64
  | some e =>
    let i1 ← i / 64#usize
    let i2 ← Slice.index_usize e i1
    let i3 ← i % 64#usize
    let i4 ← i2 >>> i3
    ok (i4 &&& 1#u64)

/-- [seed_engine::lifts::line]:
    Source: 'seed-engine/src/lifts.rs' -/
def _root_.seed_engine.lifts.line
  (square : Std.U64) (e : Std.U64) (weight : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  let i ← lift (~~~ 1#u64)
  let i1 ← lift (square &&& i)
  let (x, «over») ← lifts.root i1
  let i2 ← 2#u64 * e
  let i3 ← lift (core.num.U64.wrapping_sub 1#u64 i2)
  let i4 ← lift (core.num.U64.wrapping_mul «over» i3)
  let factor ← lift (core.num.U64.wrapping_mul i4 weight)
  let i5 ← lift (core.num.U64.wrapping_mul e weight)
  let i6 ← lift (core.num.U64.wrapping_mul factor x)
  let i7 ← lift (core.num.U64.wrapping_sub i5 i6)
  ok (factor, i7)

/-- [seed_engine::lifts::add_products]: loop body 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lifts.add_products_loop.body
  (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let i2 ← Slice.index_usize x i
    let i3 ← Slice.index_usize y i
    let i4 ← lift (core.num.U64.wrapping_mul i2 i3)
    let i5 ← lift (core.num.U64.wrapping_add i1 i4)
    let s ← Slice.update «to» i i5
    ok (cont (iter1, s))

/-- [seed_engine::lifts::add_products]: loop 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop]
def _root_.seed_engine.lifts.add_products_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => lifts.add_products_loop.body x y iter1 to1)
    (iter, «to»)

/-- [seed_engine::lifts::add_products]:
    Source: 'seed-engine/src/lifts.rs' -/
def _root_.seed_engine.lifts.add_products
  («to» : Slice Std.U64) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «to»
  lifts.add_products_loop { start := 0#usize, «end» := i } «to» x y

/-- [seed_engine::lifts::add]: loop body 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lifts.add_loop0.body
  (squares : Slice Std.U64) (kept : Option (Slice Std.U64)) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (odd : Std.U64)
  (factors : alloc.vec.Vec Std.U64) (shifts : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64)) (Std.U64 ×
    (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (odd, factors, shifts))
  | some i =>
    let i1 ← Slice.index_usize squares i
    let i2 ← lift (i1 &&& 1#u64)
    let odd1 ← lift (odd ||| i2)
    let i3 ← Slice.index_usize squares i
    let i4 ← lifts.bit kept i
    let (i5, i6) ← lifts.line i3 i4 weight
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        factors i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        shifts i
    let shifts1 := index_mut_back1 i6
    let factors1 := index_mut_back i5
    ok (cont (iter1, odd1, factors1, shifts1))

/-- [seed_engine::lifts::add]: loop 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop]
def _root_.seed_engine.lifts.add_loop0
  (iter : core.ops.range.Range Std.Usize) (squares : Slice Std.U64)
  (kept : Option (Slice Std.U64)) (weight : Std.U64) (odd : Std.U64)
  (factors : alloc.vec.Vec Std.U64) (shifts : alloc.vec.Vec Std.U64) :
  Result (Std.U64 × (alloc.vec.Vec Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, odd1, factors1, shifts1) => lifts.add_loop0.body squares kept
      weight iter1 odd1 factors1 shifts1)
    (iter, odd, factors, shifts)

/-- [seed_engine::lifts::add]: loop body 1:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lifts.add_loop1.body
  (rho : Slice Std.U64) (count : Std.Usize) (factors : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let i ← c * count
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) «to»
        { start := i }
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := count }
    let i1 ← c * count
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) rho
        { start := i1 }
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s2
        { «end» := count }
    let s4 := alloc.vec.Vec.deref factors
    let s5 ← lifts.add_products s1 s3 s4
    let s6 := index_mut_back1 s5
    let to1 := index_mut_back s6
    ok (cont (iter1, to1))

/-- [seed_engine::lifts::add]: loop 1:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop]
def _root_.seed_engine.lifts.add_loop1
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (rho : Slice Std.U64) (count : Std.Usize) (factors : alloc.vec.Vec Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => lifts.add_loop1.body rho count factors iter1 to1)
    (iter, «to»)

/-- [seed_engine::lifts::add]: loop body 2:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lifts.add_loop2.body
  (shifts : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «to» i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        shifts i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let s ← Slice.update «to» i i3
    ok (cont (iter1, s))

/-- [seed_engine::lifts::add]: loop 2:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop]
def _root_.seed_engine.lifts.add_loop2
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (shifts : alloc.vec.Vec Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => lifts.add_loop2.body shifts iter1 to1)
    (iter, «to»)

/-- [seed_engine::lifts::add]:
    Source: 'seed-engine/src/lifts.rs' -/
def _root_.seed_engine.lifts.add
  («to» : Slice Std.U64) (rho : Slice Std.U64) (squares : Slice Std.U64)
  (kept : Option (Slice Std.U64)) (weight : Std.U64) :
  Result ((core.result.Result Unit Abort) × (Slice Std.U64))
  := do
  let count := Slice.len squares
  let i := Slice.len «to»
  let i1 := Slice.len rho
  massert (i = i1)
  let i2 := Slice.len rho
  let b ← core.num.Usize.is_multiple_of i2 count
  massert b
  let factors ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let shifts ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let (odd, factors1, shifts1) ←
    lifts.add_loop0 { start := 0#usize, «end» := count } squares kept weight
      0#u64 factors shifts
  if odd = 1#u64
  then ok (core.result.Result.Err Abort.Test, «to»)
  else
    let i3 := Slice.len rho
    let i4 ← i3 / count
    let to1 ←
      lifts.add_loop1 { start := 0#usize, «end» := i4 } «to» rho count factors1
    let to2 ← lifts.add_loop2 { start := 0#usize, «end» := count } to1 shifts1
    ok (core.result.Result.Ok (), to2)

/-- [seed_engine::lifts::add_even]: loop body 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lifts.add_even_loop.body
  (iter : core.ops.range.Range Std.Usize) (even : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done even)
  | some i =>
    let i1 ← lift (~~~ 1#u64)
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        even i
    let i3 ← lift (i2 &&& i1)
    let even1 := index_mut_back i3
    ok (cont (iter1, even1))

/-- [seed_engine::lifts::add_even]: loop 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop]
def _root_.seed_engine.lifts.add_even_loop
  (iter : core.ops.range.Range Std.Usize) (even : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, even1) => lifts.add_even_loop.body iter1 even1)
    (iter, even)

/-- [seed_engine::lifts::add_even]:
    Source: 'seed-engine/src/lifts.rs' -/
def _root_.seed_engine.lifts.add_even
  («to» : Slice Std.U64) (rho : Slice Std.U64) (squares : Slice Std.U64)
  (kept : Option (Slice Std.U64)) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  let even ← alloc.slice.Slice.to_vec core.clone.CloneU64 squares
  let i := alloc.vec.Vec.len even
  let even1 ← lifts.add_even_loop { start := 0#usize, «end» := i } even
  let s := alloc.vec.Vec.deref even1
  let (r, to1) ← lifts.add «to» rho s kept weight
  let b ← core.result.Result.is_ok r
  massert b
  ok to1

/-- [seed_engine::lifts::cut]: loop body 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lifts.cut_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← gr.mask n
    let i2 ← Slice.index_usize v i
    let i3 ← lift (i2 &&& i1)
    let s ← Slice.update v i i3
    ok (cont (iter1, s))

/-- [seed_engine::lifts::cut]: loop 0:
    Source: 'seed-engine/src/lifts.rs' -/
@[rust_loop]
def _root_.seed_engine.lifts.cut_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U64) (n : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, v1) => lifts.cut_loop.body n iter1 v1)
    (iter, v)

/-- [seed_engine::lifts::cut]:
    Source: 'seed-engine/src/lifts.rs' -/
def _root_.seed_engine.lifts.cut
  (v : Slice Std.U64) (n : Std.Usize) : Result (Slice Std.U64) := do
  let i := Slice.len v
  lifts.cut_loop { start := 0#usize, «end» := i } v n

end seed_engine
