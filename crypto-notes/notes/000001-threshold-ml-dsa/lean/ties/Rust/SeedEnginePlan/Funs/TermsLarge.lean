-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.Store
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::terms::large::add_products]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.add_products_loop.body
  (x : Slice Std.U64) (s : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i ← Slice.index_usize x b
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← Slice.index_usize s b
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← lift (core.num.U128.wrapping_mul i1 i3)
    let out1 ← lift (core.num.U128.wrapping_add out i4)
    ok (cont (iter1, out1))

/-- [seed_engine::terms::large::add_products]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.add_products_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (s : Slice Std.U64) (out : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, out1) => terms.large.add_products_loop.body x s iter1 out1)
    (iter, out)

/-- [seed_engine::terms::large::add_products]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.add_products
  (sum : Std.U64) (x : Slice Std.U64) (s : Slice Std.U64) (count : Std.Usize) :
  Result Std.U64
  := do
  let out ← lift (UScalar.cast .U128 sum)
  let out1 ←
    terms.large.add_products_loop { start := 0#usize, «end» := count } x s out
  large.reduce out1

/-- [seed_engine::terms::large::coefficient]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.coefficient_loop.body
  (x : Slice Std.U64) (s : Slice Std.U64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (plus : Std.U64) (minus : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (plus, minus))
  | some l =>
    let i1 ← 256#usize * l
    let i2 ← l + 1#usize
    let i3 ← 256#usize * i2
    let x1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) x { start := i1, «end» := i3 }
    let i4 ← 256#usize * l
    let i5 ← l + 1#usize
    let i6 ← 256#usize * i5
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) s { start := i4, «end» := i6 }
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x1
        { start := i }
    let i7 ← 256#usize - i
    let plus1 ← terms.large.add_products plus s2 s1 i7
    let i8 ← 256#usize - i
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s1
        { start := i8 }
    let minus1 ← terms.large.add_products minus x1 s3 i
    ok (cont (iter1, plus1, minus1))

/-- [seed_engine::terms::large::coefficient]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.coefficient_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (s : Slice Std.U64) (i : Std.Usize) (plus : Std.U64) (minus : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, plus1, minus1) => terms.large.coefficient_loop.body x s i
      iter1 plus1 minus1)
    (iter, plus, minus)

/-- [seed_engine::terms::large::coefficient]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.coefficient
  (first : Std.U64) (x : Slice Std.U64) (s : Slice Std.U64) (i : Std.Usize) :
  Result Std.U64
  := do
  let i1 := Slice.len s
  let i2 ← i1 / 256#usize
  let (plus, minus) ←
    terms.large.coefficient_loop { start := 0#usize, «end» := i2 } x s i first
      0#u64
  let i3 ← lift (UScalar.cast .U128 plus)
  let i4 ← large.reduce i3
  large.sub i4 minus

/-- [seed_engine::terms::large::add_star]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.add_star_loop.body
  (x : Slice Std.U64) (s : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← terms.large.coefficient i1 x s i
    let s1 ← Slice.update out i i2
    ok (cont (iter1, s1))

/-- [seed_engine::terms::large::add_star]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.add_star_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice Std.U64) (s : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.large.add_star_loop.body x s iter1 out1)
    (iter, out)

/-- [seed_engine::terms::large::add_star]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.add_star
  (out : Slice Std.U64) (x : Slice Std.U64) (s : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  terms.large.add_star_loop { start := 0#usize, «end» := i } out x s

/-- [seed_engine::terms::large::add_residues]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.add_residues_loop.body
  (y : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← large.add i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::large::add_residues]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.add_residues_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => terms.large.add_residues_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::large::add_residues]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.add_residues
  (x : Slice Std.U64) (y : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len x
  terms.large.add_residues_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::large::add_elements]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.add_elements_loop.body
  (y : Slice large.Six) (iter : core.ops.range.Range Std.Usize)
  (x : Slice large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice large.Six))
    (Slice large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let s ← Slice.index_usize x i
    let s1 ← Slice.index_usize y i
    let s2 ← large.Six.plus s s1
    let s3 ← Slice.update x i s2
    ok (cont (iter1, s3))

/-- [seed_engine::terms::large::add_elements]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.add_elements_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice large.Six)
  (y : Slice large.Six) :
  Result (Slice large.Six)
  := do
  loop
    (fun (iter1, x1) => terms.large.add_elements_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::large::add_elements]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.add_elements
  (x : Slice large.Six) (y : Slice large.Six) : Result (Slice large.Six) := do
  let i := Slice.len x
  terms.large.add_elements_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::large::add_lanes]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.add_lanes_loop.body
  (a : Slice Std.U64) (b : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← Slice.index_usize a i
    let i3 ← Slice.index_usize b i
    let i4 ← large.mul i2 i3
    let i5 ← large.add i1 i4
    let s ← Slice.update out i i5
    ok (cont (iter1, s))

/-- [seed_engine::terms::large::add_lanes]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (a : Slice Std.U64) (b : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.large.add_lanes_loop.body a b iter1 out1)
    (iter, out)

/-- [seed_engine::terms::large::add_lanes]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.add_lanes
  (out : Slice Std.U64) (a : Slice Std.U64) (b : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len out
  terms.large.add_lanes_loop { start := 0#usize, «end» := i } out a b

/-- [seed_engine::terms::large::take_residues]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.take_residues_loop.body
  (y : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← large.sub i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::terms::large::take_residues]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.take_residues_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (y : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, x1) => terms.large.take_residues_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::terms::large::take_residues]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.take_residues
  (x : Slice Std.U64) (y : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len y
  terms.large.take_residues_loop { start := 0#usize, «end» := i } x y

/-- [seed_engine::terms::large::evaluate]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.evaluate_loop.body
  (store1 : store.Store) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (a, b) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let d ← store.Store.point store1 a
    let s1 ← store.Data.wide d
    let d1 ← store.Store.point store1 b
    let s2 ← store.Data.wide d1
    let s3 ← terms.large.add_lanes s s1 s2
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::large::evaluate]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.evaluate_loop
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (v : alloc.vec.Vec (program.Wire × program.Wire))
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.large.evaluate_loop.body store1 v iter1 out1)
    (iter, out)

/-- [seed_engine::terms::large::evaluate]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.evaluate
  (store1 : store.Store) (count : Std.Usize) (form : program.Form)
  (products : Bool) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let out1 ←
    match form.linear with
    | none => ok out
    | some a =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let d ← store.Store.point store1 a
      let s1 ← store.Data.wide d
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      ok (deref_mut_back s2)
  let i ← if products
          then ok (alloc.vec.Vec.len form.products)
          else ok 0#usize
  let out2 ←
    terms.large.evaluate_loop { start := 0#usize, «end» := i } store1
      form.products out1
  match form.star with
  | none => ok out2
  | some p =>
    if products
    then
      let (x, s) := p
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out2)
      let d ← store.Store.point store1 x
      let s2 ← store.Data.wide d
      let d1 ← store.Store.point store1 s
      let s3 ← store.Data.wide d1
      let s4 ← terms.large.add_star s1 s2 s3
      ok (deref_mut_back s4)
    else ok out2

/-- [seed_engine::terms::large::formed]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.formed
  (store1 : store.Store) (step : program.Step) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match step.form with
  | none =>
    let i ← 6#usize * step.count
    alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  | some form => terms.large.evaluate store1 step.count form true

/-- [seed_engine::terms::large::put_elements]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.put_elements_loop.body
  (x : Slice large.Six) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 6#usize
    let i2 ← i % 6#usize
    let s ← Slice.index_usize x i1
    let i3 ← Array.index_usize s i2
    let s1 ← Slice.update out i i3
    ok (cont (iter1, s1))

/-- [seed_engine::terms::large::put_elements]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.put_elements_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice large.Six) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.large.put_elements_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::terms::large::put_elements]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.put_elements
  (out : Slice Std.U64) (x : Slice large.Six) : Result (Slice Std.U64) := do
  let i := Slice.len x
  let i1 ← 6#usize * i
  terms.large.put_elements_loop { start := 0#usize, «end» := i1 } out x

/-- [seed_engine::terms::large::unmask]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.unmask_loop.body
  (x : Slice large.Six) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize out i
    let i2 ← i / 6#usize
    let i3 ← i % 6#usize
    let s ← Slice.index_usize x i2
    let i4 ← Array.index_usize s i3
    let i5 ← large.sub i1 i4
    let s1 ← Slice.update out i i5
    ok (cont (iter1, s1))

/-- [seed_engine::terms::large::unmask]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.unmask_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64)
  (x : Slice large.Six) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.large.unmask_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::terms::large::unmask]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.unmask
  (out : Slice Std.U64) (mask : store.Data) : Result (Slice Std.U64) := do
  let s ← store.Data.wide mask
  let out1 ← terms.large.take_residues out s
  let x ← store.Data.large mask
  let i := Slice.len x
  let i1 ← 6#usize * i
  terms.large.unmask_loop { start := 0#usize, «end» := i1 } out1 x

/-- [seed_engine::terms::large::term]: loop body 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.large.term_loop.body
  (weight : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i2 ← large.mul i1 weight
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::large::term]: loop 0:
    Source: 'seed-engine/src/terms/large.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.large.term_loop
  (iter : core.ops.range.Range Std.Usize) (weight : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.large.term_loop.body weight iter1 out1)
    (iter, out)

/-- [seed_engine::terms::large::term]:
    Source: 'seed-engine/src/terms/large.rs' -/
def _root_.seed_engine.terms.large.term
  (store1 : store.Store) (step : program.Step) (handed : store.Data)
  (weight : Std.U64) :
  Result terms.Part
  := do
  let out ← terms.large.formed store1 step
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 ← store.Data.large handed
  let s2 ← terms.large.put_elements s s1
  let out1 ←
    match step.mask with
    | none => ok (deref_mut_back s2)
    | some mask =>
      do
      let out2 := deref_mut_back s2
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out2)
      let d ← store.Store.point store1 mask
      let s4 ← terms.large.unmask s3 d
      ok (deref_mut_back1 s4)
  let i := alloc.vec.Vec.len out1
  let out2 ← terms.large.term_loop { start := 0#usize, «end» := i } weight out1
  ok (terms.Part.Large out2)

end seed_engine
