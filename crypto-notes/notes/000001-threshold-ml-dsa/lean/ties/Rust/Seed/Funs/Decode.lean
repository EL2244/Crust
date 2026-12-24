-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
import Rust.Seed.Funs.Field
import Rust.Seed.Funs.Setup
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::decode::BLOCK]
    Source: 'varve/src/decode.rs' -/
@[global_simps, irreducible] def _root_.varve.decode.BLOCK : Std.Usize := 4096#usize

/-- [varve::decode::MOST]
    Source: 'varve/src/decode.rs' -/
@[global_simps, irreducible] def _root_.varve.decode.MOST : Std.Usize := 387#usize

/-- [varve::decode::points]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.points_loop.body
  (xs : Slice Std.U16) (which : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize which i
    let i2 ← Slice.index_usize xs i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [varve::decode::points]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.points_loop
  (iter : core.ops.range.Range Std.Usize) (xs : Slice Std.U16)
  (which : Slice Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => decode.points_loop.body xs which iter1 out1)
    (iter, out)

/-- [varve::decode::points]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.points
  (xs : Slice Std.U16) (which : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i := Slice.len which
  let out := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 := Slice.len which
  decode.points_loop { start := 0#usize, «end» := i1 } xs which out

/-- [varve::decode::first_difference]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.first_difference_loop.body
  (a : Slice Std.U16) (b : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    if i1 != i2
    then ok (done o)
    else ok (cont iter1)

/-- [varve::decode::first_difference]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.first_difference_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U16)
  (b : Slice Std.U16) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => decode.first_difference_loop.body a b iter1)
    iter

/-- [varve::decode::first_difference]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.first_difference
  (a : Slice Std.U16) (b : Slice Std.U16) : Result (Option Std.Usize) := do
  let i := Slice.len a
  decode.first_difference_loop { start := 0#usize, «end» := i } a b

/-- [varve::decode::misfit]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.misfit_loop.body
  (xs : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (active : Slice Std.Usize) («from» : Std.Usize) (len : Std.Usize)
  (base : Slice Std.Usize) (base_xs : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (found : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some s =>
    let b := core.option.Option.is_none found
    if b
    then
      let s1 := alloc.vec.Vec.deref base_xs
      let i ← Slice.index_usize active s
      let i1 ← Slice.index_usize xs i
      let v ← field.weights s1 i1
      let s2 := alloc.vec.Vec.deref v
      let expected ← field.combine s2 rows base «from» len
      let s3 := alloc.vec.Vec.deref expected
      let i2 ← Slice.index_usize active s
      let v1 ← Slice.index_usize rows i2
      let s4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U16) v1 { start := «from» }
      let found1 ← decode.first_difference s3 s4
      ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [varve::decode::misfit]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.misfit_loop
  (iter : core.ops.range.Range Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (active : Slice Std.Usize)
  («from» : Std.Usize) (len : Std.Usize) (base : Slice Std.Usize)
  (base_xs : alloc.vec.Vec Std.U16) (found : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, found1) => decode.misfit_loop.body xs rows active «from» len
      base base_xs iter1 found1)
    (iter, found)

/-- [varve::decode::misfit]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.misfit
  (degree : Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (active : Slice Std.Usize)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i ← degree + 1#usize
  let base ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) active { «end» := i }
  let base_xs ← decode.points xs base
  let i1 ← degree + 1#usize
  let i2 := Slice.len active
  let found ←
    decode.misfit_loop { start := i1, «end» := i2 } xs rows active «from» len
      base base_xs none
  match found with
  | none => ok none
  | some c => let i3 ← «from» + c
              ok (some i3)

/-- [varve::decode::pivot]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.pivot_loop.body
  (m : Slice (alloc.vec.Vec Std.U16)) (column : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done none)
  | some i =>
    let v ← Slice.index_usize m i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v
        column
    if i1 != 0#u16
    then ok (done o)
    else ok (cont iter1)

/-- [varve::decode::pivot]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.pivot_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice (alloc.vec.Vec Std.U16))
  (column : Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun iter1 => decode.pivot_loop.body m column iter1)
    iter

/-- [varve::decode::pivot]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.pivot
  (m : Slice (alloc.vec.Vec Std.U16)) (row : Std.Usize) (column : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len m
  decode.pivot_loop { start := row, «end» := i } m column

/-- [varve::decode::scale]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.scale_loop.body
  (factor : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (row : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let i ← Slice.index_usize row c
    let i1 ← field.mul i factor
    let s ← Slice.update row c i1
    ok (cont (iter1, s))

/-- [varve::decode::scale]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.scale_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U16)
  (factor : Std.U16) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, row1) => decode.scale_loop.body factor iter1 row1)
    (iter, row)

/-- [varve::decode::scale]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.scale
  (row : Slice Std.U16) (factor : Std.U16) (column : Std.Usize) :
  Result (Slice Std.U16)
  := do
  let i := Slice.len row
  decode.scale_loop { start := column, «end» := i } row factor

/-- [varve::decode::subtract]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.subtract_loop.body
  (factor : Std.U16) («by» : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U16))
    (Slice Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let i ← Slice.index_usize row c
    let i1 ← Slice.index_usize «by» c
    let i2 ← field.mul factor i1
    let i3 ← field.sub i i2
    let s ← Slice.update row c i3
    ok (cont (iter1, s))

/-- [varve::decode::subtract]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.subtract_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U16)
  (factor : Std.U16) («by» : Slice Std.U16) :
  Result (Slice Std.U16)
  := do
  loop
    (fun (iter1, row1) => decode.subtract_loop.body factor «by» iter1 row1)
    (iter, row)

/-- [varve::decode::subtract]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.subtract
  (row : Slice Std.U16) (factor : Std.U16) («by» : Slice Std.U16)
  (column : Std.Usize) :
  Result (Slice Std.U16)
  := do
  let i := Slice.len «by»
  decode.subtract_loop { start := column, «end» := i } row factor «by»

/-- [varve::decode::clear]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.clear_loop.body
  (row : Std.Usize) («by» : Slice Std.U16) (column : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (m : Slice (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U16))) (Slice (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m)
  | some i =>
    if i != row
    then
      let v ← Slice.index_usize m i
      let factor ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v
          column
      let (v1, index_mut_back) ← Slice.index_mut_usize m i
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
      let s1 ← decode.subtract s factor «by» column
      let v2 := deref_mut_back s1
      let s2 := index_mut_back v2
      ok (cont (iter1, s2))
    else ok (cont (iter1, m))

/-- [varve::decode::clear]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.clear_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice (alloc.vec.Vec Std.U16))
  (row : Std.Usize) («by» : Slice Std.U16) (column : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, m1) => decode.clear_loop.body row «by» column iter1 m1)
    (iter, m)

/-- [varve::decode::clear]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.clear
  (m : Slice (alloc.vec.Vec Std.U16)) (row : Std.Usize) («by» : Slice Std.U16)
  (column : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U16))
  := do
  let i := Slice.len m
  decode.clear_loop { start := 0#usize, «end» := i } m row «by» column

/-- [varve::decode::solve]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.solve_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (pivots : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U16)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, pivots))
  | some column =>
    let row := alloc.vec.Vec.len pivots
    let s := alloc.vec.Vec.deref m
    let o1 ← decode.pivot s row column
    match o1 with
    | none => ok (cont (iter1, m, pivots))
    | some found =>
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut m)
      let s2 ← core.slice.Slice.swap s1 row found
      let m1 := deref_mut_back s2
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U16)) m1 row
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v
          column
      let factor ← field.inverse i
      let (v1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U16)) m1 row
      let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let s4 ← decode.scale s3 factor column
      let v2 := deref_mut_back1 s4
      let m2 := index_mut_back v2
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U16)) m2 row
      let «by» ← alloc.vec.CloneVec.clone core.clone.CloneU16 v3
      let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut m2)
      let s6 := alloc.vec.Vec.deref «by»
      let s7 ← decode.clear s5 row s6 column
      let pivots1 ← alloc.vec.Vec.push pivots column
      let m3 := deref_mut_back2 s7
      ok (cont (iter1, m3, pivots1))

/-- [varve::decode::solve]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.solve_loop0
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (pivots : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U16)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, m1, pivots1) => decode.solve_loop0.body iter1 m1 pivots1)
    (iter, m, pivots)

/-- [varve::decode::solve]: loop body 1:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.solve_loop1.body
  (m : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (unknowns : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (solution : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done solution)
  | some row =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U16)) m row
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v
        unknowns
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pivots row
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
        solution i1
    let solution1 := index_mut_back i
    ok (cont (iter1, solution1))

/-- [varve::decode::solve]: loop 1:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.solve_loop1
  (iter : core.ops.range.Range Std.Usize)
  (m : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (unknowns : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (solution : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, solution1) => decode.solve_loop1.body m unknowns pivots iter1
      solution1)
    (iter, solution)

/-- [varve::decode::solve]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.solve
  (m : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (unknowns : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let (m1, pivots) ←
    decode.solve_loop0 { start := 0#usize, «end» := unknowns } m
      (alloc.vec.Vec.new Std.Usize)
  let solution ← alloc.vec.from_elem core.clone.CloneU16 0#u16 unknowns
  let i := alloc.vec.Vec.len pivots
  decode.solve_loop1 { start := 0#usize, «end» := i } m1 unknowns pivots
    solution

/-- [varve::decode::equation]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.equation_loop0.body
  (x : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec Std.U16) (power : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16) × Std.U16) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some _ =>
    let row1 ← alloc.vec.Vec.push row power
    let power1 ← field.mul power x
    ok (cont (iter1, row1, power1))

/-- [varve::decode::equation]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.equation_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Std.U16)
  (row : alloc.vec.Vec Std.U16) (power : Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, row1, power1) => decode.equation_loop0.body x iter1 row1
      power1)
    (iter, row, power)

/-- [varve::decode::equation]: loop body 1:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.equation_loop1.body
  (y : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) row k
    let i1 ← field.mul y i
    let i2 ← field.sub 0#u16 i1
    let row1 ← alloc.vec.Vec.push row i2
    ok (cont (iter1, row1))

/-- [varve::decode::equation]: loop 1:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.equation_loop1
  (iter : core.ops.range.Range Std.Usize) (y : Std.U16)
  (row : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, row1) => decode.equation_loop1.body y iter1 row1)
    (iter, row)

/-- [varve::decode::equation]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.equation
  (degree : Std.Usize) (e : Std.Usize) (x : Std.U16) (y : Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← 2#usize * e
  let i1 ← degree + i
  let i2 ← i1 + 2#usize
  let row := alloc.vec.Vec.with_capacity Std.U16 i2
  let i3 ← degree + e
  let i4 ← i3 + 1#usize
  let row1 ←
    decode.equation_loop0 { start := 0#usize, «end» := i4 } x row 1#u16
  let row2 ← decode.equation_loop1 { start := 0#usize, «end» := e } y row1
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) row2 e
  let i6 ← field.mul y i5
  alloc.vec.Vec.push row2 i6

/-- [varve::decode::locator]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.locator_loop.body
  (degree : Std.Usize) (e : Std.Usize) (solution : Slice Std.U16) (x : Std.U16)
  (iter : core.ops.range.Range Std.Usize) (value : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some k =>
    let i ← field.mul value x
    let i1 ← 2#usize * e
    let i2 ← degree + i1
    let i3 ← i2 - k
    let i4 ← Slice.index_usize solution i3
    let value1 ← field.add i i4
    ok (cont (iter1, value1))

/-- [varve::decode::locator]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.locator_loop
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize) (e : Std.Usize)
  (solution : Slice Std.U16) (x : Std.U16) (value : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, value1) => decode.locator_loop.body degree e solution x iter1
      value1)
    (iter, value)

/-- [varve::decode::locator]:
    Source: 'varve/src/decode.rs' -/
@[reducible]
def _root_.varve.decode.locator
  (degree : Std.Usize) (e : Std.Usize) (solution : Slice Std.U16) (x : Std.U16)
  :
  Result Std.U16
  := do
  decode.locator_loop { start := 0#usize, «end» := e } degree e solution x
    1#u16

/-- [varve::decode::trusted]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.trusted_loop0.body
  (degree : Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (active : Slice Std.Usize)
  (column : Std.Usize) (e : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (system : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))) (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done system)
  | some i =>
    let i1 ← Slice.index_usize active i
    let i2 ← Slice.index_usize xs i1
    let i3 ← Slice.index_usize active i
    let v ← Slice.index_usize rows i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v
        column
    let v1 ← decode.equation degree e i2 i4
    let system1 ← alloc.vec.Vec.push system v1
    ok (cont (iter1, system1))

/-- [varve::decode::trusted]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.trusted_loop0
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (xs : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (active : Slice Std.Usize) (column : Std.Usize) (e : Std.Usize)
  (system : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, system1) => decode.trusted_loop0.body degree xs rows active
      column e iter1 system1)
    (iter, system)

/-- [varve::decode::trusted]: loop body 1:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.trusted_loop1.body
  (degree : Std.Usize) (xs : Slice Std.U16) (active : Slice Std.Usize)
  (e : Std.Usize) (solution : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (base : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done base)
  | some i =>
    let s := alloc.vec.Vec.deref solution
    let i1 ← Slice.index_usize active i
    let i2 ← Slice.index_usize xs i1
    let i3 ← decode.locator degree e s i2
    if i3 != 0#u16
    then
      let i4 := alloc.vec.Vec.len base
      if i4 <= degree
      then
        let i5 ← Slice.index_usize active i
        let base1 ← alloc.vec.Vec.push base i5
        ok (cont (iter1, base1))
      else ok (cont (iter1, base))
    else ok (cont (iter1, base))

/-- [varve::decode::trusted]: loop 1:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.trusted_loop1
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (xs : Slice Std.U16) (active : Slice Std.Usize) (e : Std.Usize)
  (solution : alloc.vec.Vec Std.U16) (base : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, base1) => decode.trusted_loop1.body degree xs active e
      solution iter1 base1)
    (iter, base)

/-- [varve::decode::trusted]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.trusted
  (degree : Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (active : Slice Std.Usize)
  (column : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len active
  let i1 ← i - degree
  let i2 ← i1 - 1#usize
  let e ← i2 / 2#usize
  let i3 := Slice.len active
  let system := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U16) i3
  let i4 := Slice.len active
  let system1 ←
    decode.trusted_loop0 { start := 0#usize, «end» := i4 } degree xs rows
      active column e system
  let i5 ← 2#usize * e
  let i6 ← degree + i5
  let i7 ← i6 + 1#usize
  let solution ← decode.solve system1 i7
  let i8 := Slice.len active
  decode.trusted_loop1 { start := 0#usize, «end» := i8 } degree xs active e
    solution (alloc.vec.Vec.new Std.Usize)

/-- [varve::decode::survivors]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.survivors_loop.body
  (xs : Slice Std.U16) (rows : Slice (alloc.vec.Vec Std.U16))
  (active : Slice Std.Usize) (column : Std.Usize)
  (base : alloc.vec.Vec Std.Usize) (base_xs : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (kept : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some i =>
    let s := alloc.vec.Vec.deref base_xs
    let i1 ← Slice.index_usize active i
    let i2 ← Slice.index_usize xs i1
    let v ← field.weights s i2
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref base
    let expected ← field.combine s1 rows s2 column 1#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        expected 0#usize
    let i4 ← Slice.index_usize active i
    let v1 ← Slice.index_usize rows i4
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) v1
        column
    if i3 = i5
    then
      let i6 ← Slice.index_usize active i
      let kept1 ← alloc.vec.Vec.push kept i6
      ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [varve::decode::survivors]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.survivors_loop
  (iter : core.ops.range.Range Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (active : Slice Std.Usize)
  (column : Std.Usize) (base : alloc.vec.Vec Std.Usize)
  (base_xs : alloc.vec.Vec Std.U16) (kept : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, kept1) => decode.survivors_loop.body xs rows active column
      base base_xs iter1 kept1)
    (iter, kept)

/-- [varve::decode::survivors]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.survivors
  (degree : Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (active : Slice Std.Usize)
  (column : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let base ← decode.trusted degree xs rows active column
  let s := alloc.vec.Vec.deref base
  let base_xs ← decode.points xs s
  let i := Slice.len active
  let kept ←
    decode.survivors_loop { start := 0#usize, «end» := i } xs rows active
      column base base_xs (alloc.vec.Vec.new Std.Usize)
  let i1 := alloc.vec.Vec.len kept
  let i2 := Slice.len active
  if i1 < i2
  then ok (some kept)
  else ok none

/-- [varve::decode::reduced]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.reduced_loop.body
  (values : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (largest : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done largest)
  | some i =>
    let i1 ← Slice.index_usize values i
    let largest1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 largest i1
    ok (cont (iter1, largest1))

/-- [varve::decode::reduced]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.reduced_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U16)
  (largest : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, largest1) => decode.reduced_loop.body values iter1 largest1)
    (iter, largest)

/-- [varve::decode::reduced]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.reduced (values : Slice Std.U16) : Result Bool := do
  let i := Slice.len values
  let largest ←
    decode.reduced_loop { start := 0#usize, «end» := i } values 0#u16
  let i1 ← lift (UScalar.cast .U32 largest)
  ok (i1 < field.P)

/-- [varve::decode::distinct]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.distinct_loop.body
  (xs : Slice Std.U16) (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    if all
    then
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U16) xs
          { «end» := i }
      let i1 ← Slice.index_usize xs i
      let o1 ← setup.place s i1
      let all1 := core.option.Option.is_none o1
      ok (cont (iter1, all1))
    else ok (cont (iter1, false))

/-- [varve::decode::distinct]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.distinct_loop
  (iter : core.ops.range.Range Std.Usize) (xs : Slice Std.U16) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => decode.distinct_loop.body xs iter1 all1)
    (iter, all)

/-- [varve::decode::distinct]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.distinct (xs : Slice Std.U16) : Result Bool := do
  let i := Slice.len xs
  decode.distinct_loop { start := 0#usize, «end» := i } xs true

/-- [varve::decode::full]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.full_loop.body
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    if all
    then
      let v ← Slice.index_usize rows i
      let i1 := alloc.vec.Vec.len v
      if i1 >= len
      then
        let v1 ← Slice.index_usize rows i
        let s := alloc.vec.Vec.deref v1
        let all1 ← decode.reduced s
        ok (cont (iter1, all1))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [varve::decode::full]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.full_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => decode.full_loop.body rows len iter1 all1)
    (iter, all)

/-- [varve::decode::full]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.full
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize) : Result Bool := do
  let i := Slice.len rows
  decode.full_loop { start := 0#usize, «end» := i } rows len true

/-- [varve::decode::agree]: loop body 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop_body]
def _root_.varve.decode.agree_loop.body
  (degree : Std.Usize) (need : Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize)
  (active : alloc.vec.Vec Std.Usize) («from» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Std.Usize) (Option
    (alloc.vec.Vec Std.Usize)))
  := do
  let i := alloc.vec.Vec.len active
  if i >= need
  then
    if «from» < len
    then
      let i1 ← len - «from»
      let n ← if i1 < decode.BLOCK
              then len - «from»
              else ok decode.BLOCK
      let s := alloc.vec.Vec.deref active
      let o ← decode.misfit degree xs rows s «from» n
      match o with
      | none => let from1 ← «from» + n
                ok (cont (active, from1))
      | some column =>
        let s1 := alloc.vec.Vec.deref active
        let o1 ← decode.survivors degree xs rows s1 column
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (cont (val, «from»))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o2 ←
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              (alloc.vec.Vec Std.Usize) residual
          ok (done o2)
    else
      let i1 := alloc.vec.Vec.len active
      if i1 >= need
      then ok (done (some active))
      else ok (done none)
  else
    let i1 := alloc.vec.Vec.len active
    if i1 >= need
    then ok (done (some active))
    else ok (done none)

/-- [varve::decode::agree]: loop 0:
    Source: 'varve/src/decode.rs' -/
@[rust_loop]
def _root_.varve.decode.agree_loop
  (degree : Std.Usize) (need : Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize)
  (active : alloc.vec.Vec Std.Usize) («from» : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (active1, from1) => decode.agree_loop.body degree need xs rows len
      active1 from1)
    (active, «from»)

/-- [varve::decode::agree]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.agree
  (degree : Std.Usize) (need : Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (len : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  if need <= degree
  then ok none
  else
    if degree >= decode.MOST
    then ok none
    else
      let i := Slice.len rows
      let i1 := Slice.len xs
      if i != i1
      then ok none
      else
        let b ← decode.reduced xs
        if b
        then
          let b1 ← decode.distinct xs
          if b1
          then
            let b2 ← decode.full rows len
            if b2
            then
              let i2 := Slice.len xs
              let active ← field.first i2
              decode.agree_loop degree need xs rows len active 0#usize
            else ok none
          else ok none
        else ok none

/-- [varve::decode::value_at]:
    Source: 'varve/src/decode.rs' -/
def _root_.varve.decode.value_at
  (degree : Std.Usize) (xs : Slice Std.U16)
  (rows : Slice (alloc.vec.Vec Std.U16)) (agreed : Slice Std.Usize)
  (len : Std.Usize) («at» : Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← degree + 1#usize
  let base ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.Usize) agreed { «end» := i }
  let v ← decode.points xs base
  let s := alloc.vec.Vec.deref v
  let v1 ← field.weights s «at»
  let s1 := alloc.vec.Vec.deref v1
  field.combine s1 rows base 0#usize len

end varve
