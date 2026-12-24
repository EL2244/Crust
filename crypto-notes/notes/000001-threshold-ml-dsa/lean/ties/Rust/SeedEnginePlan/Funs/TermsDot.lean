-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.CoreSrcOption
import Rust.SeedEnginePlan.Funs.Program
import Rust.SeedEnginePlan.Funs.Store
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::terms::dot::take]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.take
  (plane : Slice Std.U64) («from» : Std.Usize) (len : Std.Usize) :
  Result Std.U64
  := do
  let «at» ← «from» / 64#usize
  let shift ← «from» % 64#usize
  let i ← Slice.index_usize plane «at»
  let x ← i >>> shift
  let i1 ← shift + len
  let x1 ←
    if i1 > 64#usize
    then
      do
      let i2 ← «at» + 1#usize
      let i3 ← Slice.index_usize plane i2
      let i4 ← 64#usize - shift
      let i5 ← i3 <<< i4
      ok (x ||| i5)
    else ok x
  let i2 ← 64#usize - len
  let i3 ← core.num.U64.MAX >>> i2
  ok (x1 &&& i3)

/-- [seed_engine::terms::dot::SHORT]
    Source: 'seed-engine/src/terms/dot.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.terms.dot.SHORT : Std.Usize := 64#usize

/-- [seed_engine::terms::dot::add_plane]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.add_plane_loop.body
  («from» : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some w =>
    let i ← Slice.index_usize «from» w
    let i1 ← Slice.index_usize into w
    let i2 ← lift (i1 ^^^ i)
    let s ← Slice.update into w i2
    ok (cont (iter1, s))

/-- [seed_engine::terms::dot::add_plane]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.add_plane_loop
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64)
  («from» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => terms.dot.add_plane_loop.body «from» iter1 into1)
    (iter, into)

/-- [seed_engine::terms::dot::add_plane]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.add_plane
  (into : Slice Std.U64) («from» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «from»
  terms.dot.add_plane_loop { start := 0#usize, «end» := i } into «from»

/-- [seed_engine::terms::dot::add_planes]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.add_planes_loop.body
  (unit : Slice Std.U64) (h : Std.U32) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some b =>
    let i ← h >>> b
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 ← b * len
      let i3 ← b + 1#usize
      let i4 ← i3 * len
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) unit
          { start := i2, «end» := i4 }
      let into1 ← terms.dot.add_plane into s
      ok (cont (iter1, into1))
    else ok (cont (iter1, into))

/-- [seed_engine::terms::dot::add_planes]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.add_planes_loop
  (iter : core.ops.range.Range Std.Usize) (unit : Slice Std.U64) (h : Std.U32)
  (into : Slice Std.U64) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => terms.dot.add_planes_loop.body unit h len iter1
      into1)
    (iter, into)

/-- [seed_engine::terms::dot::add_planes]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.add_planes
  (unit : Slice Std.U64) (m : Std.Usize) (h : Std.U32) (into : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let len := Slice.len into
  terms.dot.add_planes_loop { start := 0#usize, «end» := m } unit h into len

/-- [seed_engine::terms::dot::turn_into]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.turn_into_loop.body
  (words : Slice Std.U64) (m : Std.Usize) (len : Std.Usize) (h : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← i % m
    let i1 ← i - a
    let i2 ← i1 * len
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) words
        { start := i2 }
    let i3 ← h >>> a
    let i4 ← i * len
    let i5 ← i + 1#usize
    let i6 ← i5 * len
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
        { start := i4, «end» := i6 }
    let s2 ← terms.dot.add_planes s m i3 s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [seed_engine::terms::dot::turn_into]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.turn_into_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (m : Std.Usize) (len : Std.Usize) (h : Std.U32) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.dot.turn_into_loop.body words m len h iter1
      out1)
    (iter, out)

/-- [seed_engine::terms::dot::turn_into]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.turn_into
  (words : Slice Std.U64) (m : Std.Usize) (len : Std.Usize) (h : Std.U32)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len words
  let i1 ← i / len
  terms.dot.turn_into_loop { start := 0#usize, «end» := i1 } words m len h out

/-- [seed_engine::terms::dot::turned]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.turned
  (words : Slice Std.U64) (m : Std.Usize) (len : Std.Usize) (h : Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len words
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) out
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← terms.dot.turn_into words m len h s
  let v2 := deref_mut_back1 s1
  ok (deref_mut_back v2)

/-- [seed_engine::terms::dot::width]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.width (d : program.Dot) : Result Std.Usize := do
  if d.outer > terms.dot.SHORT
  then let i ← core.num.Usize.div_ceil d.outer 256#usize
       4#usize * i
  else
    let i ← core.num.Usize.next_power_of_two d.outer
    let i1 ← d.inner * i
    core.num.Usize.div_ceil i1 64#usize

/-- [seed_engine::terms::dot::lay_plane]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.lay_plane_loop.body
  (plane : Slice Std.U64) (view : program.View) (i : Std.Usize)
  (entries : Std.Usize) (stride : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (into : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some b =>
    let o1 ← program.View.entry view i b entries
    match o1 with
    | none => ok (cont (iter1, into))
    | some e =>
      let i2 ← e * i1
      let i3 ← terms.dot.take plane i2 i1
      let i4 ← b * stride
      let i5 ← i4 % 64#usize
      let i6 ← i3 <<< i5
      let i7 ← b * stride
      let i8 ← i7 / 64#usize
      let i9 ← Slice.index_usize into i8
      let i10 ← lift (i9 ||| i6)
      let s ← Slice.update into i8 i10
      ok (cont (iter1, s))

/-- [seed_engine::terms::dot::lay_plane]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.lay_plane_loop
  (iter : core.ops.range.Range Std.Usize) (plane : Slice Std.U64)
  (view : program.View) (i : Std.Usize) (entries : Std.Usize)
  (stride : Std.Usize) (i1 : Std.Usize) (into : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, into1) => terms.dot.lay_plane_loop.body plane view i entries
      stride i1 iter1 into1)
    (iter, into)

/-- [seed_engine::terms::dot::lay_plane]:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[reducible]
def _root_.seed_engine.terms.dot.lay_plane
  (plane : Slice Std.U64) (view : program.View) (i : Std.Usize)
  (entries : Std.Usize) (stride : Std.Usize) (d : program.Dot)
  (into : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  terms.dot.lay_plane_loop { start := 0#usize, «end» := d.inner } plane view i
    entries stride d.outer into

/-- [seed_engine::terms::dot::lay_rows]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.lay_rows_loop.body
  (planes : Slice Std.U64) (m : Std.Usize) (view : program.View)
  (v : program.View) (v1 : program.View) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (w : Std.Usize) (len : Std.Usize)
  (entries : Std.Usize) (stride : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i4 =>
    let i5 ← i4 % m
    let «from» ← i5 * w
    let i6 ← i4 * len
    let i7 ← i4 + 1#usize
    let i8 ← i7 * len
    let (into, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) words
        { start := i6, «end» := i8 }
    let i9 ← «from» + w
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) planes { start := «from», «end» := i9 }
    let i10 ← i4 / m
    let into1 ←
      terms.dot.lay_plane s view i10 entries stride
        {
          left := v,
          right := v1,
          outer := i,
          rows := i1,
          cols := i2,
          inner := i3
        } into
    let words1 := index_mut_back into1
    ok (cont (iter1, words1))

/-- [seed_engine::terms::dot::lay_rows]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.lay_rows_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (m : Std.Usize) (view : program.View) (v : program.View) (v1 : program.View)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (words : Slice Std.U64) (w : Std.Usize) (len : Std.Usize)
  (entries : Std.Usize) (stride : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1) => terms.dot.lay_rows_loop.body planes m view v v1 i
      i1 i2 i3 w len entries stride iter1 words1)
    (iter, words)

/-- [seed_engine::terms::dot::lay_rows]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.lay_rows
  (planes : Slice Std.U64) (m : Std.Usize) (view : program.View)
  (count : Std.Usize) (d : program.Dot) (words : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len planes
  let w ← i / m
  let len ← terms.dot.width d
  let i1 ← 64#usize * w
  let entries ← i1 / d.outer
  let stride ← core.num.Usize.next_power_of_two d.outer
  let i2 ← count * m
  terms.dot.lay_rows_loop { start := 0#usize, «end» := i2 } planes m view
    d.left d.right d.outer d.rows d.cols d.inner words w len entries stride

/-- [seed_engine::terms::dot::unit_of]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.unit_of
  (entry : Option Std.Usize) (size : Std.Usize)
  (unit : Slice (Option Std.Usize)) (used : alloc.vec.Vec Std.Usize) :
  Result ((Option Std.Usize) × (Slice (Option Std.Usize)) × (alloc.vec.Vec
    Std.Usize))
  := do
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch entry
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let old ← Slice.index_usize unit val
    let b := core.option.Option.is_some old
    if b
    then ok (old, unit, used)
    else
      let i := alloc.vec.Vec.len used
      let i1 ← i * size
      let unit1 ← Slice.update unit val (some i1)
      let used1 ← alloc.vec.Vec.push used val
      ok (some i1, unit1, used1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let old ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.Usize residual
    ok (old, unit, used)

/-- [seed_engine::terms::dot::units]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.units_loop.body
  (view : program.View) (entries : Std.Usize) (size : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («at» : alloc.vec.Vec (Option Std.Usize))
  (unit : alloc.vec.Vec (Option Std.Usize)) (used : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option Std.Usize)) × (alloc.vec.Vec (Option Std.Usize)) × (alloc.vec.Vec
    Std.Usize)) ((alloc.vec.Vec (Option Std.Usize)) × (alloc.vec.Vec
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», used))
  | some i1 =>
    let i2 ← i1 / i
    let i3 ← i1 % i
    let o1 ← program.View.entry view i2 i3 entries
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut unit)
    let (o2, s1, used1) ← terms.dot.unit_of o1 size s used
    let at1 ← alloc.vec.Vec.push «at» o2
    let unit1 := deref_mut_back s1
    ok (cont (iter1, at1, unit1, used1))

/-- [seed_engine::terms::dot::units]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.units_loop
  (iter : core.ops.range.Range Std.Usize) (view : program.View)
  (entries : Std.Usize) (size : Std.Usize) (i : Std.Usize)
  («at» : alloc.vec.Vec (Option Std.Usize))
  (unit : alloc.vec.Vec (Option Std.Usize)) (used : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (Option Std.Usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, at1, unit1, used1) => terms.dot.units_loop.body view entries
      size i iter1 at1 unit1 used1)
    (iter, «at», unit, used)

/-- [seed_engine::terms::dot::units]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.units
  (view : program.View) (count : Std.Usize) (entries : Std.Usize)
  (size : Std.Usize) (d : program.Dot) :
  Result ((alloc.vec.Vec (Option Std.Usize)) × (alloc.vec.Vec Std.Usize))
  := do
  let unit ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneUsize) none entries
  let i ← count * d.inner
  terms.dot.units_loop { start := 0#usize, «end» := i } view entries size
    d.inner (alloc.vec.Vec.new (Option Std.Usize)) unit (alloc.vec.Vec.new
    Std.Usize)

/-- [seed_engine::terms::dot::lay_units]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.lay_units_loop.body
  (planes : Slice Std.U64) (m : Std.Usize) (used : Slice Std.Usize)
  (d : program.Dot) (w : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let i1 ← i % m
    let «from» ← i1 * w
    let i2 ← i * len
    let i3 ← i + 1#usize
    let i4 ← i3 * len
    let (into, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) words
        { start := i2, «end» := i4 }
    let i5 ← «from» + w
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) planes { start := «from», «end» := i5 }
    let i6 ← i / m
    let i7 ← Slice.index_usize used i6
    let i8 ← i7 * d.outer
    let into1 ← wire.copy_bits into 0#usize s i8 d.outer
    let words1 := index_mut_back into1
    ok (cont (iter1, words1))

/-- [seed_engine::terms::dot::lay_units]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.lay_units_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (m : Std.Usize) (used : Slice Std.Usize) (d : program.Dot)
  (words : Slice Std.U64) (w : Std.Usize) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, words1) => terms.dot.lay_units_loop.body planes m used d w len
      iter1 words1)
    (iter, words)

/-- [seed_engine::terms::dot::lay_units]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.lay_units
  (planes : Slice Std.U64) (m : Std.Usize) (used : Slice Std.Usize)
  (d : program.Dot) (words : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len planes
  let w ← i / m
  let len ← terms.dot.width d
  let i1 := Slice.len used
  let i2 ← i1 * m
  terms.dot.lay_units_loop { start := 0#usize, «end» := i2 } planes m used d
    words w len

/-- [seed_engine::terms::dot::lay]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.lay
  (planes : Slice Std.U64) (m : Std.Usize) (view : program.View)
  (count : Std.Usize) (d : program.Dot) :
  Result terms.dot.Laid
  := do
  let len ← terms.dot.width d
  if d.outer <= terms.dot.SHORT
  then
    let i ← count * m
    let i1 ← i * len
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
    let words ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s1 ← terms.dot.lay_rows planes m view count d s
    let v2 := deref_mut_back1 s1
    let words1 := deref_mut_back v2
    ok { words := words1, «at» := (alloc.vec.Vec.new (Option Std.Usize)) }
  else
    let i := Slice.len planes
    let i1 ← i / m
    let i2 ← 64#usize * i1
    let i3 ← i2 / d.outer
    let i4 ← m * len
    let («at», used) ← terms.dot.units view count i3 i4 d
    let i5 := alloc.vec.Vec.len used
    let i6 ← i5 * m
    let i7 ← i6 * len
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i7
    let words ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
    let s := alloc.vec.Vec.deref used
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) words
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s2 ← terms.dot.lay_units planes m s d s1
    let v2 := deref_mut_back1 s2
    let words1 := deref_mut_back v2
    ok { words := words1, «at» }

/-- [seed_engine::terms::dot::meet]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.meet_loop.body
  (a : Slice Std.U64) (b : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 &&& i2)
    let sum1 ← lift (sum ^^^ i3)
    ok (cont (iter1, sum1))

/-- [seed_engine::terms::dot::meet]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.meet_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => terms.dot.meet_loop.body a b iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::dot::meet]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.meet
  (a : Slice Std.U64) (b : Slice Std.U64) : Result Std.U64 := do
  let i := Slice.len a
  terms.dot.meet_loop { start := 0#usize, «end» := i } a b 0#u64

/-- [seed_engine::terms::dot::halves]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.halves_loop.body
  (stride : Std.Usize) (x : Std.U64) (half : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  if half >= stride
  then
    let i ← x >>> half
    let x1 ← lift (x ^^^ i)
    let half1 ← half / 2#usize
    ok (cont (x1, half1))
  else ok (done x)

/-- [seed_engine::terms::dot::halves]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.halves_loop
  (x : Std.U64) (stride : Std.Usize) (half : Std.Usize) : Result Std.U64 := do
  loop
    (fun (x1, half1) => terms.dot.halves_loop.body stride x1 half1)
    (x, half)

/-- [seed_engine::terms::dot::halves]:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[reducible]
def _root_.seed_engine.terms.dot.halves (x : Std.U64) (stride : Std.Usize) : Result Std.U64 := do
  terms.dot.halves_loop x stride 32#usize

/-- [seed_engine::terms::dot::short_row]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.short_row_loop.body
  (a : Slice Std.U64) (right : Slice Std.U64) (r : Std.Usize)
  (stride : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i2 ← c * len
    let i3 ← c + 1#usize
    let i4 ← i3 * len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) right { start := i2, «end» := i4 }
    let i5 ← terms.dot.meet a s
    let x ← terms.dot.halves i5 stride
    let i6 ← r * i1
    let i7 ← i6 + c
    let i8 ← i7 * i
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ x ]))
    let out1 ← wire.copy_bits out i8 s1 0#usize i
    ok (cont (iter1, out1))

/-- [seed_engine::terms::dot::short_row]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.short_row_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (right : Slice Std.U64) (r : Std.Usize) (stride : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (out : Slice Std.U64) (len : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.dot.short_row_loop.body a right r stride i i1
      len iter1 out1)
    (iter, out)

/-- [seed_engine::terms::dot::short_row]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.short_row
  (a : Slice Std.U64) (right : Slice Std.U64) (r : Std.Usize)
  (stride : Std.Usize) (d : program.Dot) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let len := Slice.len a
  terms.dot.short_row_loop { start := 0#usize, «end» := d.cols } a right r
    stride d.outer d.cols out len

/-- [seed_engine::terms::dot::short]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.short_loop.body
  (left : Slice Std.U64) (right : Slice Std.U64) (v : program.View)
  (v1 : program.View) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (len : Std.Usize) (stride : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i4 ← r * len
    let i5 ← r + 1#usize
    let i6 ← i5 * len
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) left { start := i4, «end» := i6 }
    let out1 ←
      terms.dot.short_row s right r stride
        {
          left := v,
          right := v1,
          outer := i,
          rows := i1,
          cols := i2,
          inner := i3
        } out
    ok (cont (iter1, out1))

/-- [seed_engine::terms::dot::short]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.short_loop
  (iter : core.ops.range.Range Std.Usize) (left : Slice Std.U64)
  (right : Slice Std.U64) (v : program.View) (v1 : program.View)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (out : Slice Std.U64) (len : Std.Usize) (stride : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.dot.short_loop.body left right v v1 i i1 i2 i3
      len stride iter1 out1)
    (iter, out)

/-- [seed_engine::terms::dot::short]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.short
  (left : Slice Std.U64) (right : Slice Std.U64) (d : program.Dot)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len left
  let len ← i / d.rows
  let stride ← core.num.Usize.next_power_of_two d.outer
  terms.dot.short_loop { start := 0#usize, «end» := d.rows } left right 
    d.left d.right d.outer d.rows d.cols d.inner out len stride

/-- [seed_engine::terms::dot::run]: loop body 1:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.run_loop0_loop0.body
  {N : Std.Usize} (x : Slice Std.U64) (y : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 N))
    (Array Std.U64 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Slice.index_usize y i
    let i3 ← lift (i1 &&& i2)
    let i4 ← Array.index_usize sum i
    let i5 ← lift (i4 ^^^ i3)
    let a ← Array.update sum i i5
    ok (cont (iter1, a))

/-- [seed_engine::terms::dot::run]: loop 1:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.run_loop0_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 N) (x : Slice Std.U64) (y : Slice Std.U64) :
  Result (Array Std.U64 N)
  := do
  loop
    (fun (iter1, sum1) => terms.dot.run_loop0_loop0.body x y iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::dot::run]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.run_loop0.body
  {N : Std.Usize} (a : Slice Std.U64) (b : Slice Std.U64)
  (pairs : Slice (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64 N))
    (Array Std.U64 N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let (i, _) ← Slice.index_usize pairs t
    let i1 ← i + «at»
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) a
        { start := i1 }
    let x ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s { «end» := N }
    let (_, i2) ← Slice.index_usize pairs t
    let i3 ← i2 + «at»
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) b
        { start := i3 }
    let y ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s1
        { «end» := N }
    let sum1 ←
      terms.dot.run_loop0_loop0 { start := 0#usize, «end» := N } sum x y
    ok (cont (iter1, sum1))

/-- [seed_engine::terms::dot::run]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.run_loop0
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (pairs : Slice (Std.Usize × Std.Usize))
  («at» : Std.Usize) (sum : Array Std.U64 N) :
  Result (Array Std.U64 N)
  := do
  loop
    (fun (iter1, sum1) => terms.dot.run_loop0.body a b pairs «at» iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::dot::run]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.run
  (N : Std.Usize) (a : Slice Std.U64) (b : Slice Std.U64)
  (pairs : Slice (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let sum := Array.repeat N 0#u64
  let i := Slice.len pairs
  let sum1 ←
    terms.dot.run_loop0 { start := 0#usize, «end» := i } a b pairs «at» sum
  let i1 ← «at» + N
  let (s, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
      { start := «at», «end» := i1 }
  let s1 ← lift (Array.to_slice sum1)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  ok (index_mut_back s2)

/-- [seed_engine::terms::dot::runs]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.runs_loop.body
  (a : Slice Std.U64) (b : Slice Std.U64)
  (pairs : Slice (Std.Usize × Std.Usize)) (len : Std.Usize)
  (row : Slice Std.U64) (done1 : Std.Usize) :
  Result (ControlFlow ((Slice Std.U64) × Std.Usize) (Slice Std.U64))
  := do
  if done1 < len
  then
    let i ← len - done1
    if i >= 16#usize
    then
      let row1 ← terms.dot.run 16#usize a b pairs done1 row
      let done2 ← done1 + 16#usize
      ok (cont (row1, done2))
    else
      let row1 ← terms.dot.run 4#usize a b pairs done1 row
      let done2 ← done1 + 4#usize
      ok (cont (row1, done2))
  else ok (done row)

/-- [seed_engine::terms::dot::runs]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.runs_loop
  (a : Slice Std.U64) (b : Slice Std.U64)
  (pairs : Slice (Std.Usize × Std.Usize)) (row : Slice Std.U64)
  (len : Std.Usize) (done1 : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (row1, done2) => terms.dot.runs_loop.body a b pairs len row1 done2)
    (row, done1)

/-- [seed_engine::terms::dot::runs]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.runs
  (a : Slice Std.U64) (b : Slice Std.U64)
  (pairs : Slice (Std.Usize × Std.Usize)) (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let len := Slice.len row
  terms.dot.runs_loop a b pairs row len 0#usize

/-- [seed_engine::terms::dot::add_units]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.add_units_loop.body
  (x : Std.Usize) (y : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some c =>
    let i ← c * len
    let i1 ← x + i
    let i2 ← c * len
    let i3 ← y + i2
    let pairs1 ← alloc.vec.Vec.push pairs (i1, i3)
    ok (cont (iter1, pairs1))

/-- [seed_engine::terms::dot::add_units]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.add_units_loop
  (iter : core.ops.range.Range Std.Usize) (x : Std.Usize) (y : Std.Usize)
  (len : Std.Usize) (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs1) => terms.dot.add_units_loop.body x y len iter1 pairs1)
    (iter, pairs)

/-- [seed_engine::terms::dot::add_units]:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[reducible]
def _root_.seed_engine.terms.dot.add_units
  (x : Std.Usize) (y : Std.Usize) (m : Std.Usize) (len : Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  terms.dot.add_units_loop { start := 0#usize, «end» := m } x y len pairs

/-- [seed_engine::terms::dot::add_term]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.add_term
  (x : Option Std.Usize) (y : Option Std.Usize) (m : Std.Usize)
  (len : Std.Usize) (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  match x with
  | none => ok pairs
  | some x1 =>
    match y with
    | none => ok pairs
    | some y1 => terms.dot.add_units x1 y1 m len pairs

/-- [seed_engine::terms::dot::pair]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.pair_loop.body
  (left : Slice (Option Std.Usize)) (right : Slice (Option Std.Usize))
  (m : Std.Usize) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some b =>
    let o1 ← Slice.index_usize left b
    let o2 ← Slice.index_usize right b
    let pairs1 ← terms.dot.add_term o1 o2 m len pairs
    ok (cont (iter1, pairs1))

/-- [seed_engine::terms::dot::pair]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.pair_loop
  (iter : core.ops.range.Range Std.Usize) (left : Slice (Option Std.Usize))
  (right : Slice (Option Std.Usize)) (m : Std.Usize) (len : Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, pairs1) => terms.dot.pair_loop.body left right m len iter1
      pairs1)
    (iter, pairs)

/-- [seed_engine::terms::dot::pair]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.pair
  (left : Slice (Option Std.Usize)) (right : Slice (Option Std.Usize))
  (m : Std.Usize) (len : Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let pairs1 ← alloc.vec.Vec.clear Global pairs
  let i := Slice.len left
  terms.dot.pair_loop { start := 0#usize, «end» := i } left right m len pairs1

/-- [seed_engine::terms::dot::long]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.long_loop.body
  (a : Slice Std.U64) (b : Slice Std.U64) (left : terms.dot.Laid)
  (right : terms.dot.Laid) (m : Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) (pairs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (row : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (alloc.vec.Vec (Std.Usize × Std.Usize)) × (alloc.vec.Vec Std.U64)) ((Slice
    Std.U64) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, row))
  | some i3 =>
    let i4 ← i3 / i1
    let r ← i4 * i2
    let i5 ← i3 % i1
    let c ← i5 * i2
    let i6 ← r + i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Option
        Std.Usize)) left.at { start := r, «end» := i6 }
    let i7 ← c + i2
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Option
        Std.Usize)) right.at { start := c, «end» := i7 }
    let pairs1 ← terms.dot.pair s s1 m len pairs
    let s2 := alloc.vec.Vec.deref pairs1
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
    let s4 ← terms.dot.runs a b s2 s3
    let i8 ← i3 * i
    let row1 := deref_mut_back s4
    let s5 := alloc.vec.Vec.deref row1
    let out1 ← wire.copy_bits out i8 s5 0#usize i
    ok (cont (iter1, out1, pairs1, row1))

/-- [seed_engine::terms::dot::long]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.long_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) (left : terms.dot.Laid) (right : terms.dot.Laid)
  (m : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (out : Slice Std.U64) (len : Std.Usize)
  (pairs : alloc.vec.Vec (Std.Usize × Std.Usize)) (row : alloc.vec.Vec Std.U64)
  :
  Result ((Slice Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1, pairs1, row1) => terms.dot.long_loop.body a b left right
      m i i1 i2 len iter1 out1 pairs1 row1)
    (iter, out, pairs, row)

/-- [seed_engine::terms::dot::long]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.long
  (a : Slice Std.U64) (b : Slice Std.U64) (left : terms.dot.Laid)
  (right : terms.dot.Laid) (m : Std.Usize) (d : program.Dot)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let len ← terms.dot.width d
  let i ← m * d.inner
  let pairs := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) i
  let row ← alloc.vec.from_elem core.clone.CloneU64 0#u64 len
  let i1 ← d.rows * d.cols
  let (out1, row1) ←
    terms.dot.long_loop { start := 0#usize, «end» := i1 } a b left right m
      d.outer d.cols d.inner out len pairs row
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) row1
  ok out1

/-- [seed_engine::terms::dot::meet_all]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.meet_all
  (a : Slice Std.U64) (b : Slice Std.U64) (left : terms.dot.Laid)
  (right : terms.dot.Laid) (m : Std.Usize) (d : program.Dot)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  if d.outer > terms.dot.SHORT
  then terms.dot.long a b left right m d out
  else terms.dot.short a b d out

/-- [seed_engine::terms::dot::image]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.image
  (left : terms.dot.Laid) (right : terms.dot.Laid) (m : Std.Usize)
  (h : Std.U32) (d : program.Dot) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) left.words
  let i := alloc.vec.Vec.len v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) right.words
  let i1 := alloc.vec.Vec.len v1
  if i < i1
  then
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) left.words
    let s := alloc.vec.Vec.deref v2
    let i2 ← terms.dot.width d
    let other ← terms.dot.turned s m i2 h
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) other
    let s1 := alloc.vec.Vec.deref v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) right.words
    let s2 := alloc.vec.Vec.deref v4
    terms.dot.meet_all s1 s2 left right m d out
  else
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) right.words
    let s := alloc.vec.Vec.deref v2
    let i2 ← terms.dot.width d
    let other ← terms.dot.turned s m i2 h
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) left.words
    let s1 := alloc.vec.Vec.deref v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) other
    let s2 := alloc.vec.Vec.deref v4
    terms.dot.meet_all s1 s2 left right m d out

/-- [seed_engine::terms::dot::bits]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.bits_loop.body
  (w : program.Wire) (i : Std.Isize) (i1 : Std.Isize) (i2 : Std.Isize)
  (w1 : program.Wire) (i3 : Std.Isize) (i4 : Std.Isize) (i5 : Std.Isize)
  (i6 : Std.Usize) (i7 : Std.Usize) (i8 : Std.Usize) (i9 : Std.Usize)
  (m : Std.Usize) (maps : Slice Std.U32) (left : terms.dot.Laid)
  (right : terms.dot.Laid) (w2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i10 ← Slice.index_usize maps k1
    let i11 ← k1 * w2
    let i12 ← k1 + 1#usize
    let i13 ← i12 * w2
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) out
        { start := i11, «end» := i13 }
    let s1 ←
      terms.dot.image left right m i10
        {
          left := { wire := w, start := i, row := i1, step := i2 },
          right := { wire := w1, start := i3, row := i4, step := i5 },
          outer := i6,
          rows := i7,
          cols := i8,
          inner := i9
        } s
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [seed_engine::terms::dot::bits]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.bits_loop
  (iter : core.ops.range.Range Std.Usize) (w : program.Wire) (i : Std.Isize)
  (i1 : Std.Isize) (i2 : Std.Isize) (w1 : program.Wire) (i3 : Std.Isize)
  (i4 : Std.Isize) (i5 : Std.Isize) (i6 : Std.Usize) (i7 : Std.Usize)
  (i8 : Std.Usize) (i9 : Std.Usize) (m : Std.Usize) (maps : Slice Std.U32)
  (out : Slice Std.U64) (left : terms.dot.Laid) (right : terms.dot.Laid)
  (w2 : Std.Usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => terms.dot.bits_loop.body w i i1 i2 w1 i3 i4 i5 i6 i7
      i8 i9 m maps left right w2 iter1 out1)
    (iter, out)

/-- [seed_engine::terms::dot::bits]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.bits
  (store1 : store.Store) (d : program.Dot) (m : Std.Usize)
  (maps : Slice Std.U32) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let d1 ← store.Store.point store1 d.left.wire
  let s ← store.Data.words d1
  let left ← terms.dot.lay s m d.left d.rows d
  let d2 ← store.Store.point store1 d.right.wire
  let s1 ← store.Data.words d2
  let right ← terms.dot.lay s1 m d.right d.cols d
  let i := Slice.len out
  let i1 := Slice.len maps
  let w ← i / i1
  let i2 := Slice.len maps
  terms.dot.bits_loop { start := 0#usize, «end» := i2 } d.left.wire
    d.left.start d.left.row d.left.step d.right.wire d.right.start d.right.row
    d.right.step d.outer d.rows d.cols d.inner m maps out left right w

/-- [seed_engine::terms::dot::mark]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.mark_loop.body
  (k1 : Std.Usize) (power : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (maps : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done maps)
  | some c =>
    let i ← power >>> c
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← lift (i1 &&& 1#u32)
    let i3 ← i2 <<< k1
    let i4 ← Array.index_usize maps c
    let i5 ← lift (i4 ||| i3)
    let a ← Array.update maps c i5
    ok (cont (iter1, a))

/-- [seed_engine::terms::dot::mark]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.mark_loop
  (iter : core.ops.range.Range Std.Usize) (maps : Array Std.U32 8#usize)
  (k1 : Std.Usize) (power : Std.U8) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, maps1) => terms.dot.mark_loop.body k1 power iter1 maps1)
    (iter, maps)

/-- [seed_engine::terms::dot::mark]:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[reducible]
def _root_.seed_engine.terms.dot.mark
  (maps : Array Std.U32 8#usize) (m : Std.Usize) (k1 : Std.Usize)
  (power : Std.U8) :
  Result (Array Std.U32 8#usize)
  := do
  terms.dot.mark_loop { start := 0#usize, «end» := m } maps k1 power

/-- [seed_engine::terms::dot::points]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.points_loop.body
  (i : Std.Usize) (i1 : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (maps : Array Std.U32 8#usize) (power : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize) × Std.U8) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done maps)
  | some k1 =>
    let maps1 ← terms.dot.mark maps i k1 power
    let power1 ← small.Small.double { m := i, low := i1 } power
    ok (cont (iter1, maps1, power1))

/-- [seed_engine::terms::dot::points]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.points_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (maps : Array Std.U32 8#usize) (power : Std.U8) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, maps1, power1) => terms.dot.points_loop.body i i1 iter1 maps1
      power1)
    (iter, maps, power)

/-- [seed_engine::terms::dot::points]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.points
  (store1 : store.Store) (d : program.Dot) (e : small.Small)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let maps := Array.repeat 8#usize 0#u32
  let i ← 2#usize * e.m
  let i1 ← i - 1#usize
  let maps1 ←
    terms.dot.points_loop { start := 0#usize, «end» := i1 } e.m e.low maps 1#u8
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) maps1
      { «end» := e.m }
  terms.dot.bits store1 d e.m s out

/-- [seed_engine::terms::dot::side_row]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.side_row_loop.body
  (values : Slice Std.U32) (view : program.View) (i : Std.Usize)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (into : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some b =>
    let i2 := Slice.len values
    let i3 ← i2 / i1
    let o1 ← program.View.entry view i b i3
    match o1 with
    | none => ok (cont (iter1, into))
    | some e =>
      let i4 ← b * i1
      let i5 ← b + 1#usize
      let i6 ← i5 * i1
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) into
          { start := i4, «end» := i6 }
      let i7 ← e * i1
      let i8 ← e + 1#usize
      let i9 ← i8 * i1
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) values
          { start := i7, «end» := i9 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
      let into1 := index_mut_back s2
      ok (cont (iter1, into1))

/-- [seed_engine::terms::dot::side_row]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.side_row_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (view : program.View) (i : Std.Usize) (i1 : Std.Usize) (into : Slice Std.U32)
  :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, into1) => terms.dot.side_row_loop.body values view i i1 iter1
      into1)
    (iter, into)

/-- [seed_engine::terms::dot::side_row]:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[reducible]
def _root_.seed_engine.terms.dot.side_row
  (values : Slice Std.U32) (view : program.View) (i : Std.Usize)
  (d : program.Dot) (into : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  terms.dot.side_row_loop { start := 0#usize, «end» := d.inner } values view i
    d.outer into

/-- [seed_engine::terms::dot::side_rows]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.side_rows_loop.body
  (values : Slice Std.U32) (view : program.View) (v : program.View)
  (v1 : program.View) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i4 =>
    let i5 ← i4 * len
    let i6 ← i4 + 1#usize
    let i7 ← i6 * len
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := i5, «end» := i7 }
    let s1 ←
      terms.dot.side_row values view i4
        {
          left := v,
          right := v1,
          outer := i,
          rows := i1,
          cols := i2,
          inner := i3
        } s
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [seed_engine::terms::dot::side_rows]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.side_rows_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (view : program.View) (v : program.View) (v1 : program.View) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (out : Slice Std.U32)
  (len : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.dot.side_rows_loop.body values view v v1 i i1
      i2 i3 len iter1 out1)
    (iter, out)

/-- [seed_engine::terms::dot::side_rows]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.side_rows
  (values : Slice Std.U32) (view : program.View) (count : Std.Usize)
  (d : program.Dot) (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let len ← d.inner * d.outer
  terms.dot.side_rows_loop { start := 0#usize, «end» := count } values view
    d.left d.right d.outer d.rows d.cols d.inner out len

/-- [seed_engine::terms::dot::side]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.side
  (values : Slice Std.U32) (view : program.View) (count : Std.Usize)
  (d : program.Dot) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← count * d.inner
  let i1 ← i * d.outer
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) out
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← terms.dot.side_rows values view count d s
  let v2 := deref_mut_back1 s1
  ok (deref_mut_back v2)

/-- [seed_engine::terms::dot::add_inner]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.add_inner_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (s : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some t =>
    let i ← Slice.index_usize a t
    let i1 ← Slice.index_usize b t
    let i2 ← lift (core.num.U32.wrapping_mul i i1)
    let s1 ← lift (core.num.U32.wrapping_add s i2)
    ok (cont (iter1, s1))

/-- [seed_engine::terms::dot::add_inner]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.add_inner_loop
  (iter : core.ops.range.Range Std.Usize) (s : Std.U32) (a : Slice Std.U32)
  (b : Slice Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, s1) => terms.dot.add_inner_loop.body a b iter1 s1)
    (iter, s)

/-- [seed_engine::terms::dot::add_inner]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.add_inner
  (s : Std.U32) (a : Slice Std.U32) (b : Slice Std.U32) : Result Std.U32 := do
  let i := Slice.len a
  terms.dot.add_inner_loop { start := 0#usize, «end» := i } s a b

/-- [seed_engine::terms::dot::add_lanes]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.add_lanes_loop.body
  (u : Slice Std.U32) (v : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some o1 =>
    let i ← Slice.index_usize sum o1
    let i1 ← Slice.index_usize u o1
    let i2 ← Slice.index_usize v o1
    let i3 ← lift (core.num.U32.wrapping_mul i1 i2)
    let i4 ← lift (core.num.U32.wrapping_add i i3)
    let s ← Slice.update sum o1 i4
    ok (cont (iter1, s))

/-- [seed_engine::terms::dot::add_lanes]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (u : Slice Std.U32) (v : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => terms.dot.add_lanes_loop.body u v iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::dot::add_lanes]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.add_lanes
  (sum : Slice Std.U32) (u : Slice Std.U32) (v : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len sum
  terms.dot.add_lanes_loop { start := 0#usize, «end» := i } sum u v

/-- [seed_engine::terms::dot::add_entries]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.add_entries_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32) (outer : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← t * outer
    let i1 ← t + 1#usize
    let i2 ← i1 * outer
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) a { start := i, «end» := i2 }
    let i3 ← t * outer
    let i4 ← t + 1#usize
    let i5 ← i4 * outer
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) b { start := i3, «end» := i5 }
    let sum1 ← terms.dot.add_lanes sum s s1
    ok (cont (iter1, sum1))

/-- [seed_engine::terms::dot::add_entries]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.add_entries_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (a : Slice Std.U32) (b : Slice Std.U32) (outer : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => terms.dot.add_entries_loop.body a b outer iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::dot::add_entries]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.add_entries
  (sum : Slice Std.U32) (a : Slice Std.U32) (b : Slice Std.U32)
  («from» : Std.Usize) («end» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let outer := Slice.len sum
  terms.dot.add_entries_loop { start := «from», «end» } sum a b outer

/-- [seed_engine::terms::dot::add_terms]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.add_terms
  (sum : Slice Std.U32) (a : Slice Std.U32) (b : Slice Std.U32)
  («from» : Std.Usize) («end» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len sum
  if i = 1#usize
  then
    let i1 ← Slice.index_usize sum 0#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) a { start := «from», «end» }
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) b { start := «from», «end» }
    let i2 ← terms.dot.add_inner i1 s s1
    Slice.update sum 0#usize i2
  else terms.dot.add_entries sum a b «from» «end»

/-- [seed_engine::terms::dot::reduce]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.reduce_loop.body
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some o1 =>
    let i ← Slice.index_usize sum o1
    let i1 ← fp.reduce i
    let s ← Slice.update sum o1 i1
    ok (cont (iter1, s))

/-- [seed_engine::terms::dot::reduce]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => terms.dot.reduce_loop.body iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::dot::reduce]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.reduce (sum : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len sum
  terms.dot.reduce_loop { start := 0#usize, «end» := i } sum

/-- [seed_engine::terms::dot::sums]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.sums_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32) (inner : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some part =>
    let i ← part + 1#usize
    let i1 ← fp.ROOM * i
    let «end» ←
      if inner < i1
      then ok inner
      else do
           let i2 ← part + 1#usize
           fp.ROOM * i2
    let i2 ← fp.ROOM * part
    let sum1 ← terms.dot.add_terms sum a b i2 «end»
    let sum2 ← terms.dot.reduce sum1
    ok (cont (iter1, sum2))

/-- [seed_engine::terms::dot::sums]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.sums_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (a : Slice Std.U32) (b : Slice Std.U32) (inner : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => terms.dot.sums_loop.body a b inner iter1 sum1)
    (iter, sum)

/-- [seed_engine::terms::dot::sums]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.sums
  (sum : Slice Std.U32) (a : Slice Std.U32) (b : Slice Std.U32)
  (inner : Std.Usize) :
  Result (Slice Std.U32)
  := do
  let i ← core.num.Usize.div_ceil inner fp.ROOM
  terms.dot.sums_loop { start := 0#usize, «end» := i } sum a b inner

/-- [seed_engine::terms::dot::all_sums]: loop body 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop_body]
def _root_.seed_engine.terms.dot.all_sums_loop.body
  (x : Slice Std.U32) (y : Slice Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i3 =>
    let i4 ← i3 / i1
    let r ← i4 * len
    let i5 ← i3 % i1
    let c ← i5 * len
    let i6 ← i3 * i
    let i7 ← i3 + 1#usize
    let i8 ← i7 * i
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) out
        { start := i6, «end» := i8 }
    let i9 ← r + len
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) x { start := r, «end» := i9 }
    let i10 ← c + len
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) y { start := c, «end» := i10 }
    let s3 ← terms.dot.sums s s1 s2 i2
    let out1 := index_mut_back s3
    ok (cont (iter1, out1))

/-- [seed_engine::terms::dot::all_sums]: loop 0:
    Source: 'seed-engine/src/terms/dot.rs' -/
@[rust_loop]
def _root_.seed_engine.terms.dot.all_sums_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (y : Slice Std.U32) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (out : Slice Std.U32) (len : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => terms.dot.all_sums_loop.body x y i i1 i2 len iter1
      out1)
    (iter, out)

/-- [seed_engine::terms::dot::all_sums]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.all_sums
  (x : Slice Std.U32) (y : Slice Std.U32) (d : program.Dot)
  (out : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let len ← d.inner * d.outer
  let i ← d.rows * d.cols
  terms.dot.all_sums_loop { start := 0#usize, «end» := i } x y d.outer 
    d.cols d.inner out len

/-- [seed_engine::terms::dot::residues]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.residues
  (left : Slice Std.U32) (right : Slice Std.U32) (d : program.Dot) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let x ← terms.dot.side left d.left d.rows d
  let y ← terms.dot.side right d.right d.cols d
  let i ← d.rows * d.cols
  let i1 ← i * d.outer
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) x
  let s := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) y
  let s1 := alloc.vec.Vec.deref v1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s3 ← terms.dot.all_sums s s1 d s2
  ok (deref_mut_back s3)

/-- [seed_engine::terms::dot::stored]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.stored
  (store1 : store.Store) (d : program.Dot) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let d1 ← store.Store.point store1 d.left.wire
  let s ← store.Data.residues d1
  let d2 ← store.Store.point store1 d.right.wire
  let s1 ← store.Data.residues d2
  terms.dot.residues s s1 d

/-- [seed_engine::terms::dot::shorts]:
    Source: 'seed-engine/src/terms/dot.rs' -/
def _root_.seed_engine.terms.dot.shorts
  (store1 : store.Store) (d : program.Dot) (inner : Option program.Dot) :
  Result (alloc.vec.Vec Std.U32)
  := do
  match inner with
  | none => terms.dot.stored store1 d
  | some inner1 =>
    let d1 ← store.Store.point store1 d.left.wire
    let s ← store.Data.residues d1
    let v ← terms.dot.stored store1 inner1
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v1
    terms.dot.residues s s1 d

end seed_engine
