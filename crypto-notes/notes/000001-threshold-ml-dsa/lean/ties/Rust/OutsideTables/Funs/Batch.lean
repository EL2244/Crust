-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.AllocSrcVecMod
import Rust.OutsideTables.Funs.Draw
import Rust.OutsideTables.Funs.Order
import Rust.OutsideTables.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::batch::{impl core::ops::drop::Drop for outside_tables::batch::Made}::drop]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Made.Insts.CoreOpsDropDrop.drop
  (self : batch.Made) : Result batch.Made := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      2#usize (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) self.x
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.u
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.bits
  ok { self with x := v, u := v1, bits := v2 }

/-- Trait implementation: [outside_tables::batch::{impl core::ops::drop::Drop for outside_tables::batch::Made}]
    Source: 'outside-tables/src/batch.rs' -/
@[reducible]
def _root_.outside_tables.batch.Made.Insts.CoreOpsDropDrop : core.ops.drop.Drop batch.Made := {
  drop := batch.Made.Insts.CoreOpsDropDrop.drop
}

/-- [outside_tables::batch::add_low]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.add_low_loop.body
  (drawn : Slice Std.U64) (weight : Std.U64)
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
    let i2 ← Slice.index_usize drawn i
    let i3 ← lift (core.num.U64.wrapping_mul i2 weight)
    let i4 ← lift (core.num.U64.wrapping_add i1 i3)
    let s ← Slice.update «to» i i4
    ok (cont (iter1, s))

/-- [outside_tables::batch::add_low]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.add_low_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64)
  (drawn : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.add_low_loop.body drawn weight iter1 to1)
    (iter, «to»)

/-- [outside_tables::batch::add_low]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.add_low
  («to» : Slice Std.U64) (drawn : Slice Std.U64) (weight : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «to»
  batch.add_low_loop { start := 0#usize, «end» := i } «to» drawn weight

/-- [outside_tables::batch::add]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.add
  (run : seed_engine.run.Run) (lift1 : frazil.batch.Lift) (weight : Std.U64)
  («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let drawn ← seed_engine.run.Run.wide run lift1.drawn
  match lift1.square with
  | none =>
    let to1 ← batch.add_low «to» drawn weight
    ok (core.result.Result.Ok (), to1)
  | some square =>
    match lift1.kept with
    | none =>
      let s ← seed_engine.run.Run.public_wide run square
      seed_engine.lifts.add «to» drawn s none weight
    | some reply =>
      let s ← seed_engine.run.Run.public_wide run square
      let s1 ← seed_engine.run.Run.public_bits run reply
      seed_engine.lifts.add «to» drawn s (some s1) weight

/-- [outside_tables::batch::add_after]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.add_after
  (before : core.result.Result Unit seed_engine.Abort)
  (run : seed_engine.run.Run) (lift1 : frazil.batch.Lift) (weight : Std.U64)
  («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    batch.add run lift1 weight «to»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, «to»)

/-- [outside_tables::batch::add_number]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.add_number_loop.body
  (run : seed_engine.run.Run) (bits : Slice frazil.batch.Lift)
  (factor : Std.U64) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice Std.U64) (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64) ×
    (core.result.Result Unit seed_engine.Abort)) ((core.result.Result Unit
    seed_engine.Abort) × (Slice Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, «to»))
  | some i =>
    let l ← Slice.index_usize bits i
    let i1 ← 1#u64 <<< i
    let i2 ← lift (core.num.U64.wrapping_mul factor i1)
    let (result1, to1) ← batch.add_after result run l i2 «to»
    ok (cont (iter1, to1, result1))

/-- [outside_tables::batch::add_number]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.add_number_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (bits : Slice frazil.batch.Lift) (factor : Std.U64) («to» : Slice Std.U64)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  loop
    (fun (iter1, to1, result1) => batch.add_number_loop.body run bits factor
      iter1 to1 result1)
    (iter, «to», result)

/-- [outside_tables::batch::add_number]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.add_number
  (run : seed_engine.run.Run) (bits : Slice frazil.batch.Lift)
  (factor : Std.U64) («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let i := Slice.len bits
  batch.add_number_loop { start := 0#usize, «end» := i } run bits factor «to»
    (core.result.Result.Ok ())

/-- [outside_tables::batch::add_place]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.add_place
  (run : seed_engine.run.Run) (lifts : Slice frazil.batch.Lift)
  («to» : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let i := Slice.len lifts
  let width ← i - 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      frazil.batch.Lift) lifts { «end» := width }
  let (r, to1) ← batch.add_number run s 1#u64 «to»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let l ← Slice.index_usize lifts width
    let i1 ← 1#u64 <<< width
    let i2 ← lift (core.num.U64.wrapping_sub 1#u64 i1)
    batch.add run l i2 to1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, to1)

/-- [outside_tables::batch::any_odd]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.any_odd_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize x k
    let i1 ← lift (i &&& 1#u64)
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [outside_tables::batch::any_odd]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.any_odd_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => batch.any_odd_loop.body x iter1 out1)
    (iter, out)

/-- [outside_tables::batch::any_odd]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.any_odd (x : Slice Std.U64) : Result Std.U64 := do
  let i := Slice.len x
  batch.any_odd_loop { start := 0#usize, «end» := i } x 0#u64

/-- [outside_tables::batch::odd_square]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.odd_square
  (run : seed_engine.run.Run) (lift1 : frazil.batch.Lift) :
  Result Std.U64
  := do
  match lift1.square with
  | none => ok 0#u64
  | some square =>
    let s ← seed_engine.run.Run.public_wide run square
    batch.any_odd s

/-- [outside_tables::batch::odd]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.odd_loop.body
  (run : seed_engine.run.Run) (lifts : Slice frazil.batch.Lift)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize lifts i
    let i1 ← batch.odd_square run l
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [outside_tables::batch::odd]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.odd_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (lifts : Slice frazil.batch.Lift) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => batch.odd_loop.body run lifts iter1 out1)
    (iter, out)

/-- [outside_tables::batch::odd]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.odd
  (run : seed_engine.run.Run) (lifts : Slice frazil.batch.Lift) :
  Result Bool
  := do
  let i := Slice.len lifts
  let out ← batch.odd_loop { start := 0#usize, «end» := i } run lifts 0#u64
  ok (out = 1#u64)

/-- [outside_tables::batch::minus]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.minus_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← core.num.U64.wrapping_neg i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [outside_tables::batch::minus]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.minus_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.minus_loop.body x iter1 out1)
    (iter, out)

/-- [outside_tables::batch::minus]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.minus (x : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len x
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len x
  batch.minus_loop { start := 0#usize, «end» := i1 } x out

/-- [outside_tables::batch::part]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.part_loop.body
  (x : Slice Std.U64) («at» : Std.Usize) (count : Std.Usize) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← count * c
    let i1 ← i + «at»
    let i2 ← len * i1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i2 }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s
        { «end» := len }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 out s1
    ok (cont (iter1, out1))

/-- [outside_tables::batch::part]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.part_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  («at» : Std.Usize) (count : Std.Usize) (len : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => batch.part_loop.body x «at» count len iter1 out1)
    (iter, out)

/-- [outside_tables::batch::part]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.part
  (x : Slice Std.U64) (t : (Std.Usize × Std.Usize × Std.Usize)) (m : Std.Usize)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let («at», count, len) := t
  let i ← m * len
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let out1 ←
    batch.part_loop { start := 0#usize, «end» := m } x «at» count len out
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out1)
  let s1 ← seed_engine.lifts.cut s n
  ok (deref_mut_back s1)

/-- [outside_tables::batch::lay]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.lay_loop.body
  (a : Std.Usize) («from» : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Slice.index_usize «from» i
    let i2 ← i1 <<< a
    let s ← Slice.update «to» i i2
    ok (cont (iter1, s))

/-- [outside_tables::batch::lay]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.lay_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.Usize)
  («to» : Slice Std.U64) («from» : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.lay_loop.body a «from» iter1 to1)
    (iter, «to»)

/-- [outside_tables::batch::lay]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.lay
  (both : Slice Std.U64) (x : Slice Std.U64) (a : Std.Usize) (k : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i ← frazil.profile.BOTH * k
  let i1 ← Array.index_usize frazil.profile.PLACES 0#usize
  let i2 ← a * i1
  let i3 ← i + i2
  let («to», index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) both
      { start := i3 }
  let i4 ← Array.index_usize frazil.profile.PLACES a
  let i5 ← i4 * k
  let «from» ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
      { start := i5 }
  let i6 ← Array.index_usize frazil.profile.PLACES a
  let to1 ← batch.lay_loop { start := 0#usize, «end» := i6 } a «to» «from»
  ok (index_mut_back to1)

/-- [outside_tables::batch::joined]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.joined_loop.body
  (first : Slice Std.U64) (second : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (both : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done both)
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut both)
    let s1 ← batch.lay s first 0#usize k
    let both1 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut both1)
    let s3 ← batch.lay s2 second 1#usize k
    let both2 := deref_mut_back1 s3
    ok (cont (iter1, both2))

/-- [outside_tables::batch::joined]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.joined_loop
  (iter : core.ops.range.Range Std.Usize) (first : Slice Std.U64)
  (second : Slice Std.U64) (both : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, both1) => batch.joined_loop.body first second iter1 both1)
    (iter, both)

/-- [outside_tables::batch::joined]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.joined
  (first : Slice Std.U64) (second : Slice Std.U64) (runs : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← runs * frazil.profile.BOTH
  let both ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  batch.joined_loop { start := 0#usize, «end» := runs } first second both

/-- [outside_tables::batch::add_scaled]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.add_scaled_loop.body
  (modulus : frazil.draw.Modulus) (shown : Slice Std.U64) (under : Std.U64)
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
    let i2 ← Slice.index_usize shown i
    let i3 ← frazil.draw.Modulus.scaled modulus i2 under
    let i4 ← frazil.draw.Modulus.add modulus i1 i3
    let s ← Slice.update «to» i i4
    ok (cont (iter1, s))

/-- [outside_tables::batch::add_scaled]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.add_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (modulus : frazil.draw.Modulus)
  («to» : Slice Std.U64) (shown : Slice Std.U64) (under : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, to1) => batch.add_scaled_loop.body modulus shown under iter1
      to1)
    (iter, «to»)

/-- [outside_tables::batch::add_scaled]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.add_scaled
  (modulus : frazil.draw.Modulus) («to» : Slice Std.U64)
  (shown : Slice Std.U64) (under : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len «to»
  batch.add_scaled_loop { start := 0#usize, «end» := i } modulus «to» shown
    under

/-- [outside_tables::batch::point]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.point_loop.body
  (planes : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i := Slice.len planes
    let i1 ← c * i
    let i2 ← i1 / m
    let i3 ← «at» / 64#usize
    let i4 ← i2 + i3
    let i5 ← Slice.index_usize planes i4
    let i6 ← «at» % 64#usize
    let i7 ← i5 >>> i6
    let i8 ← lift (i7 &&& 1#u64)
    let i9 ← lift (UScalar.cast .U8 i8)
    let i10 ← i9 <<< c
    let out1 ← lift (out ||| i10)
    ok (cont (iter1, out1))

/-- [outside_tables::batch::point]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.point_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (m : Std.Usize) («at» : Std.Usize) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => batch.point_loop.body planes m «at» iter1 out1)
    (iter, out)

/-- [outside_tables::batch::point]:
    Source: 'outside-tables/src/batch.rs' -/
@[reducible]
def _root_.outside_tables.batch.point
  (planes : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize) :
  Result Std.U8
  := do
  batch.point_loop { start := 0#usize, «end» := m } planes m «at» 0#u8

/-- [outside_tables::batch::{outside_tables::batch::Batch}::start]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.start
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (p : (seed_engine.name.Request × order.Order))
  (without : Std.U64) :
  Result (core.result.Result (batch.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (request, order1) := p
  let o ← order.Order.inner order1
  let r ← frazil.batch.Layout.new share.record.profile.inner keys.terms o 0#u64
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (layout, plan) := val
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let r1 ← seed_engine.run.Run.start keys salt request s plan
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (run, out) := val1
      let drawn ← draw.Drawn.Insts.CoreDefaultDefault.default
      let v :=
        alloc.vec.Vec.with_capacity (Array (alloc.vec.Vec Std.U64) 2#usize)
          keys.terms.slots
      let x ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (Array.Insts.ZeroizeZeroize 2#usize
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)))) v
      ok (core.result.Result.Ok
        ({ run, layout, order := order1, drawn, x, without }, out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [outside_tables::batch::{outside_tables::batch::Batch}::cover]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.cover
  (self : batch.Batch) (s : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U64)) self.drawn.scaled s
  let s1 := alloc.vec.Vec.deref v
  let v1 ← batch.minus s1
  let covered ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.batch.Kits) self.layout.kits s
  let s2 := alloc.vec.Vec.deref k.circle
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) covered
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (r, s4) ← batch.add_number self.run s2 1#u64 s3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Kits) self.layout.kits s
    let s5 := alloc.vec.Vec.deref k1.low
    let v3 := deref_mut_back1 s4
    let covered1 := deref_mut_back v3
    let (v4, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) covered1
    let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
    let (r1, s7) ← batch.add_number self.run s5 core.num.U64.MAX s6
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let k2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          frazil.batch.Kits) self.layout.kits s
      let v5 := deref_mut_back3 s7
      let covered2 := deref_mut_back2 v5
      let (v6, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) covered2
      let (v7, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v6
      let r2 ← seed_engine.run.Run.give_wide self.run k2.covered v7
      ok (core.result.Result.Ok (), { self with run := r2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::cover_after]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.cover_after
  (self : batch.Batch) (before : core.result.Result Unit seed_engine.Abort)
  (s : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← seed_engine.run.Run.impl.done self.run
    let p ← seed_engine.run.Run.impl.plan self.run
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Kits) self.layout.kits s
    let i1 ← seed_engine.program.Plan.ready p k.covered
    if i = i1
    then batch.Batch.cover self s
    else ok (core.result.Result.Ok (), self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, self)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::kits]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.Batch.kits_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch ×
    (core.result.Result Unit seed_engine.Abort)) ((core.result.Result Unit
    seed_engine.Abort) × batch.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self))
  | some s =>
    let (result1, self1) ← batch.Batch.cover_after self result s
    ok (cont (iter1, self1, result1))

/-- [outside_tables::batch::{outside_tables::batch::Batch}::kits]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.Batch.kits_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  loop
    (fun (iter1, self1, result1) => batch.Batch.kits_loop.body iter1 self1
      result1)
    (iter, self, result)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::kits]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.kits
  (self : batch.Batch) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let i := alloc.vec.Vec.len self.layout.kits
  batch.Batch.kits_loop { start := 0#usize, «end» := i } self
    (core.result.Result.Ok ())

/-- [outside_tables::batch::{outside_tables::batch::Batch}::form_nonces]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.form_nonces
  (self : batch.Batch) (s : Std.Usize) (m : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let p ← seed_engine.run.Run.impl.plan self.run
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.batch.Nonces) self.layout.nonces s
  let i ← seed_engine.program.Plan.count p n.minus
  let i1 ← i / 256#usize
  let runs ← m * i1
  let i2 ← Array.index_usize frazil.profile.PLACES 0#usize
  let i3 ← runs * i2
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
  let first ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i4 ← Array.index_usize frazil.profile.PLACES 1#usize
  let i5 ← runs * i4
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i5
  let second ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v1
  let n1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.batch.Nonces) self.layout.nonces s
  let v2 ← Array.index_usize n1.lifts 0#usize
  let s1 := alloc.vec.Vec.deref v2
  let (v3, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) first
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v3)
  let (r, s3) ← batch.add_place self.run s1 s2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let n2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Nonces) self.layout.nonces s
    let v4 ← Array.index_usize n2.lifts 1#usize
    let s4 := alloc.vec.Vec.deref v4
    let (v5, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) second
    let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v5)
    let (r1, s6) ← batch.add_place self.run s4 s5
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let n3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          frazil.batch.Nonces) self.layout.nonces s
      let v6 := deref_mut_back1 s3
      let first1 := deref_mut_back v6
      let v7 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) first1
      let s7 := alloc.vec.Vec.deref v7
      let v8 := deref_mut_back3 s6
      let second1 := deref_mut_back2 v8
      let v9 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) second1
      let s8 := alloc.vec.Vec.deref v9
      let v10 ← batch.joined s7 s8 runs
      let r2 ← seed_engine.run.Run.give_wide self.run n3.x v10
      let (v11, deref_mut_back4) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          2#usize (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)))) self.x
      let (v12, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) first1
      let (v13, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v12
      let (v14, _) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) second1
      let (v15, _) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v14
      let v16 ←
        alloc.vec.Vec.push v11 (Array.make 2#usize [ v13, v15 ] : Array
          (alloc.vec.Vec Std.U64) 2#usize)
      let z := deref_mut_back4 v16
      ok (core.result.Result.Ok (), { self with run := r2, x := z })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::nonces_after]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.nonces_after
  (self : batch.Batch) (before : core.result.Result Unit seed_engine.Abort)
  (s : Std.Usize) (m : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch before
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← seed_engine.run.Run.impl.done self.run
    let p ← seed_engine.run.Run.impl.plan self.run
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Nonces) self.layout.nonces s
    let i1 ← seed_engine.program.Plan.ready p n.x
    if i = i1
    then batch.Batch.form_nonces self s m
    else ok (core.result.Result.Ok (), self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, self)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::nonces]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.Batch.nonces_loop.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch ×
    (core.result.Result Unit seed_engine.Abort)) ((core.result.Result Unit
    seed_engine.Abort) × batch.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self))
  | some s =>
    let (result1, self1) ← batch.Batch.nonces_after self result s m
    ok (cont (iter1, self1, result1))

/-- [outside_tables::batch::{outside_tables::batch::Batch}::nonces]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.Batch.nonces_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch) (m : Std.Usize)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  loop
    (fun (iter1, self1, result1) => batch.Batch.nonces_loop.body m iter1 self1
      result1)
    (iter, self, result)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::nonces]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.nonces
  (self : batch.Batch) (m : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let i := alloc.vec.Vec.len self.layout.nonces
  batch.Batch.nonces_loop { start := 0#usize, «end» := i } self m
    (core.result.Result.Ok ())

/-- [outside_tables::batch::{outside_tables::batch::Batch}::odd]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.Batch.odd_loop0.body
  (r : seed_engine.run.Run) (v : alloc.vec.Vec frazil.batch.Nonces)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Nonces) v s
    let v1 ← Array.index_usize n.lifts 0#usize
    let s1 := alloc.vec.Vec.deref v1
    let b ← batch.odd r s1
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Nonces) v s
    let v2 ← Array.index_usize n1.lifts 1#usize
    let s2 := alloc.vec.Vec.deref v2
    let b1 ← batch.odd r s2
    ok (cont (iter1, (out || b) || b1))

/-- [outside_tables::batch::{outside_tables::batch::Batch}::odd]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.Batch.odd_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec frazil.batch.Nonces) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => batch.Batch.odd_loop0.body r v iter1 out1)
    (iter, out)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::odd]: loop body 1:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.Batch.odd_loop1.body
  (r : seed_engine.run.Run) (v : alloc.vec.Vec frazil.batch.Kits)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Kits) v s
    let s1 := alloc.vec.Vec.deref k.circle
    let b ← batch.odd r s1
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Kits) v s
    let s2 := alloc.vec.Vec.deref k1.low
    let b1 ← batch.odd r s2
    ok (cont (iter1, (out || b) || b1))

/-- [outside_tables::batch::{outside_tables::batch::Batch}::odd]: loop 1:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.Batch.odd_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec frazil.batch.Kits) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => batch.Batch.odd_loop1.body r v iter1 out1)
    (iter, out)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::odd]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.odd (self : batch.Batch) : Result Bool := do
  let i := alloc.vec.Vec.len self.layout.nonces
  let out ←
    batch.Batch.odd_loop0 { start := 0#usize, «end» := i } self.run
      self.layout.nonces false
  let i1 := alloc.vec.Vec.len self.layout.kits
  batch.Batch.odd_loop1 { start := 0#usize, «end» := i1 } self.run
    self.layout.kits out

/-- [outside_tables::batch::{outside_tables::batch::Batch}::begin]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.Batch.begin_loop.body
  (v : alloc.vec.Vec frazil.batch.Nonces) (d : draw.Drawn) (share : key.Share)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    (seed_engine.run.Run × draw.Drawn))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, d))
  | some s =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Nonces) v s
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) d.r s
    let s1 := alloc.vec.Vec.deref v1
    let v2 ← batch.minus s1
    let r1 ← seed_engine.run.Run.give_wide r n.minus v2
    let n1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        frazil.batch.Nonces) v s
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) share.ring s
    let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU64 v3
    let r2 ← seed_engine.run.Run.give_wide r1 n1.key v4
    ok (cont (iter1, r2))

/-- [outside_tables::batch::{outside_tables::batch::Batch}::begin]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.Batch.begin_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec frazil.batch.Nonces) (d : draw.Drawn) (share : key.Share)
  :
  Result (seed_engine.run.Run × draw.Drawn)
  := do
  loop
    (fun (iter1, r1) => batch.Batch.begin_loop.body v d share iter1 r1)
    (iter, r)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::begin]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.begin
  (self : batch.Batch) (share : key.Share) : Result batch.Batch := do
  let i := alloc.vec.Vec.len self.layout.nonces
  let (r, d) ←
    batch.Batch.begin_loop { start := 0#usize, «end» := i } self.run
      self.layout.nonces self.drawn share
  ok { self with run := r, drawn := d }

/-- [outside_tables::batch::{outside_tables::batch::Batch}::work]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.work
  (self : batch.Batch) (share : key.Share) (keys : seed_engine.keys.Keys) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let done1 ← seed_engine.run.Run.impl.done self.run
  let (self1, share1) ←
    if done1 = 0#usize
    then
      do
      let a ← seed_engine.run.Run.impl.rid self.run
      let d ← draw.batch keys share.record.profile self.order a self.without
      let self2 ← batch.Batch.begin { self with drawn := d } share
      ok (self2, share)
    else ok (self, share)
  let bad ← if done1 = 1#usize
            then batch.Batch.odd self1
            else ok false
  let s ← frazil.profile.Profile.small share1.record.profile.inner
  let (r, self2) ← batch.Batch.nonces self1 s.m
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, self3) ← batch.Batch.kits self2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      if bad
      then ok (core.result.Result.Err seed_engine.Abort.Test, self3)
      else ok (core.result.Result.Ok (), self3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self2)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::step]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.step
  (self : batch.Batch) (share : key.Share) (keys : seed_engine.keys.Keys)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    batch.Batch)
  := do
  let (r, r1) ← seed_engine.run.Run.take self.run keys reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r2, self1) ← batch.Batch.work { self with run := r1 } share keys
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r3, r4) ← seed_engine.run.Run.send self1.run keys
      ok (r3, { self1 with run := r4 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r3, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r2, { self with run := r1 })

/-- [outside_tables::batch::{outside_tables::batch::Batch}::waits_for_verdict]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.waits_for_verdict (self : batch.Batch) : Result Bool := do
  seed_engine.run.Run.waits_for_verdict self.run

/-- [outside_tables::batch::{outside_tables::batch::Batch}::attempt]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.attempt
  (self : batch.Batch) (p : frazil.profile.Profile) (y : Std.Usize)
  (out : batch.Made) :
  Result batch.Made
  := do
  let s ← frazil.profile.Profile.small p
  let slot ← y % p.slots
  let «at» ← y / p.slots
  let i ← Array.index_usize self.order.counts 0#usize
  let count ← frazil.items.in_slot i p.slots slot
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.batch.Nonces) self.layout.nonces slot
  let s1 ← seed_engine.run.Run.public_wide self.run n.shown
  let i1 ← 256#usize * «at»
  let shown ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s1
      { start := i1 }
  let i2 ← seed_engine.large.P
  let m ← frazil.draw.Modulus.new i2
  let (v, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.U64)) out.u y
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) v { «end» := 256#usize }
  let i3 ← frazil.profile.Profile.ring p 0#usize
  let i4 ← 1#u64 <<< i3
  let s3 ← batch.add_scaled m s2 shown i4
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)))) self.x
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec Std.U64) 2#usize)) v1 slot
  let v2 ← Array.index_usize a 0#usize
  let s4 := alloc.vec.Vec.deref v2
  let i5 ← Array.index_usize frazil.profile.PLACES 0#usize
  let i6 ← frazil.profile.Profile.ring p 0#usize
  let first ← batch.part s4 («at», count, i5) s.m i6
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 2#usize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)))) self.x
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (alloc.vec.Vec Std.U64) 2#usize)) v3 slot
  let v4 ← Array.index_usize a1 1#usize
  let s5 := alloc.vec.Vec.deref v4
  let i7 ← Array.index_usize frazil.profile.PLACES 1#usize
  let i8 ← frazil.profile.Profile.ring p 1#usize
  let second ← batch.part s5 («at», count, i7) s.m i8
  let v5 ←
    alloc.vec.Vec.push out.x (Array.make 2#usize [ first, second ] : Array
      (alloc.vec.Vec Std.U64) 2#usize)
  let v6 := index_mut_back1 s3
  let v7 := index_mut_back v6
  ok { out with x := v5, u := v7 }

/-- [outside_tables::batch::{outside_tables::batch::Batch}::kit]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.Batch.kit_loop.body
  (r : seed_engine.run.Run) (f : frazil.profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.Usize 2#usize) (i4 : Std.Usize) (r1 : frazil.profile.Row)
  (i5 : Std.U32) (i6 : Std.U64) (b : Bool) (s : frazil.profile.Seeds)
  (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool) (g : frazil.sealed.Guards)
  (i9 : Std.U8) (y : Std.Usize) (v : alloc.vec.Vec seed_engine.program.Wire)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some j =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v j
    let s1 ← seed_engine.run.Run.bits r w
    let s2 ←
      frazil.profile.Profile.small
        {
          form := f,
          t := i,
          n := i1,
          f := i2,
          slots := i3,
          panels := a,
          digits := i4,
          row := r1,
          last := i5,
          level := i6,
          late := b,
          seeds := s,
          cheaters := i7,
          signers := i8,
          firm := b1,
          guards := g,
          levers := i9
        }
    let i10 ← batch.point s1 s2.m «at»
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v1 y
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v2
        j
    let v3 := index_mut_back1 i10
    let v4 := index_mut_back v3
    ok (cont (iter1, v4))

/-- [outside_tables::batch::{outside_tables::batch::Batch}::kit]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.Batch.kit_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (f : frazil.profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (a : Array Std.Usize 2#usize) (i4 : Std.Usize)
  (r1 : frazil.profile.Row) (i5 : Std.U32) (i6 : Std.U64) (b : Bool)
  (s : frazil.profile.Seeds) (i7 : Std.Usize) (i8 : Std.U32) (b1 : Bool)
  (g : frazil.sealed.Guards) (i9 : Std.U8) (y : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec seed_engine.program.Wire) («at» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v2) => batch.Batch.kit_loop.body r f i i1 i2 i3 a i4 r1 i5 i6
      b s i7 i8 b1 g i9 y v1 «at» iter1 v2)
    (iter, v)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::kit]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.kit
  (self : batch.Batch) (p : frazil.profile.Profile) (y : Std.Usize)
  (out : batch.Made) :
  Result batch.Made
  := do
  let i ← y % p.slots
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      frazil.batch.Kits) self.layout.kits i
  let «at» ← y / p.slots
  let i1 ← seed_engine.large.P
  let m ← frazil.draw.Modulus.new i1
  let s ← seed_engine.run.Run.public_wide self.run l.shown
  let i2 ← Slice.index_usize s «at»
  let i3 ← 1#u64 <<< frazil.profile.CIRCLE
  let shown ← frazil.draw.Modulus.scaled m i2 i3
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both)
      out.wires y
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
      b.p 0#usize
  let i5 ← seed_engine.large.add i4 shown
  let (b1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice forms.Both)
      out.wires y
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
      b1.p 0#usize
  let i6 ← frazil.profile.Profile.cells p
  let v := index_mut_back1 i5
  let v1 := index_mut_back { b1 with p := v }
  let v2 ←
    batch.Batch.kit_loop { start := 0#usize, «end» := i6 } self.run p.form 
      p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late 
      p.seeds p.cheaters p.signers p.firm p.guards p.levers y out.bits
      l.verdicts «at»
  ok { out with wires := v1, bits := v2 }

/-- [outside_tables::batch::{outside_tables::batch::Batch}::made]: loop body 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.Batch.made_loop0.body
  (r : seed_engine.run.Run) (l : frazil.batch.Layout)
  (a : Array Std.Usize 3#usize) (b : Bool) (i : Std.Usize) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec forms.Both)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (alloc.vec.Vec Std.U64)
  2#usize))) (i2 : Std.U64) (p : frazil.profile.Profile)
  (iter : core.ops.range.Range Std.Usize) (out : batch.Made) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Made)
    batch.Made)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let out1 ←
      batch.Batch.attempt
        {
          run := r,
          layout := l,
          order := { counts := a, short := b, turn := i, signers := i1 },
          drawn := { r := v, u := v1, wires := v2, scaled := v3 },
          x := z,
          without := i2
        } p y out
    ok (cont (iter1, out1))

/-- [outside_tables::batch::{outside_tables::batch::Batch}::made]: loop 0:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.Batch.made_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (l : frazil.batch.Layout) (a : Array Std.Usize 3#usize) (b : Bool)
  (i : Std.Usize) (i1 : Std.U64) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec forms.Both)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (alloc.vec.Vec Std.U64)
  2#usize))) (i2 : Std.U64) (p : frazil.profile.Profile) (out : batch.Made) :
  Result batch.Made
  := do
  loop
    (fun (iter1, out1) => batch.Batch.made_loop0.body r l a b i i1 v v1 v2 v3 z
      i2 p iter1 out1)
    (iter, out)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::made]: loop body 1:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop_body]
def _root_.outside_tables.batch.Batch.made_loop1.body
  (r : seed_engine.run.Run) (l : frazil.batch.Layout)
  (a : Array Std.Usize 3#usize) (b : Bool) (i : Std.Usize) (i1 : Std.U64)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec forms.Both)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (alloc.vec.Vec Std.U64)
  2#usize))) (i2 : Std.U64) (p : frazil.profile.Profile)
  (iter : core.ops.range.Range Std.Usize) (out : batch.Made) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Made)
    batch.Made)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let out1 ←
      batch.Batch.kit
        {
          run := r,
          layout := l,
          order := { counts := a, short := b, turn := i, signers := i1 },
          drawn := { r := v, u := v1, wires := v2, scaled := v3 },
          x := z,
          without := i2
        } p y out
    ok (cont (iter1, out1))

/-- [outside_tables::batch::{outside_tables::batch::Batch}::made]: loop 1:
    Source: 'outside-tables/src/batch.rs' -/
@[rust_loop]
def _root_.outside_tables.batch.Batch.made_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (l : frazil.batch.Layout) (a : Array Std.Usize 3#usize) (b : Bool)
  (i : Std.Usize) (i1 : Std.U64) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec forms.Both)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array (alloc.vec.Vec Std.U64)
  2#usize))) (i2 : Std.U64) (p : frazil.profile.Profile) (out : batch.Made) :
  Result batch.Made
  := do
  loop
    (fun (iter1, out1) => batch.Batch.made_loop1.body r l a b i i1 v v1 v2 v3 z
      i2 p iter1 out1)
    (iter, out)

/-- [outside_tables::batch::{outside_tables::batch::Batch}::made]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.made
  (self : batch.Batch) (p : frazil.profile.Profile)
  (digest : Array Std.U8 64#usize) :
  Result (batch.Made × batch.Batch)
  := do
  let rid ← seed_engine.run.Run.impl.rid self.run
  let attempts ← Array.index_usize self.order.counts 0#usize
  let kits ← Array.index_usize self.order.counts 1#usize
  let (u, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec
      Std.U64)) self.drawn.u
  let (wires, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault forms.Both)
      self.drawn.wires
  let x :=
    alloc.vec.Vec.with_capacity (Array (alloc.vec.Vec Std.U64) 2#usize)
      attempts
  let i ← frazil.profile.Profile.cells p
  let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let bits ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v2
      kits
  let out ←
    batch.Batch.made_loop0 { start := 0#usize, «end» := attempts } self.run
      self.layout self.order.counts self.order.short self.order.turn
      self.order.signers self.drawn.r v v1 self.drawn.scaled self.x
      self.without p { order := self.order, rid, digest, x, u, wires, bits }
  let out1 ←
    batch.Batch.made_loop1 { start := 0#usize, «end» := kits } self.run
      self.layout self.order.counts self.order.short self.order.turn
      self.order.signers self.drawn.r v v1 self.drawn.scaled self.x
      self.without p out
  ok (out1, { self with drawn := { self.drawn with u := v, wires := v1 } })

/-- [outside_tables::batch::{outside_tables::batch::Batch}::finish]:
    Source: 'outside-tables/src/batch.rs' -/
def _root_.outside_tables.batch.Batch.finish
  (self : batch.Batch) (share : key.Share) (reply : Slice Std.U8) :
  Result (core.result.Result batch.Made seed_engine.Abort)
  := do
  let (r, r1) ← seed_engine.run.Run.finish self.run reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (m, _) ←
      batch.Batch.made { self with run := r1 } share.record.profile.inner val
    ok (core.result.Result.Ok m)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      batch.Made (core.convert.FromSame seed_engine.Abort) residual

end outside_tables
