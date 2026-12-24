-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Seed.Types
import Rust.Seed.Ext
import Rust.Seed.Funs.Decode
import Rust.Seed.Funs.Field
import Rust.Seed.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve

variable [X : Ext]

/-- [varve::open::packed]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.packed (values : Slice Std.U16) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len values
  let i1 ← field.packed_len i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  field.pack values out

/-- [varve::open::{varve::open::Points}::add]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.Points.add
  (self : open.Points) (sender : Std.U16) (incoming : Slice Std.U8)
  (span : log.Span) :
  Result open.Points
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) incoming { start := span.from, «end» := span.to }
  let o ← field.unpack s self.len
  match o with
  | none => ok self
  | some row =>
    let v ← alloc.vec.Vec.push self.xs sender
    let v1 ← alloc.vec.Vec.push self.rows row
    ok { self with xs := v, rows := v1 }

/-- [varve::open::{varve::open::Points}::of_bodies]: loop body 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop_body]
def _root_.varve.open.Points.of_bodies_loop.body
  (posts : Slice log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (points : open.Points) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × open.Points)
    open.Points)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let p ← Slice.index_usize posts i
    let p1 ← Slice.index_usize posts i
    let points1 ← open.Points.add points p.sender incoming p1.body
    ok (cont (iter1, points1))

/-- [varve::open::{varve::open::Points}::of_bodies]: loop 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop]
def _root_.varve.open.Points.of_bodies_loop
  (iter : core.ops.range.Range Std.Usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) (points : open.Points) :
  Result open.Points
  := do
  loop
    (fun (iter1, points1) => open.Points.of_bodies_loop.body posts incoming
      iter1 points1)
    (iter, points)

/-- [varve::open::{varve::open::Points}::of_bodies]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.Points.of_bodies
  (posts : Slice log.Post) (incoming : Slice Std.U8) (len : Std.Usize) :
  Result open.Points
  := do
  let i := Slice.len posts
  open.Points.of_bodies_loop { start := 0#usize, «end» := i } posts incoming
    {
      xs := (alloc.vec.Vec.new Std.U16),
      rows := (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)),
      len
    }

/-- [varve::open::{varve::open::Points}::of_ends]: loop body 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop_body]
def _root_.varve.open.Points.of_ends_loop.body
  (posts : Slice log.Post) (incoming : Slice Std.U8) (skip : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (points : open.Points) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × open.Points)
    open.Points)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let p ← Slice.index_usize posts i
    let i1 ← p.body.to - p.body.from
    if i1 >= skip
    then
      let p1 ← Slice.index_usize posts i
      let i2 ← p.body.from + skip
      let points1 ←
        open.Points.add points p1.sender incoming { p.body with «from» := i2 }
      ok (cont (iter1, points1))
    else ok (cont (iter1, points))

/-- [varve::open::{varve::open::Points}::of_ends]: loop 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop]
def _root_.varve.open.Points.of_ends_loop
  (iter : core.ops.range.Range Std.Usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) (skip : Std.Usize) (points : open.Points) :
  Result open.Points
  := do
  loop
    (fun (iter1, points1) => open.Points.of_ends_loop.body posts incoming skip
      iter1 points1)
    (iter, points)

/-- [varve::open::{varve::open::Points}::of_ends]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.Points.of_ends
  (posts : Slice log.Post) (incoming : Slice Std.U8) (skip : Std.Usize)
  (len : Std.Usize) :
  Result open.Points
  := do
  let i := Slice.len posts
  open.Points.of_ends_loop { start := 0#usize, «end» := i } posts incoming skip
    {
      xs := (alloc.vec.Vec.new Std.U16),
      rows := (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)),
      len
    }

/-- [varve::open::{varve::open::Points}::of_parts]: loop body 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop_body]
def _root_.varve.open.Points.of_parts_loop.body
  (posts : Slice log.Post) (incoming : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (points : open.Points) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × open.Points)
    open.Points)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some i =>
    let p ← Slice.index_usize posts i
    match p.part with
    | none => ok (cont (iter1, points))
    | some part =>
      let p1 ← Slice.index_usize posts i
      let points1 ← open.Points.add points p1.sender incoming part
      ok (cont (iter1, points1))

/-- [varve::open::{varve::open::Points}::of_parts]: loop 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop]
def _root_.varve.open.Points.of_parts_loop
  (iter : core.ops.range.Range Std.Usize) (posts : Slice log.Post)
  (incoming : Slice Std.U8) (points : open.Points) :
  Result open.Points
  := do
  loop
    (fun (iter1, points1) => open.Points.of_parts_loop.body posts incoming
      iter1 points1)
    (iter, points)

/-- [varve::open::{varve::open::Points}::of_parts]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.Points.of_parts
  (posts : Slice log.Post) (incoming : Slice Std.U8) (len : Std.Usize) :
  Result open.Points
  := do
  let i := Slice.len posts
  open.Points.of_parts_loop { start := 0#usize, «end» := i } posts incoming
    {
      xs := (alloc.vec.Vec.new Std.U16),
      rows := (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)),
      len
    }

/-- [varve::open::{varve::open::Points}::open]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.Points.open
  (self : open.Points) (degree : Std.Usize) (need : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  let s := alloc.vec.Vec.deref self.xs
  let s1 := alloc.vec.Vec.deref self.rows
  let o ← decode.agree degree need s s1 self.len
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s2 := alloc.vec.Vec.deref self.xs
    let s3 := alloc.vec.Vec.deref self.rows
    let s4 := alloc.vec.Vec.deref val
    let v ← decode.value_at degree s2 s3 s4 self.len 0#u16
    ok (some v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U16) residual

/-- [varve::open::{varve::open::Points}::show]: loop body 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop_body]
def _root_.varve.open.Points.show_loop.body
  (v : alloc.vec.Vec Std.U16) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (i : Std.Usize) (f : Std.Usize) («at» : Slice Std.U16)
  (agreed : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))) (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref v1
    let s2 := alloc.vec.Vec.deref agreed
    let i2 ← Slice.index_usize «at» i1
    let v2 ← decode.value_at f s s1 s2 i i2
    let out1 ← alloc.vec.Vec.push out v2
    ok (cont (iter1, out1))

/-- [varve::open::{varve::open::Points}::show]: loop 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop]
def _root_.varve.open.Points.show_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U16)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (i : Std.Usize) (f : Std.Usize)
  («at» : Slice Std.U16) (agreed : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, out1) => open.Points.show_loop.body v v1 i f «at» agreed iter1
      out1)
    (iter, out)

/-- [varve::open::{varve::open::Points}::show]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.Points.show
  (self : open.Points) (f : Std.Usize) («at» : Slice Std.U16) :
  Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  if f >= decode.MOST
  then ok none
  else
    let i ← 2#usize * f
    let i1 ← i + 1#usize
    let s := alloc.vec.Vec.deref self.xs
    let s1 := alloc.vec.Vec.deref self.rows
    let o ← decode.agree f i1 s s1 self.len
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 := Slice.len «at»
      let out ←
        open.Points.show_loop { start := 0#usize, «end» := i2 } self.xs
          self.rows self.len f «at» val (alloc.vec.Vec.new (alloc.vec.Vec
          Std.U16))
      ok (some out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U16)) residual

/-- [varve::open::slots]: loop body 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop_body]
def _root_.varve.open.slots_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← lift (UScalar.cast .Usize field.P)
    let i1 ← i - 1#usize
    let i2 ← i1 - k
    let i3 ← lift (UScalar.cast .U16 i2)
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [varve::open::slots]: loop 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop]
def _root_.varve.open.slots_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => open.slots_loop.body iter1 out1)
    (iter, out)

/-- [varve::open::slots]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.slots (f : Std.Usize) : Result (alloc.vec.Vec Std.U16) := do
  let i ← f + 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 ← f + 1#usize
  open.slots_loop { start := 0#usize, «end» := i1 } out

/-- [varve::open::{varve::open::Points}::list]: loop body 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop_body]
def _root_.varve.open.Points.list_loop.body
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U16)) rows k
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 out s
    ok (cont (iter1, out1))

/-- [varve::open::{varve::open::Points}::list]: loop 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop]
def _root_.varve.open.Points.list_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (out : alloc.vec.Vec Std.U16)
  :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => open.Points.list_loop.body rows iter1 out1)
    (iter, out)

/-- [varve::open::{varve::open::Points}::list]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.Points.list
  (self : open.Points) (f : Std.Usize) (len : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U16))
  := do
  if decode.MOST <= f
  then ok none
  else
    let v ← open.slots f
    let s := alloc.vec.Vec.deref v
    let o ← open.Points.show self f s
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← f + 1#usize
      let i1 ← i * self.len
      let out := alloc.vec.Vec.with_capacity Std.U16 i1
      let i2 ← f + 1#usize
      let out1 ←
        open.Points.list_loop { start := 0#usize, «end» := i2 } val out
      let out2 ← alloc.vec.Vec.truncate Global out1 len
      ok (some out2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U16) residual

/-- [varve::open::columns]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.columns (f : Std.Usize) (len : Std.Usize) : Result Std.Usize := do
  let i ← f + 1#usize
  core.num.Usize.div_ceil len i

/-- [varve::open::cut]: loop body 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop_body]
def _root_.varve.open.cut_loop.body
  (list : Slice Std.U16) (k : Std.Usize) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let i ← k * width
    let i1 ← i + c
    let i2 := Slice.len list
    if i1 < i2
    then
      let i3 ← k * width
      let i4 ← i3 + c
      let i5 ← Slice.index_usize list i4
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16)
          row c
      let row1 := index_mut_back i5
      ok (cont (iter1, row1))
    else ok (cont (iter1, row))

/-- [varve::open::cut]: loop 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop]
def _root_.varve.open.cut_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U16)
  (k : Std.Usize) (width : Std.Usize) (row : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, row1) => open.cut_loop.body list k width iter1 row1)
    (iter, row)

/-- [varve::open::cut]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.cut
  (list : Slice Std.U16) (k : Std.Usize) (width : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let row ← alloc.vec.from_elem core.clone.CloneU16 0#u16 width
  open.cut_loop { start := 0#usize, «end» := width } list k width row

/-- [varve::open::spread]: loop body 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop_body]
def _root_.varve.open.spread_loop0.body
  (list : Slice Std.U16) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16))) (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let v ← open.cut list k width
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, rows1))

/-- [varve::open::spread]: loop 0:
    Source: 'varve/src/open.rs' -/
@[rust_loop]
def _root_.varve.open.spread_loop0
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U16)
  (width : Std.Usize) (rows : alloc.vec.Vec (alloc.vec.Vec Std.U16)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, rows1) => open.spread_loop0.body list width iter1 rows1)
    (iter, rows)

/-- [varve::open::spread]: loop body 1:
    Source: 'varve/src/open.rs' -/
@[rust_loop_body]
def _root_.varve.open.spread_loop1.body
  (readers : Slice Std.U16) (width : Std.Usize)
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  (xs : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some r =>
    let s := alloc.vec.Vec.deref xs
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes))) rows
    let s1 := alloc.vec.Vec.deref v
    let i ← Slice.index_usize readers r
    let values ← field.through s s1 width i
    let s2 := alloc.vec.Vec.deref values
    let i1 ← Slice.index_usize readers r
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← i2 - 1#usize
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) parts i3
    let v2 ← field.pack s2 v1
    let parts1 := index_mut_back v2
    ok (cont (iter1, parts1))

/-- [varve::open::spread]: loop 1:
    Source: 'varve/src/open.rs' -/
@[rust_loop]
def _root_.varve.open.spread_loop1
  (iter : core.ops.range.Range Std.Usize) (readers : Slice Std.U16)
  (width : Std.Usize)
  (rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U16)))
  (xs : alloc.vec.Vec Std.U16) (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => open.spread_loop1.body readers width rows xs iter1
      parts1)
    (iter, parts)

/-- [varve::open::spread]:
    Source: 'varve/src/open.rs' -/
def _root_.varve.open.spread
  (n : Std.Usize) (f : Std.Usize) (readers : Slice Std.U16)
  (list : Slice Std.U16) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len list
  let width ← open.columns f i
  let i1 ← f + 1#usize
  let rows := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U16) i1
  let i2 ← f + 1#usize
  let rows1 ←
    open.spread_loop0 { start := 0#usize, «end» := i2 } list width rows
  let rows2 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U16.Insts.ZeroizeDefaultIsZeroes))) rows1
  let xs ← open.slots f
  let parts ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) n
  let i3 := Slice.len readers
  open.spread_loop1 { start := 0#usize, «end» := i3 } readers width rows2 xs
    parts

end varve
