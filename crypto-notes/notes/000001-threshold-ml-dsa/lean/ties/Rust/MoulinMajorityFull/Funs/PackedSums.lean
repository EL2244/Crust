-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedSums
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::dealings]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.dealings
  (self : packed.sums.Layout) : Result Std.Usize := do
  if self.width = 0#usize
  then ok 0#usize
  else core.num.Usize.div_ceil self.count self.width

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::turns]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.turns
  (self : packed.sums.Layout) (g0 : Std.Usize) : Result Std.Usize := do
  let r := alloc.vec.Vec.len self.parties
  let dealings ← packed.sums.Layout.dealings self
  if g0 >= dealings
  then ok 0#usize
  else let i ← dealings - g0
       core.num.Usize.div_ceil i r

/-- [moulin_majority_full::packed::sums::open_count]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.open_count
  (parties : Slice Std.U8) (degree : Std.Usize) : Result Std.Usize := do
  let i := Slice.len parties
  let i1 ← degree + 1#usize
  if i > i1
  then let i2 := Slice.len parties
       let i3 ← i2 - degree
       i3 - 1#usize
  else ok 0#usize

/-- [moulin_majority_full::packed::sums::opened]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.opened_loop.body
  (parties : Slice Std.U8) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← g + j
    let i1 := Slice.len parties
    let i2 ← i % i1
    let i3 ← Slice.index_usize parties i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::sums::opened]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.opened_loop
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (g : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => packed.sums.opened_loop.body parties g iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::sums::opened]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.opened
  (parties : Slice Std.U8) (degree : Std.Usize) (g : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let count ← packed.sums.open_count parties degree
  let out := alloc.vec.Vec.with_capacity Std.U8 count
  packed.sums.opened_loop { start := 0#usize, «end» := count } parties g out

/-- [moulin_majority_full::packed::sums::has]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.has_loop.body
  (list : Slice Std.U8) (party : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let i ← Slice.index_usize list k
    if i = party
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [moulin_majority_full::packed::sums::has]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.has_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U8)
  (party : Std.U8) (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => packed.sums.has_loop.body list party iter1 found1)
    (iter, found)

/-- [moulin_majority_full::packed::sums::has]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.has (list : Slice Std.U8) (party : Std.U8) : Result Bool := do
  let i := Slice.len list
  packed.sums.has_loop { start := 0#usize, «end» := i } list party false

/-- [moulin_majority_full::packed::sums::told]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.told_loop0.body
  (dealer : Std.U8) (open1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) open1
        k
    if i != dealer
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          open1 k
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [moulin_majority_full::packed::sums::told]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.told_loop0
  (iter : core.ops.range.Range Std.Usize) (dealer : Std.U8)
  (open1 : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => packed.sums.told_loop0.body dealer open1 iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::sums::told]: loop body 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.told_loop1.body
  (open1 : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) open1
        k
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::sums::told]: loop 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.told_loop1
  (iter : core.ops.range.Range Std.Usize) (open1 : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => packed.sums.told_loop1.body open1 iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::sums::told]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.told
  (parties : Slice Std.U8) (degree : Std.Usize) (dealer : Std.U8)
  (g : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let open1 ← packed.sums.opened parties degree g
  let b ← packed.sums.has parties dealer
  if b
  then
    let i := alloc.vec.Vec.len open1
    let out := alloc.vec.Vec.with_capacity Std.U8 i
    let s := alloc.vec.Vec.deref open1
    let b1 ← packed.sums.has s dealer
    if b1
    then
      let i1 := alloc.vec.Vec.len open1
      packed.sums.told_loop0 { start := 0#usize, «end» := i1 } dealer open1 out
    else
      let i1 := alloc.vec.Vec.len open1
      packed.sums.told_loop1 { start := 1#usize, «end» := i1 } open1 out
  else ok open1

/-- [moulin_majority_full::packed::sums::place]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.place_loop.body
  (list : Slice Std.U8) (party : Std.U8)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some k =>
    let i ← Slice.index_usize list k
    if i = party
    then ok (cont (iter1, k))
    else ok (cont (iter1, «at»))

/-- [moulin_majority_full::packed::sums::place]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.place_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.U8)
  (party : Std.U8) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => packed.sums.place_loop.body list party iter1 at1)
    (iter, «at»)

/-- [moulin_majority_full::packed::sums::place]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.place
  (list : Slice Std.U8) (party : Std.U8) : Result Std.Usize := do
  let «at» := Slice.len list
  let i := Slice.len list
  packed.sums.place_loop { start := 0#usize, «end» := i } list party «at»

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop body 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop0_loop0_loop0.body
  (parties : Slice Std.U8) (d : Std.Usize) (r : Std.Usize) (g0 : Std.Usize)
  (i : Std.Usize) (tells : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some t =>
    let i1 ← d * g0
    let i2 ← i1 + i
    let i3 ← i2 * r
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) tells
        t
    let i5 ← packed.sums.place parties i4
    let i6 ← i3 + i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i6
    let v1 := index_mut_back true
    ok (cont (iter1, v1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (d : Std.Usize) (r : Std.Usize) (v : alloc.vec.Vec Bool) (g0 : Std.Usize)
  (i : Std.Usize) (tells : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, v1) => packed.sums.Layout.new_loop0_loop0_loop0.body parties d
      r g0 i tells iter1 v1)
    (iter, v)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop body 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop0_loop0.body
  (dealers : Slice Std.U8) (parties : Slice Std.U8) (degree : Std.Usize)
  (d : Std.Usize) (r : Std.Usize) (g0 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Slice.index_usize dealers i
    let tells ← packed.sums.told parties degree i1 g0
    let i2 := alloc.vec.Vec.len tells
    let v1 ←
      packed.sums.Layout.new_loop0_loop0_loop0
        { start := 0#usize, «end» := i2 } parties d r v g0 i tells
    ok (cont (iter1, v1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (dealers : Slice Std.U8)
  (parties : Slice Std.U8) (degree : Std.Usize) (d : Std.Usize) (r : Std.Usize)
  (v : alloc.vec.Vec Bool) (g0 : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, v1) => packed.sums.Layout.new_loop0_loop0.body dealers parties
      degree d r g0 iter1 v1)
    (iter, v)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop0.body
  (dealers : Slice Std.U8) (parties : Slice Std.U8) (degree : Std.Usize)
  (d : Std.Usize) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some g0 =>
    let v1 ←
      packed.sums.Layout.new_loop0_loop0 { start := 0#usize, «end» := d }
        dealers parties degree d r v g0
    ok (cont (iter1, v1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop0
  (iter : core.ops.range.Range Std.Usize) (dealers : Slice Std.U8)
  (parties : Slice Std.U8) (degree : Std.Usize) (d : Std.Usize) (r : Std.Usize)
  (v : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, v1) => packed.sums.Layout.new_loop0.body dealers parties
      degree d r iter1 v1)
    (iter, v)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop body 5:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop1_loop0_loop0.body
  (degree : Std.Usize) (width : Std.Usize) (count : Std.Usize) (d : Std.Usize)
  (r : Std.Usize) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec Std.Usize) (i : Std.Usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (total : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some g0 =>
    let i1 ← d * g0
    let i2 ← i1 + i
    let i3 ← i2 * r
    let i4 ← i3 + j
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v2 i4
    if b
    then
      let i5 ←
        packed.sums.Layout.turns
          {
            dealers := v,
            parties := v1,
            degree,
            width,
            count,
            telling := v2,
            starts := v3
          } g0
      let total1 ← total + i5
      ok (cont (iter1, total1))
    else ok (cont (iter1, total))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop 5:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (width : Std.Usize) (count : Std.Usize) (d : Std.Usize) (r : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec Std.Usize) (total : Std.Usize)
  (i : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, total1) => packed.sums.Layout.new_loop1_loop0_loop0.body
      degree width count d r v v1 v2 v3 i j iter1 total1)
    (iter, total)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop body 4:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop1_loop0.body
  (degree : Std.Usize) (width : Std.Usize) (count : Std.Usize) (d : Std.Usize)
  (r : Std.Usize) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Bool) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (total : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) ((alloc.vec.Vec Std.Usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v3, total))
  | some j =>
    let v4 ← alloc.vec.Vec.push v3 total
    let total1 ←
      packed.sums.Layout.new_loop1_loop0_loop0 { start := 0#usize, «end» := r }
        degree width count d r v v1 v2 v4 total i j
    ok (cont (iter1, v4, total1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop 4:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (width : Std.Usize) (count : Std.Usize) (d : Std.Usize) (r : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec Std.Usize) (total : Std.Usize)
  (i : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Std.Usize)
  := do
  loop
    (fun (iter1, v4, total1) => packed.sums.Layout.new_loop1_loop0.body degree
      width count d r v v1 v2 i iter1 v4 total1)
    (iter, v3, total)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop body 3:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop1.body
  (degree : Std.Usize) (width : Std.Usize) (count : Std.Usize) (d : Std.Usize)
  (r : Std.Usize) (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec Std.Usize) (total : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × Std.Usize) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v3)
  | some i =>
    let (v4, total1) ←
      packed.sums.Layout.new_loop1_loop0 { start := 0#usize, «end» := r }
        degree width count d r v v1 v2 v3 total i
    let v5 ← alloc.vec.Vec.push v4 total1
    ok (cont (iter1, v5, total1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]: loop 3:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.new_loop1
  (iter : core.ops.range.Range Std.Usize) (degree : Std.Usize)
  (width : Std.Usize) (count : Std.Usize) (d : Std.Usize) (r : Std.Usize)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec Std.Usize) (total : Std.Usize)
  :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, v4, total1) => packed.sums.Layout.new_loop1.body degree width
      count d r v v1 v2 iter1 v4 total1)
    (iter, v3, total)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::new]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.new
  (dealers : Slice Std.U8) (parties : Slice Std.U8) (degree : Std.Usize)
  (width : Std.Usize) (count : Std.Usize) :
  Result packed.sums.Layout
  := do
  let d := Slice.len dealers
  let r := Slice.len parties
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 dealers
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 parties
  let i ← r * d
  let i1 ← i * r
  let v2 ← alloc.vec.from_elem core.clone.CloneBool false i1
  let i2 ← r + 1#usize
  let i3 ← i2 * d
  let v3 := alloc.vec.Vec.with_capacity Std.Usize i3
  let v4 ←
    packed.sums.Layout.new_loop0 { start := 0#usize, «end» := r } dealers
      parties degree d r v2
  let v5 ←
    packed.sums.Layout.new_loop1 { start := 0#usize, «end» := d } degree width
      count d r v v1 v4 v3 0#usize
  ok
    {
      dealers := v,
      parties := v1,
      degree,
      width,
      count,
      telling := v4,
      starts := v5
    }

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::entries]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.entries
  (self : packed.sums.Layout) (dealer : Std.U8) : Result Std.Usize := do
  let s := alloc.vec.Vec.deref self.dealers
  let i ← packed.sums.place s dealer
  let r := alloc.vec.Vec.len self.parties
  let i1 := alloc.vec.Vec.len self.dealers
  if i = i1
  then ok 0#usize
  else
    let i2 ← r + 1#usize
    let i3 ← i2 * i
    let i4 ← i3 + r
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.starts i4
    let i6 ← r + 1#usize
    let i7 ← i6 * i
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.starts i7
    i5 - i8

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::count]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.impl.count
  (self : packed.sums.Layout) : Result Std.Usize := do
  ok self.count

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::output_weights]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.output_weights_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (i : Std.Usize)
  (points : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some i1 =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) points i1
    let v ← shamir.powers fieldScalarInst t i
    let table1 ← alloc.vec.Vec.push table v
    ok (cont (iter1, table1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::output_weights]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.output_weights_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (points : alloc.vec.Vec F) (table : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, table1) => packed.sums.Layout.output_weights_loop0.body
      fieldScalarInst i points iter1 table1)
    (iter, table)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::output_weights]: loop body 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.output_weights_loop1_loop0.body
  {F : Type} (table : alloc.vec.Vec (alloc.vec.Vec F)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        F)) table i
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v r
    let row1 ← alloc.vec.Vec.push row t
    ok (cont (iter1, row1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::output_weights]: loop 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.output_weights_loop1_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize)
  (table : alloc.vec.Vec (alloc.vec.Vec F)) (r : Std.Usize)
  (row : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1) => packed.sums.Layout.output_weights_loop1_loop0.body
      table r iter1 row1)
    (iter, row)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::output_weights]: loop body 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.output_weights_loop1.body
  {F : Type} (points : alloc.vec.Vec F)
  (table : alloc.vec.Vec (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some r =>
    let i := alloc.vec.Vec.len points
    let row := alloc.vec.Vec.with_capacity F i
    let i1 := alloc.vec.Vec.len points
    let row1 ←
      packed.sums.Layout.output_weights_loop1_loop0
        { start := 0#usize, «end» := i1 } table r row
    let weights1 ← alloc.vec.Vec.push weights row1
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::output_weights]: loop 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.output_weights_loop1
  {F : Type} (iter : core.ops.range.Range Std.Usize) (points : alloc.vec.Vec F)
  (table : alloc.vec.Vec (alloc.vec.Vec F))
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => packed.sums.Layout.output_weights_loop1.body
      points table iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::output_weights]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.output_weights
  {F : Type} (fieldScalarInst : field.Scalar F) (self : packed.sums.Layout) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  let s := alloc.vec.Vec.deref self.dealers
  let points ← shamir.numbers fieldScalarInst s
  let i := alloc.vec.Vec.len points
  let table := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i
  let i1 := alloc.vec.Vec.len points
  let table1 ←
    packed.sums.Layout.output_weights_loop0 fieldScalarInst
      { start := 0#usize, «end» := i1 } self.width points table
  let weights := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) self.width
  packed.sums.Layout.output_weights_loop1
    { start := 0#usize, «end» := self.width } points table1 weights

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::open_dealings]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.open_dealings_loop.body
  (r : Std.Usize) («at» : Std.Usize) (open1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← «at» + r
    let i1 ← g % r
    let i2 ← i - i1
    let i3 ← i2 % r
    if i3 < open1
    then let out1 ← alloc.vec.Vec.push out g
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::open_dealings]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.open_dealings_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize)
  (r : Std.Usize) («at» : Std.Usize) (open1 : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => packed.sums.Layout.open_dealings_loop.body r «at»
      open1 iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::open_dealings]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.open_dealings
  (self : packed.sums.Layout) (party : Std.U8) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let r := alloc.vec.Vec.len self.parties
  let s := alloc.vec.Vec.deref self.parties
  let «at» ← packed.sums.place s party
  if «at» = r
  then ok (alloc.vec.Vec.new Std.Usize)
  else
    let s1 := alloc.vec.Vec.deref self.parties
    let open1 ← packed.sums.open_count s1 self.degree
    let i ← packed.sums.Layout.dealings self
    packed.sums.Layout.open_dealings_loop { start := 0#usize, «end» := i }
      (alloc.vec.Vec.new Std.Usize) r «at» open1

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::served]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.served
  (self : packed.sums.Layout) (g : Std.Usize) : Result Std.Usize := do
  let first ← g * self.width
  if self.count <= first
  then ok 0#usize
  else
    let i ← self.count - first
    if i < self.width
    then self.count - first
    else ok self.width

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::points]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.points_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (v : alloc.vec.Vec Std.U8)
  (party : Std.U8) (own : Slice F) (streams : Slice F) (dealings : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (held : secret.Secret (alloc.vec.Vec F)) (other : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F)) × Std.Usize) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    if i1 = party
    then
      let (v1, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          fieldScalarInst.zeroizeDefaultIsZeroesInst) held
      let i2 ← dealings * i
      let i3 ← i + 1#usize
      let i4 ← dealings * i3
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice F)
          v1 { start := i2, «end» := i4 }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice F) own
          { «end» := dealings }
      let s2 ←
        core.slice.Slice.copy_from_slice fieldScalarInst.coremarkerCopyInst s
          s1
      let v2 := index_mut_back s2
      let held1 := deref_mut_back v2
      ok (cont (iter1, held1, other))
    else
      let (v1, deref_mut_back) ←
        secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
          fieldScalarInst.zeroizeDefaultIsZeroesInst) held
      let i2 ← dealings * i
      let i3 ← i + 1#usize
      let i4 ← dealings * i3
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice F)
          v1 { start := i2, «end» := i4 }
      let i5 ← dealings * other
      let i6 ← other + 1#usize
      let i7 ← dealings * i6
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice F) streams
          { start := i5, «end» := i7 }
      let s2 ←
        core.slice.Slice.copy_from_slice fieldScalarInst.coremarkerCopyInst s
          s1
      let other1 ← other + 1#usize
      let v2 := index_mut_back s2
      let held1 := deref_mut_back v2
      ok (cont (iter1, held1, other1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::points]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.points_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (party : Std.U8) (own : Slice F) (streams : Slice F) (dealings : Std.Usize)
  (held : secret.Secret (alloc.vec.Vec F)) (other : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, held1, other1) => packed.sums.Layout.points_loop0.body
      fieldScalarInst v party own streams dealings iter1 held1 other1)
    (iter, held, other)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::points]: loop body 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.points_loop1_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (i : Std.Usize)
  (sums : Slice F) (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : secret.Secret (alloc.vec.Vec F)) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F)) × Std.Usize) ((secret.Secret (alloc.vec.Vec F)) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, next))
  | some r =>
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) out
    let i1 ← i * g
    let i2 ← i1 + r
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i2
    let t1 ← Slice.index_usize sums next
    let t2 ← fieldScalarInst.coreopsarithAddInst.add t t1
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) out
    let i3 ← i * g
    let i4 ← i3 + r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) v1 i4
    let next1 ← next + 1#usize
    let v2 := index_mut_back t2
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1, next1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::points]: loop 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.points_loop1_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (sums : Slice F)
  (out : secret.Secret (alloc.vec.Vec F)) (next : Std.Usize) (g : Std.Usize) :
  Result ((secret.Secret (alloc.vec.Vec F)) × Std.Usize)
  := do
  loop
    (fun (iter1, out1, next1) => packed.sums.Layout.points_loop1_loop0.body
      fieldScalarInst i sums g iter1 out1 next1)
    (iter, out, next)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::points]: loop body 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.points_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec Std.Usize) (sums : Slice F)
  (open1 : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : secret.Secret (alloc.vec.Vec F)) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F)) × Std.Usize) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        open1 k
    let i3 ←
      packed.sums.Layout.served
        {
          dealers := v,
          parties := v1,
          degree := i,
          width := i1,
          count := i2,
          telling := v2,
          starts := v3
        } g
    let (out1, next1) ←
      packed.sums.Layout.points_loop1_loop0 fieldScalarInst
        { start := 0#usize, «end» := i3 } i1 sums out next g
    ok (cont (iter1, out1, next1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::points]: loop 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.points_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec Std.Usize) (sums : Slice F)
  (out : secret.Secret (alloc.vec.Vec F)) (open1 : alloc.vec.Vec Std.Usize)
  (next : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, out1, next1) => packed.sums.Layout.points_loop1.body
      fieldScalarInst v v1 i i1 i2 v2 v3 sums open1 iter1 out1 next1)
    (iter, out, next)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::points]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.points
  {F : Type} (fieldScalarInst : field.Scalar F) (self : packed.sums.Layout)
  (party : Std.U8) (own : Slice F) (streams : Slice F) (sums : Slice F) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let t ← fieldScalarInst.ZERO
  let v ←
    alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t
      self.count
  let out ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      fieldScalarInst.zeroizeDefaultIsZeroesInst) v
  let s := alloc.vec.Vec.deref self.parties
  let b ← packed.sums.has s party
  if b
  then
    let dealings ← packed.sums.Layout.dealings self
    let i := alloc.vec.Vec.len self.dealers
    let i1 ← dealings * i
    let t1 ← fieldScalarInst.ZERO
    let v1 ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t1 i1
    let held ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) v1
    let i2 := alloc.vec.Vec.len self.dealers
    let held1 ←
      packed.sums.Layout.points_loop0 fieldScalarInst
        { start := 0#usize, «end» := i2 } self.dealers party own streams
        dealings held 0#usize
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) held1
    let s1 := alloc.vec.Vec.deref v2
    let v3 ← packed.sums.Layout.output_weights fieldScalarInst self
    let s2 := alloc.vec.Vec.deref v3
    let (v4, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) out
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v4)
    let s4 ←
      shamir.mix fieldScalarInst s1 dealings s2 s3
        (Array.make 2#usize [ self.width, 1#usize ])
    let open1 ← packed.sums.Layout.open_dealings self party
    let i3 := alloc.vec.Vec.len open1
    let v5 := deref_mut_back1 s4
    let out1 := deref_mut_back v5
    packed.sums.Layout.points_loop1 fieldScalarInst
      { start := 0#usize, «end» := i3 } self.dealers self.parties self.degree
      self.width self.count self.telling self.starts sums out1 open1 0#usize
  else ok out

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::receives]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.receives
  (self : packed.sums.Layout) (party : Std.U8) : Result Bool := do
  let s := alloc.vec.Vec.deref self.parties
  packed.sums.has s party

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sum_count]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.sum_count_loop.body
  (self : packed.sums.Layout) (open1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (total : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        open1 k
    let i1 ← packed.sums.Layout.served self i
    let total1 ← total + i1
    ok (cont (iter1, total1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sum_count]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.sum_count_loop
  (iter : core.ops.range.Range Std.Usize) (self : packed.sums.Layout)
  (open1 : alloc.vec.Vec Std.Usize) (total : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, total1) => packed.sums.Layout.sum_count_loop.body self open1
      iter1 total1)
    (iter, total)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sum_count]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.sum_count
  (self : packed.sums.Layout) (party : Std.U8) : Result Std.Usize := do
  let open1 ← packed.sums.Layout.open_dealings self party
  let i := alloc.vec.Vec.len open1
  packed.sums.Layout.sum_count_loop { start := 0#usize, «end» := i } self open1
    0#usize

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Turn<F>}::new]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Turn.new_loop0.body
  (others : Slice Std.U8) (tells : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (fixing : alloc.vec.Vec Std.Usize)
  (fixed : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fixing, fixed))
  | some k =>
    let s := alloc.vec.Vec.deref tells
    let i ← Slice.index_usize others k
    let b ← packed.sums.has s i
    if b
    then ok (cont (iter1, fixing, fixed))
    else
      let fixing1 ← alloc.vec.Vec.push fixing k
      let i1 ← Slice.index_usize others k
      let fixed1 ← alloc.vec.Vec.push fixed i1
      ok (cont (iter1, fixing1, fixed1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Turn<F>}::new]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Turn.new_loop0
  (iter : core.ops.range.Range Std.Usize) (others : Slice Std.U8)
  (tells : alloc.vec.Vec Std.U8) (fixing : alloc.vec.Vec Std.Usize)
  (fixed : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, fixing1, fixed1) => packed.sums.Turn.new_loop0.body others
      tells iter1 fixing1 fixed1)
    (iter, fixing, fixed)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Turn<F>}::new]: loop body 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Turn.new_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (others : Slice Std.U8) (tells : alloc.vec.Vec Std.U8)
  (points : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (to_told : alloc.vec.Vec (alloc.vec.Vec F))
  (parties_at : alloc.vec.Vec Std.Usize) (told_at : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F)) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
    ((alloc.vec.Vec (alloc.vec.Vec F)) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (to_told, parties_at, told_at))
  | some t =>
    let s := alloc.vec.Vec.deref points
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) tells
        t
    let i1 ← lift (UScalar.hcast .I64 i)
    let t1 ← fieldScalarInst.small i1
    let v ← shamir.lagrange fieldScalarInst s t1
    let to_told1 ← alloc.vec.Vec.push to_told v
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) tells
        t
    let i3 ← packed.sums.place parties i2
    let parties_at1 ← alloc.vec.Vec.push parties_at i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) tells
        t
    let i5 ← packed.sums.place others i4
    let told_at1 ← alloc.vec.Vec.push told_at i5
    ok (cont (iter1, to_told1, parties_at1, told_at1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Turn<F>}::new]: loop 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Turn.new_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (parties : Slice Std.U8)
  (others : Slice Std.U8) (tells : alloc.vec.Vec Std.U8)
  (points : alloc.vec.Vec F) (to_told : alloc.vec.Vec (alloc.vec.Vec F))
  (parties_at : alloc.vec.Vec Std.Usize) (told_at : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec F)) × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, to_told1, parties_at1, told_at1) =>
      packed.sums.Turn.new_loop1.body fieldScalarInst parties others tells
      points iter1 to_told1 parties_at1 told_at1)
    (iter, to_told, parties_at, told_at)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Turn<F>}::new]: loop body 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Turn.new_loop2.body
  {F : Type} (fieldScalarInst : field.Scalar F) («at» : Slice F)
  (points : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (to_at : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done to_at)
  | some p =>
    let s := alloc.vec.Vec.deref points
    let t ← Slice.index_usize «at» p
    let v ← shamir.lagrange fieldScalarInst s t
    let to_at1 ← alloc.vec.Vec.push to_at v
    ok (cont (iter1, to_at1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Turn<F>}::new]: loop 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Turn.new_loop2
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) («at» : Slice F)
  (points : alloc.vec.Vec F) (to_at : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, to_at1) => packed.sums.Turn.new_loop2.body fieldScalarInst
      «at» points iter1 to_at1)
    (iter, to_at)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Turn<F>}::new]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Turn.new
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : Slice Std.U8)
  (others : Slice Std.U8) (degree : Std.Usize) (dealer : Std.U8)
  (g0 : Std.Usize) (own_point : F) («at» : Slice F) :
  Result (packed.sums.Turn F)
  := do
  let tells ← packed.sums.told parties degree dealer g0
  let i ← degree + 1#usize
  let fixing := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 ← degree + 1#usize
  let fixed := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len others
  let (fixing1, fixed1) ←
    packed.sums.Turn.new_loop0 { start := 0#usize, «end» := i2 } others tells
      fixing fixed
  let s := alloc.vec.Vec.deref fixed1
  let points ← shamir.numbers fieldScalarInst s
  let i3 := alloc.vec.Vec.len tells
  let to_told := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i3
  let i4 := alloc.vec.Vec.len tells
  let parties_at := alloc.vec.Vec.with_capacity Std.Usize i4
  let i5 := alloc.vec.Vec.len tells
  let told_at := alloc.vec.Vec.with_capacity Std.Usize i5
  let i6 := alloc.vec.Vec.len tells
  let (to_told1, parties_at1, told_at1) ←
    packed.sums.Turn.new_loop1 fieldScalarInst
      { start := 0#usize, «end» := i6 } parties others tells points to_told
      parties_at told_at
  let i7 := Slice.len «at»
  let to_at := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i7
  let i8 := Slice.len «at»
  let to_at1 ←
    packed.sums.Turn.new_loop2 fieldScalarInst
      { start := 0#usize, «end» := i8 } «at» points to_at
  let s1 := alloc.vec.Vec.deref points
  let v ← shamir.lagrange fieldScalarInst s1 own_point
  ok
    {
      fixing := fixing1,
      parties_at := parties_at1,
      told_at := told_at1,
      to_own := v,
      to_told := to_told1,
      to_at := to_at1
    }

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop0.body
  (v : alloc.vec.Vec Std.U8) (dealer : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (others : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done others)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v k
    if i != dealer
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v k
      let others1 ← alloc.vec.Vec.push others i1
      ok (cont (iter1, others1))
    else ok (cont (iter1, others))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (dealer : Std.U8) (others : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, others1) => packed.sums.Layout.tell_loop0.body v dealer iter1
      others1)
    (iter, others)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop body 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (v : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (dealer : Std.U8) («at» : Slice F)
  (others : alloc.vec.Vec Std.U8) (own_point : F)
  (iter : core.ops.range.Range Std.Usize)
  (turns : alloc.vec.Vec (packed.sums.Turn F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (packed.sums.Turn F))) (alloc.vec.Vec (packed.sums.Turn F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turns)
  | some g0 =>
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref others
    let t ←
      packed.sums.Turn.new fieldScalarInst s s1 i dealer g0 own_point «at»
    let turns1 ← alloc.vec.Vec.push turns t
    ok (cont (iter1, turns1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (i : Std.Usize) (dealer : Std.U8) («at» : Slice F)
  (others : alloc.vec.Vec Std.U8) (own_point : F)
  (turns : alloc.vec.Vec (packed.sums.Turn F)) :
  Result (alloc.vec.Vec (packed.sums.Turn F))
  := do
  loop
    (fun (iter1, turns1) => packed.sums.Layout.tell_loop1.body fieldScalarInst
      v i dealer «at» others own_point iter1 turns1)
    (iter, turns)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop body 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop2.body
  (v : alloc.vec.Vec Std.Usize) (r : Std.Usize) (i : Std.Usize)
  (base : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some j =>
    let i1 ← r + 1#usize
    let i2 ← i1 * i
    let i3 ← i2 + j
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i3
    let i5 ← i4 - base
    let next1 ← alloc.vec.Vec.push next i5
    ok (cont (iter1, next1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (r : Std.Usize) (i : Std.Usize) (base : Std.Usize)
  (next : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, next1) => packed.sums.Layout.tell_loop2.body v r i base iter1
      next1)
    (iter, next)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop body 4:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop3_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (streams : Slice F)
  (dealings : Std.Usize) (g : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (column : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some a =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v a
    let i1 ← dealings * i
    let i2 ← i1 + g
    let t ← Slice.index_usize streams i2
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) column
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) v1 a
    let v2 := index_mut_back t
    let column1 := deref_mut_back v2
    ok (cont (iter1, column1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop 4:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop3_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (streams : Slice F)
  (dealings : Std.Usize) (column : secret.Secret (alloc.vec.Vec F))
  (g : Std.Usize) (v : alloc.vec.Vec Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, column1) => packed.sums.Layout.tell_loop3_loop0.body
      fieldScalarInst streams dealings g v iter1 column1)
    (iter, column)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop body 5:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop3_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (streams : Slice F)
  (dealings : Std.Usize) (column : secret.Secret (alloc.vec.Vec F))
  (g : Std.Usize) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize) (entries : alloc.vec.Vec F)
  (next : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec F) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (entries, next))
  | some t =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v t
    let other ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        t
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        F)) v2 t
    let s := alloc.vec.Vec.deref v3
    let v4 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) column
    let s1 := alloc.vec.Vec.deref v4
    let t1 ← fieldScalarInst.dot s s1
    let i ← dealings * other
    let i1 ← i + g
    let t2 ← Slice.index_usize streams i1
    let t3 ← fieldScalarInst.coreopsarithSubInst.sub t1 t2
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        next party
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) entries
        i2
    let (i3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        next party
    let i4 ← i3 + 1#usize
    let next1 := index_mut_back1 i4
    let entries1 := index_mut_back t3
    ok (cont (iter1, entries1, next1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop 5:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop3_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (streams : Slice F)
  (dealings : Std.Usize) (entries : alloc.vec.Vec F)
  (next : alloc.vec.Vec Std.Usize) (column : secret.Secret (alloc.vec.Vec F))
  (g : Std.Usize) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.Usize)
  (v2 : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result ((alloc.vec.Vec F) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, entries1, next1) => packed.sums.Layout.tell_loop3_loop1.body
      fieldScalarInst streams dealings column g v v1 v2 iter1 entries1 next1)
    (iter, entries, next)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop body 6:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop3_loop2.body
  {F : Type} (fieldScalarInst : field.Scalar F) («at» : Slice F)
  (column : secret.Secret (alloc.vec.Vec F)) (g : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec F)) (iter : core.ops.range.Range Std.Usize)
  (values : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (secret.Secret
    (alloc.vec.Vec F))) (secret.Secret (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some p =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        F)) v p
    let s := alloc.vec.Vec.deref v1
    let v2 ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) column
    let s1 := alloc.vec.Vec.deref v2
    let t ← fieldScalarInst.dot s s1
    let (v3, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) values
    let i := Slice.len «at»
    let i1 ← i * g
    let i2 ← i1 + p
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) v3 i2
    let v4 := index_mut_back t
    let values1 := deref_mut_back v4
    ok (cont (iter1, values1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop 6:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop3_loop2
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) («at» : Slice F)
  (values : secret.Secret (alloc.vec.Vec F))
  (column : secret.Secret (alloc.vec.Vec F)) (g : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, values1) => packed.sums.Layout.tell_loop3_loop2.body
      fieldScalarInst «at» column g v iter1 values1)
    (iter, values)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop body 3:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop3.body
  {F : Type} (fieldScalarInst : field.Scalar F) (streams : Slice F)
  («at» : Slice F) (dealings : Std.Usize) (r : Std.Usize)
  (turns : alloc.vec.Vec (packed.sums.Turn F))
  (iter : core.ops.range.Range Std.Usize) (entries : alloc.vec.Vec F)
  (next : alloc.vec.Vec Std.Usize) (own : secret.Secret (alloc.vec.Vec F))
  (values : secret.Secret (alloc.vec.Vec F))
  (column : secret.Secret (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    (alloc.vec.Vec Std.Usize) × (secret.Secret (alloc.vec.Vec F)) ×
    (secret.Secret (alloc.vec.Vec F)) × (secret.Secret (alloc.vec.Vec F)))
    ((alloc.vec.Vec F) × (secret.Secret (alloc.vec.Vec F)) × (secret.Secret
    (alloc.vec.Vec F))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (entries, own, values))
  | some g =>
    let i ← g % r
    let turn ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (packed.sums.Turn F)) turns i
    let i1 := alloc.vec.Vec.len turn.fixing
    let column1 ←
      packed.sums.Layout.tell_loop3_loop0 fieldScalarInst
        { start := 0#usize, «end» := i1 } streams dealings column g turn.fixing
    let s := alloc.vec.Vec.deref turn.to_own
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) column1
    let s1 := alloc.vec.Vec.deref v
    let t ← fieldScalarInst.dot s s1
    let (v1, deref_mut_back) ←
      secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) own
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) v1 g
    let i2 := alloc.vec.Vec.len turn.parties_at
    let v2 := index_mut_back t
    let own1 := deref_mut_back v2
    let (entries1, next1) ←
      packed.sums.Layout.tell_loop3_loop1 fieldScalarInst
        { start := 0#usize, «end» := i2 } streams dealings entries next column1
        g turn.parties_at turn.told_at turn.to_told
    let i3 := Slice.len «at»
    let values1 ←
      packed.sums.Layout.tell_loop3_loop2 fieldScalarInst
        { start := 0#usize, «end» := i3 } «at» values column1 g turn.to_at
    ok (cont (iter1, entries1, next1, own1, values1, column1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]: loop 3:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.tell_loop3
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (streams : Slice F) («at» : Slice F)
  (dealings : Std.Usize) (r : Std.Usize)
  (turns : alloc.vec.Vec (packed.sums.Turn F)) (entries : alloc.vec.Vec F)
  (next : alloc.vec.Vec Std.Usize) (own : secret.Secret (alloc.vec.Vec F))
  (values : secret.Secret (alloc.vec.Vec F))
  (column : secret.Secret (alloc.vec.Vec F)) :
  Result ((alloc.vec.Vec F) × (secret.Secret (alloc.vec.Vec F)) ×
    (secret.Secret (alloc.vec.Vec F)))
  := do
  loop
    (fun (iter1, entries1, next1, own1, values1, column1) =>
      packed.sums.Layout.tell_loop3.body fieldScalarInst streams «at» dealings
      r turns iter1 entries1 next1 own1 values1 column1)
    (iter, entries, next, own, values, column)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::tell]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.tell
  {F : Type} (fieldScalarInst : field.Scalar F) (self : packed.sums.Layout)
  (dealer : Std.U8) (streams : Slice F) («at» : Slice F) :
  Result (packed.sums.Dealt F)
  := do
  let dealings ← packed.sums.Layout.dealings self
  let r := alloc.vec.Vec.len self.parties
  let s := alloc.vec.Vec.deref self.dealers
  let i ← packed.sums.place s dealer
  let i1 := alloc.vec.Vec.len self.dealers
  if i = i1
  then
    let s1 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new F)
    let s2 ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) (alloc.vec.Vec.new F)
    ok { own := s1, entries := (alloc.vec.Vec.new F), «at» := s2 }
  else
    let others := alloc.vec.Vec.with_capacity Std.U8 r
    let others1 ←
      packed.sums.Layout.tell_loop0 { start := 0#usize, «end» := r }
        self.parties dealer others
    let s1 := alloc.vec.Vec.deref self.parties
    let b ← packed.sums.has s1 dealer
    let own_point ←
      if b
      then
        do
        let i2 ← lift (UScalar.hcast .I64 dealer)
        fieldScalarInst.small i2
      else fieldScalarInst.ZERO
    let first ← if dealings < r
                then ok dealings
                else ok r
    let turns := alloc.vec.Vec.with_capacity (packed.sums.Turn F) first
    let turns1 ←
      packed.sums.Layout.tell_loop1 fieldScalarInst
        { start := 0#usize, «end» := first } self.parties self.degree dealer
        «at» others1 own_point turns
    let i2 ← r + 1#usize
    let i3 ← i2 * i
    let base ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.starts i3
    let i4 ← r + 1#usize
    let i5 ← i4 * i
    let i6 ← i5 + r
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        self.starts i6
    let i8 ← i7 - base
    let t ← fieldScalarInst.ZERO
    let entries ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i8
    let next := alloc.vec.Vec.with_capacity Std.Usize r
    let next1 ←
      packed.sums.Layout.tell_loop2 { start := 0#usize, «end» := r }
        self.starts r i base next
    let t1 ← fieldScalarInst.ZERO
    let v ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t1
        dealings
    let own ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) v
    let i9 := Slice.len «at»
    let i10 ← dealings * i9
    let t2 ← fieldScalarInst.ZERO
    let v1 ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t2 i10
    let values ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) v1
    let i11 ← self.degree + 1#usize
    let t3 ← fieldScalarInst.ZERO
    let v2 ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t3 i11
    let column ←
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        fieldScalarInst.zeroizeDefaultIsZeroesInst) v2
    let (entries1, own1, values1) ←
      packed.sums.Layout.tell_loop3 fieldScalarInst
        { start := 0#usize, «end» := dealings } streams «at» dealings r turns1
        entries next1 own values column
    ok { own := own1, entries := entries1, «at» := values1 }

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop0.body
  (part : Std.Usize) (parts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (mine : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mine)
  | some i =>
    let i1 ← i % parts
    if i1 = part
    then let mine1 ← alloc.vec.Vec.push mine i
         ok (cont (iter1, mine1))
    else ok (cont (iter1, mine))

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop0
  (iter : core.ops.range.Range Std.Usize) (part : Std.Usize)
  (parts : Std.Usize) (mine : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, mine1) => packed.sums.cover_sums_part_loop0.body part parts
      iter1 mine1)
    (iter, mine)

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop body 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop1_loop0.body
  {F : Type} (mine : alloc.vec.Vec Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec F)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some a =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        F)) all r
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        mine a
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v i
    let row1 ← alloc.vec.Vec.push row t
    ok (cont (iter1, row1))

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop1_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize)
  (mine : alloc.vec.Vec Std.Usize) (all : alloc.vec.Vec (alloc.vec.Vec F))
  (r : Std.Usize) (row : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, row1) => packed.sums.cover_sums_part_loop1_loop0.body mine all
      r iter1 row1)
    (iter, row)

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop body 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop1.body
  {F : Type} (mine : alloc.vec.Vec Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some r =>
    let i := alloc.vec.Vec.len mine
    let row := alloc.vec.Vec.with_capacity F i
    let i1 := alloc.vec.Vec.len mine
    let row1 ←
      packed.sums.cover_sums_part_loop1_loop0 { start := 0#usize, «end» := i1 }
        mine all r row
    let weights1 ← alloc.vec.Vec.push weights row1
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop1
  {F : Type} (iter : core.ops.range.Range Std.Usize)
  (mine : alloc.vec.Vec Std.Usize) (all : alloc.vec.Vec (alloc.vec.Vec F))
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => packed.sums.cover_sums_part_loop1.body mine all
      iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop body 5:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop2_loop0_loop0.body
  {F : Type} (slots : Std.Usize) (told_all : Slice F)
  (mine : alloc.vec.Vec Std.Usize) (dealings : Std.Usize)
  (per_dealer : Std.Usize) (s : Std.Usize) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some g =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        mine a
    let i1 ← per_dealer * i
    let i2 ← slots - 1#usize
    let i3 ← i2 * g
    let i4 ← i1 + i3
    let i5 ← i4 + s
    let i6 ← i5 - 1#usize
    let t ← Slice.index_usize told_all i6
    let i7 ← dealings * a
    let i8 ← i7 + g
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) rows i8
    let rows1 := index_mut_back t
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop 5:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop2_loop0_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (slots : Std.Usize)
  (told_all : Slice F) (mine : alloc.vec.Vec Std.Usize) (dealings : Std.Usize)
  (per_dealer : Std.Usize) (rows : alloc.vec.Vec F) (s : Std.Usize)
  (a : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rows1) => packed.sums.cover_sums_part_loop2_loop0_loop0.body
      slots told_all mine dealings per_dealer s a iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop body 4:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop2_loop0.body
  {F : Type} (slots : Std.Usize) (told_all : Slice F)
  (mine : alloc.vec.Vec Std.Usize) (dealings : Std.Usize)
  (per_dealer : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some a =>
    let rows1 ←
      packed.sums.cover_sums_part_loop2_loop0_loop0
        { start := 0#usize, «end» := dealings } slots told_all mine dealings
        per_dealer rows s a
    ok (cont (iter1, rows1))

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop 4:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop2_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (slots : Std.Usize)
  (told_all : Slice F) (mine : alloc.vec.Vec Std.Usize) (dealings : Std.Usize)
  (per_dealer : Std.Usize) (rows : alloc.vec.Vec F) (s : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, rows1) => packed.sums.cover_sums_part_loop2_loop0.body slots
      told_all mine dealings per_dealer s iter1 rows1)
    (iter, rows)

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop body 6:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop2_loop1.body
  {F : Type} (slots : Std.Usize) (summed : alloc.vec.Vec F) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) summed n
    let i ← slots * n
    let i1 ← i + s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) out i1
    let out1 := index_mut_back t
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop 6:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop2_loop1
  {F : Type} (iter : core.ops.range.Range Std.Usize) (slots : Std.Usize)
  (out : alloc.vec.Vec F) (summed : alloc.vec.Vec F) (s : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.sums.cover_sums_part_loop2_loop1.body slots
      summed s iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop body 3:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop2.body
  {F : Type} (fieldScalarInst : field.Scalar F) (width : Std.Usize)
  (count : Std.Usize) (slots : Std.Usize) (told_all : Slice F)
  (mine : alloc.vec.Vec Std.Usize) (dealings : Std.Usize)
  (per_dealer : Std.Usize) (weights : alloc.vec.Vec (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F)
  (rows : alloc.vec.Vec F) (summed : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    (alloc.vec.Vec F) × (alloc.vec.Vec F)) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i := alloc.vec.Vec.len mine
    let rows1 ←
      packed.sums.cover_sums_part_loop2_loop0 { start := 0#usize, «end» := i }
        slots told_all mine dealings per_dealer rows s
    let s1 := alloc.vec.Vec.deref rows1
    let s2 := alloc.vec.Vec.deref weights
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut summed)
    let s4 ←
      shamir.mix fieldScalarInst s1 dealings s2 s3
        (Array.make 2#usize [ width, 1#usize ])
    let summed1 := deref_mut_back s4
    let out1 ←
      packed.sums.cover_sums_part_loop2_loop1
        { start := 0#usize, «end» := count } slots out summed1 s
    ok (cont (iter1, out1, rows1, summed1))

/-- [moulin_majority_full::packed::sums::cover_sums_part]: loop 3:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.cover_sums_part_loop2
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (width : Std.Usize)
  (count : Std.Usize) (slots : Std.Usize) (told_all : Slice F)
  (mine : alloc.vec.Vec Std.Usize) (dealings : Std.Usize)
  (per_dealer : Std.Usize) (weights : alloc.vec.Vec (alloc.vec.Vec F))
  (out : alloc.vec.Vec F) (rows : alloc.vec.Vec F) (summed : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1, rows1, summed1) =>
      packed.sums.cover_sums_part_loop2.body fieldScalarInst width count slots
      told_all mine dealings per_dealer weights iter1 out1 rows1 summed1)
    (iter, out, rows, summed)

/-- [moulin_majority_full::packed::sums::cover_sums_part]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.cover_sums_part
  {F : Type} (fieldScalarInst : field.Scalar F) (dealers : Slice Std.U8)
  (width : Std.Usize) (count : Std.Usize) (slots : Std.Usize)
  (told_all : Slice F) (part : Std.Usize) (parts : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  let i := Slice.len dealers
  let mine := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len dealers
  let mine1 ←
    packed.sums.cover_sums_part_loop0 { start := 0#usize, «end» := i1 } part
      parts mine
  let i2 := Slice.len dealers
  let i3 ← i2 - 1#usize
  let layout ← packed.sums.Layout.new dealers dealers i3 width count
  let dealings ← packed.sums.Layout.dealings layout
  let i4 ← slots - 1#usize
  let per_dealer ← i4 * dealings
  let all ← packed.sums.Layout.output_weights fieldScalarInst layout
  let weights := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) width
  let weights1 ←
    packed.sums.cover_sums_part_loop1 { start := 0#usize, «end» := width }
      mine1 all weights
  let i5 ← slots * count
  let t ← fieldScalarInst.ZERO
  let out ←
    alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t i5
  let i6 := alloc.vec.Vec.len mine1
  let i7 ← dealings * i6
  let t1 ← fieldScalarInst.ZERO
  let rows ←
    alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t1 i7
  let t2 ← fieldScalarInst.ZERO
  let summed ←
    alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t2 count
  packed.sums.cover_sums_part_loop2 fieldScalarInst
    { start := 1#usize, «end» := slots } width count slots told_all mine1
    dealings per_dealer weights1 out rows summed

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sums]: loop body 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.sums_loop0.body
  (v : alloc.vec.Vec Std.Usize) (r : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (next : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some i =>
    let i1 ← r + 1#usize
    let i2 ← i1 * i
    let i3 ← i2 + j
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i3
    let next1 ← alloc.vec.Vec.push next i4
    ok (cont (iter1, next1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sums]: loop 0:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.sums_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (r : Std.Usize) (j : Std.Usize) (next : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, next1) => packed.sums.Layout.sums_loop0.body v r j iter1
      next1)
    (iter, next)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sums]: loop body 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.sums_loop1_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (v : alloc.vec.Vec Bool)
  (told_all : Slice F) (d : Std.Usize) (r : Std.Usize) (j : Std.Usize)
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (next : alloc.vec.Vec Std.Usize) (column : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec F)) ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec
    F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (next, column))
  | some i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) column
        i
    let t ← fieldScalarInst.ZERO
    let i1 ← g % r
    let i2 ← d * i1
    let i3 ← i2 + i
    let i4 ← i3 * r
    let i5 ← i4 + j
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i5
    if b
    then
      let i6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          next i
      let t1 ← Slice.index_usize told_all i6
      let column1 := index_mut_back t
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F)
          column1 i
      let (i7, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          Std.Usize) next i
      let i8 ← i7 + 1#usize
      let next1 := index_mut_back2 i8
      let column2 := index_mut_back1 t1
      ok (cont (iter1, next1, column2))
    else let column1 := index_mut_back t
         ok (cont (iter1, next, column1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sums]: loop 2:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.sums_loop1_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (told_all : Slice F) (d : Std.Usize) (r : Std.Usize) (j : Std.Usize)
  (next : alloc.vec.Vec Std.Usize) (column : alloc.vec.Vec F) (g : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, next1, column1) => packed.sums.Layout.sums_loop1_loop0.body
      fieldScalarInst v told_all d r j g iter1 next1 column1)
    (iter, next, column)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sums]: loop body 3:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.sums_loop1_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) (column : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some out_r =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        F)) weights out_r
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref column
    let t ← fieldScalarInst.dot s s1
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sums]: loop 3:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.sums_loop1_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) (column : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.sums.Layout.sums_loop1_loop1.body
      fieldScalarInst weights column iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sums]: loop body 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.sums.Layout.sums_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec Std.Usize) (told_all : Slice F)
  (d : Std.Usize) (r : Std.Usize) (j : Std.Usize)
  (open1 : alloc.vec.Vec Std.Usize) (weights : alloc.vec.Vec (alloc.vec.Vec F))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F)
  (next : alloc.vec.Vec Std.Usize) (column : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F) ×
    (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec F)) (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        open1 k
    let (next1, column1) ←
      packed.sums.Layout.sums_loop1_loop0 fieldScalarInst
        { start := 0#usize, «end» := d } v2 told_all d r j next column g
    let i3 ←
      packed.sums.Layout.served
        {
          dealers := v,
          parties := v1,
          degree := i,
          width := i1,
          count := i2,
          telling := v2,
          starts := v3
        } g
    let out1 ←
      packed.sums.Layout.sums_loop1_loop1 fieldScalarInst
        { start := 0#usize, «end» := i3 } out weights column1
    ok (cont (iter1, out1, next1, column1))

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sums]: loop 1:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.sums.Layout.sums_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec Std.Usize) (told_all : Slice F)
  (d : Std.Usize) (r : Std.Usize) (j : Std.Usize) (out : alloc.vec.Vec F)
  (open1 : alloc.vec.Vec Std.Usize) (weights : alloc.vec.Vec (alloc.vec.Vec F))
  (next : alloc.vec.Vec Std.Usize) (column : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1, next1, column1) => packed.sums.Layout.sums_loop1.body
      fieldScalarInst v v1 i i1 i2 v2 v3 told_all d r j open1 weights iter1
      out1 next1 column1)
    (iter, out, next, column)

/-- [moulin_majority_full::packed::sums::{moulin_majority_full::packed::sums::Layout}::sums]:
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
def _root_.moulin_majority_full.packed.sums.Layout.sums
  {F : Type} (fieldScalarInst : field.Scalar F) (self : packed.sums.Layout)
  (party : Std.U8) (told_all : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let d := alloc.vec.Vec.len self.dealers
  let r := alloc.vec.Vec.len self.parties
  let s := alloc.vec.Vec.deref self.parties
  let j ← packed.sums.place s party
  if j = r
  then ok (alloc.vec.Vec.new F)
  else
    let open1 ← packed.sums.Layout.open_dealings self party
    let weights ← packed.sums.Layout.output_weights fieldScalarInst self
    let next := alloc.vec.Vec.with_capacity Std.Usize d
    let next1 ←
      packed.sums.Layout.sums_loop0 { start := 0#usize, «end» := d }
        self.starts r j next
    let t ← fieldScalarInst.ZERO
    let column ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t d
    let i := alloc.vec.Vec.len open1
    packed.sums.Layout.sums_loop1 fieldScalarInst
      { start := 0#usize, «end» := i } self.dealers self.parties self.degree
      self.width self.count self.telling self.starts told_all d r j
      (alloc.vec.Vec.new F) open1 weights next1 column

end moulin_majority_full
