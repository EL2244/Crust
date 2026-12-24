-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Share
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::decode::on_base]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.on_base
  (base : Slice Std.U32) (rows : Slice (alloc.vec.Vec Std.U32)) (x : Std.U32)
  (row : Slice Std.U32) :
  Result Bool
  := do
  let v ← share.lagrange base x
  let s := alloc.vec.Vec.deref v
  let i := Slice.len row
  let v1 ← share.blend rows s 0#usize i
  let s1 := alloc.vec.Vec.deref v1
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU32 s1 row

/-- [range_keys::decode::unnamed]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.unnamed_loop.body
  (points : Slice Std.U32) (named : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some j =>
    let i ← Slice.index_usize points j
    let i1 ← lift (UScalar.cast .U8 i)
    let o1 ← nilas.list.place_of named i1
    let b := core.option.Option.is_none o1
    if b
    then let places1 ← alloc.vec.Vec.push places j
         ok (cont (iter1, places1))
    else ok (cont (iter1, places))

/-- [range_keys::decode::unnamed]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.unnamed_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (named : Slice Std.U8) (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1) => decode.unnamed_loop.body points named iter1
      places1)
    (iter, places)

/-- [range_keys::decode::unnamed]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.unnamed
  (points : Slice Std.U32) (named : Slice Std.U8) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len points
  decode.unnamed_loop { start := 0#usize, «end» := i } points named
    (alloc.vec.Vec.new Std.Usize)

/-- [range_keys::decode::picked_rows]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.picked_rows_loop.body
  (rows : Slice (alloc.vec.Vec Std.U32)) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize places k
    let v ← Slice.index_usize rows i
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [range_keys::decode::picked_rows]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.picked_rows_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U32)) (places : Slice Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => decode.picked_rows_loop.body rows places iter1 out1)
    (iter, out)

/-- [range_keys::decode::picked_rows]:
    Source: 'range-keys/src/decode.rs' -/
@[reducible]
def _root_.range_keys.decode.picked_rows
  (rows : Slice (alloc.vec.Vec Std.U32)) (places : Slice Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  decode.picked_rows_loop { start := 0#usize, «end» := count } rows places
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))

/-- [range_keys::decode::picked]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.picked_loop.body
  (values : Slice Std.U32) (places : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize places k
    let i1 ← Slice.index_usize values i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [range_keys::decode::picked]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.picked_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (places : Slice Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => decode.picked_loop.body values places iter1 out1)
    (iter, out)

/-- [range_keys::decode::picked]:
    Source: 'range-keys/src/decode.rs' -/
@[reducible]
def _root_.range_keys.decode.picked
  (values : Slice Std.U32) (places : Slice Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  decode.picked_loop { start := 0#usize, «end» := count } values places
    (alloc.vec.Vec.new Std.U32)

/-- [range_keys::decode::exact]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.exact_loop.body
  (points : Slice Std.U32) (rows : Slice (alloc.vec.Vec Std.U32))
  (kept : alloc.vec.Vec Std.Usize) (base : alloc.vec.Vec Std.U32)
  (first : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        kept k
    let s := alloc.vec.Vec.deref base
    let s1 := alloc.vec.Vec.deref first
    let i ← Slice.index_usize points j
    let v ← Slice.index_usize rows j
    let s2 := alloc.vec.Vec.deref v
    let b ← decode.on_base s s1 i s2
    if b
    then ok (cont (iter1, good))
    else ok (cont (iter1, false))

/-- [range_keys::decode::exact]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.exact_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (rows : Slice (alloc.vec.Vec Std.U32)) (kept : alloc.vec.Vec Std.Usize)
  (base : alloc.vec.Vec Std.U32)
  (first : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => decode.exact_loop.body points rows kept base first
      iter1 good1)
    (iter, good)

/-- [range_keys::decode::exact]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.exact
  (points : Slice Std.U32) (rows : Slice (alloc.vec.Vec Std.U32))
  (f : Std.Usize) (named : Slice Std.U8) (values : Slice Std.U32) :
  Result Bool
  := do
  let kept ← decode.unnamed points named
  let i := alloc.vec.Vec.len kept
  let i1 ← 2#usize * f
  let i2 ← i1 + 1#usize
  if i < i2
  then ok false
  else
    let s := alloc.vec.Vec.deref kept
    let i3 ← f + 1#usize
    let base ← decode.picked points s i3
    let s1 := alloc.vec.Vec.deref kept
    let i4 ← f + 1#usize
    let first ← decode.picked_rows rows s1 i4
    let s2 := alloc.vec.Vec.deref base
    let s3 := alloc.vec.Vec.deref first
    let good ← decode.on_base s2 s3 0#u32 values
    let i5 ← f + 1#usize
    let i6 := alloc.vec.Vec.len kept
    decode.exact_loop { start := i5, «end» := i6 } points rows kept base first
      good

/-- [range_keys::decode::left_out]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.left_out_loop0.body
  (kept : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (marks : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done marks)
  | some k =>
    let i ← Slice.index_usize kept k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
        marks i
    let marks1 := index_mut_back true
    ok (cont (iter1, marks1))

/-- [range_keys::decode::left_out]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.left_out_loop0
  (iter : core.ops.range.Range Std.Usize) (kept : Slice Std.Usize)
  (marks : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, marks1) => decode.left_out_loop0.body kept iter1 marks1)
    (iter, marks)

/-- [range_keys::decode::left_out]: loop body 1:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.left_out_loop1.body
  (points : Slice Std.U32) (marks : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) marks j
    if b
    then ok (cont (iter1, out))
    else
      let i ← Slice.index_usize points j
      let i1 ← lift (UScalar.cast .U8 i)
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))

/-- [range_keys::decode::left_out]: loop 1:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.left_out_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (marks : alloc.vec.Vec Bool) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => decode.left_out_loop1.body points marks iter1 out1)
    (iter, out)

/-- [range_keys::decode::left_out]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.left_out
  (points : Slice Std.U32) (kept : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len points
  let marks ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := Slice.len kept
  let marks1 ←
    decode.left_out_loop0 { start := 0#usize, «end» := i1 } kept marks
  let i2 := Slice.len points
  decode.left_out_loop1 { start := 0#usize, «end» := i2 } points marks1
    (alloc.vec.Vec.new Std.U8)

/-- [range_keys::decode::evaluate]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.evaluate_loop.body
  (p : Slice Std.U32) (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (y : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some k =>
    let i ← mldsa.ring.mul y x
    let i1 := Slice.len p
    let i2 ← i1 - 1#usize
    let i3 ← i2 - k
    let i4 ← Slice.index_usize p i3
    let y1 ← mldsa.ring.add i i4
    ok (cont (iter1, y1))

/-- [range_keys::decode::evaluate]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.evaluate_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U32) (x : Std.U32)
  (y : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, y1) => decode.evaluate_loop.body p x iter1 y1)
    (iter, y)

/-- [range_keys::decode::evaluate]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.evaluate (p : Slice Std.U32) (x : Std.U32) : Result Std.U32 := do
  let i := Slice.len p
  decode.evaluate_loop { start := 0#usize, «end» := i } p x 0#u32

/-- [range_keys::decode::off_roots]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.off_roots_loop.body
  (p : Slice Std.U32) (x : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some j =>
    let i ← Slice.index_usize x j
    let i1 ← decode.evaluate p i
    if i1 != 0#u32
    then let places1 ← alloc.vec.Vec.push places j
         ok (cont (iter1, places1))
    else ok (cont (iter1, places))

/-- [range_keys::decode::off_roots]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.off_roots_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U32)
  (x : Slice Std.U32) (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1) => decode.off_roots_loop.body p x iter1 places1)
    (iter, places)

/-- [range_keys::decode::off_roots]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.off_roots
  (p : Slice Std.U32) (x : Slice Std.U32) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len x
  decode.off_roots_loop { start := 0#usize, «end» := i } p x (alloc.vec.Vec.new
    Std.Usize)

/-- [range_keys::decode::on_curve]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.on_curve_loop.body
  (x : Slice Std.U32) (y : Slice Std.U32) (base : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (found : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    let s := alloc.vec.Vec.deref base
    let i ← Slice.index_usize x j
    let v ← share.lagrange s i
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref values
    let i1 ← share.inner s1 s2
    let i2 ← Slice.index_usize y j
    if i1 = i2
    then let found1 ← alloc.vec.Vec.push found j
         ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [range_keys::decode::on_curve]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.on_curve_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (y : Slice Std.U32) (base : alloc.vec.Vec Std.U32)
  (values : alloc.vec.Vec Std.U32) (found : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, found1) => decode.on_curve_loop.body x y base values iter1
      found1)
    (iter, found)

/-- [range_keys::decode::on_curve]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.on_curve
  (x : Slice Std.U32) (y : Slice Std.U32) (f : Std.Usize)
  (through : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← f + 1#usize
  let base ← decode.picked x through i
  let i1 ← f + 1#usize
  let values ← decode.picked y through i1
  let i2 := Slice.len x
  decode.on_curve_loop { start := 0#usize, «end» := i2 } x y base values
    (alloc.vec.Vec.new Std.Usize)

/-- [range_keys::decode::equation]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.equation_loop0.body
  (x : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) row k
    let power ← mldsa.ring.mul i x
    let row1 ← alloc.vec.Vec.push row power
    ok (cont (iter1, row1))

/-- [range_keys::decode::equation]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.equation_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Std.U32)
  (row : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, row1) => decode.equation_loop0.body x iter1 row1)
    (iter, row)

/-- [range_keys::decode::equation]: loop body 1:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.equation_loop1.body
  (y : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) row k
    let i1 ← mldsa.ring.mul y i
    let term ← mldsa.ring.sub 0#u32 i1
    let row1 ← alloc.vec.Vec.push row term
    ok (cont (iter1, row1))

/-- [range_keys::decode::equation]: loop 1:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.equation_loop1
  (iter : core.ops.range.Range Std.Usize) (y : Std.U32)
  (row : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, row1) => decode.equation_loop1.body y iter1 row1)
    (iter, row)

/-- [range_keys::decode::equation]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.equation
  (x : Std.U32) (y : Std.U32) (f : Std.Usize) (e : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let row ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) 1#u32
  let i ← e + f
  let row1 ← decode.equation_loop0 { start := 0#usize, «end» := i } x row
  let row2 ← decode.equation_loop1 { start := 0#usize, «end» := e } y row1
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) row2 e
  let last ← mldsa.ring.mul y i1
  alloc.vec.Vec.push row2 last

/-- [range_keys::decode::cleared]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.cleared_loop.body
  (row : Slice Std.U32) (pivot : Slice Std.U32) (column : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize row k
    let i1 ← Slice.index_usize row column
    let i2 ← Slice.index_usize pivot k
    let i3 ← mldsa.ring.mul i1 i2
    let i4 ← mldsa.ring.sub i i3
    let out1 ← alloc.vec.Vec.push out i4
    ok (cont (iter1, out1))

/-- [range_keys::decode::cleared]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.cleared_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (pivot : Slice Std.U32) (column : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => decode.cleared_loop.body row pivot column iter1 out1)
    (iter, out)

/-- [range_keys::decode::cleared]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.cleared
  (row : Slice Std.U32) (pivot : Slice Std.U32) (column : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len row
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len row
  decode.cleared_loop { start := 0#usize, «end» := i1 } row pivot column out

/-- [range_keys::decode::scaled]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.scaled_loop.body
  (row : Slice Std.U32) (scale : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize row k
    let i1 ← mldsa.ring.mul i scale
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [range_keys::decode::scaled]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.scaled_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (scale : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => decode.scaled_loop.body row scale iter1 out1)
    (iter, out)

/-- [range_keys::decode::scaled]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.scaled
  (row : Slice Std.U32) (scale : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len row
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len row
  decode.scaled_loop { start := 0#usize, «end» := i1 } row scale out

/-- [range_keys::decode::eliminate]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.eliminate_loop.body
  (column : Std.Usize) (pivot : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U32))) (Slice (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some r =>
    let v ← Slice.index_usize rows r
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref pivot
    let v1 ← decode.cleared s s1 column
    let (v2, index_mut_back) ← Slice.index_mut_usize rows r
    let rows1 := index_mut_back v2
    let s2 ← Slice.update rows1 r v1
    ok (cont (iter1, s2))

/-- [range_keys::decode::eliminate]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.eliminate_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U32)) (column : Std.Usize)
  (pivot : alloc.vec.Vec Std.U32) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, rows1) => decode.eliminate_loop.body column pivot iter1 rows1)
    (iter, rows)

/-- [range_keys::decode::eliminate]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.eliminate
  (rows : Slice (alloc.vec.Vec Std.U32)) (top : Std.Usize) (found : Std.Usize)
  (column : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U32))
  := do
  let v ← Slice.index_usize rows found
  let s := alloc.vec.Vec.deref v
  let v1 ← Slice.index_usize rows found
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
      column
  let i1 ← share.inverse i
  let pivot ← decode.scaled s i1
  let v2 ← Slice.index_usize rows top
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v2
  let (v4, index_mut_back) ← Slice.index_mut_usize rows found
  let rows1 := index_mut_back v4
  let rows2 ← Slice.update rows1 found v3
  let i2 := Slice.len rows2
  let rows3 ←
    decode.eliminate_loop { start := 0#usize, «end» := i2 } rows2 column pivot
  let (v5, index_mut_back1) ← Slice.index_mut_usize rows3 top
  let rows4 := index_mut_back1 v5
  Slice.update rows4 top pivot

/-- [range_keys::decode::pivot_row]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.pivot_row_loop.body
  (rows : Slice (alloc.vec.Vec Std.U32)) (column : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some r =>
    let i := Slice.len rows
    if found = i
    then
      let v ← Slice.index_usize rows r
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
          column
      if i1 != 0#u32
      then ok (cont (iter1, r))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [range_keys::decode::pivot_row]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.pivot_row_loop
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U32)) (column : Std.Usize)
  (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => decode.pivot_row_loop.body rows column iter1
      found1)
    (iter, found)

/-- [range_keys::decode::pivot_row]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.pivot_row
  (rows : Slice (alloc.vec.Vec Std.U32)) (top : Std.Usize) (column : Std.Usize)
  :
  Result Std.Usize
  := do
  let found := Slice.len rows
  let i := Slice.len rows
  decode.pivot_row_loop { start := top, «end» := i } rows column found

/-- [range_keys::decode::solve]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.solve_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (pivots : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, pivots))
  | some column =>
    let s := alloc.vec.Vec.deref rows
    let i := alloc.vec.Vec.len pivots
    let found ← decode.pivot_row s i column
    let i1 := alloc.vec.Vec.len rows
    if found < i1
    then
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
      let i2 := alloc.vec.Vec.len pivots
      let s2 ← decode.eliminate s1 i2 found column
      let pivots1 ← alloc.vec.Vec.push pivots column
      let rows1 := deref_mut_back s2
      ok (cont (iter1, rows1, pivots1))
    else ok (cont (iter1, rows, pivots))

/-- [range_keys::decode::solve]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.solve_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (pivots : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, rows1, pivots1) => decode.solve_loop0.body iter1 rows1
      pivots1)
    (iter, rows, pivots)

/-- [range_keys::decode::solve]: loop body 1:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.solve_loop1.body
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (unknowns : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (solution : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done solution)
  | some r =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) rows r
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        unknowns
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        pivots r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        solution i1
    let solution1 := index_mut_back i
    ok (cont (iter1, solution1))

/-- [range_keys::decode::solve]: loop 1:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.solve_loop1
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (unknowns : Std.Usize)
  (pivots : alloc.vec.Vec Std.Usize) (solution : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, solution1) => decode.solve_loop1.body rows unknowns pivots
      iter1 solution1)
    (iter, solution)

/-- [range_keys::decode::solve]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.solve
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (unknowns : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let (rows1, pivots) ←
    decode.solve_loop0 { start := 0#usize, «end» := unknowns } rows
      (alloc.vec.Vec.new Std.Usize)
  let solution ← alloc.vec.from_elem core.clone.CloneU32 0#u32 unknowns
  let i := alloc.vec.Vec.len pivots
  decode.solve_loop1 { start := 0#usize, «end» := i } rows1 unknowns pivots
    solution

/-- [range_keys::decode::locator]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.locator_loop.body
  (x : Slice Std.U32) (y : Slice Std.U32) (f : Std.Usize) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let i ← Slice.index_usize x j
    let i1 ← Slice.index_usize y j
    let v ← decode.equation i i1 f e
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, rows1))

/-- [range_keys::decode::locator]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.locator_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (y : Slice Std.U32) (f : Std.Usize) (e : Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, rows1) => decode.locator_loop.body x y f e iter1 rows1)
    (iter, rows)

/-- [range_keys::decode::locator]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.locator
  (x : Slice Std.U32) (y : Slice Std.U32) (f : Std.Usize) (e : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len x
  let rows ←
    decode.locator_loop { start := 0#usize, «end» := i } x y f e
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
  let i1 ← 2#usize * e
  let i2 ← i1 + f
  let i3 ← i2 + 1#usize
  let v ← decode.solve rows i3
  let i4 ← e + f
  let i5 ← i4 + 1#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) v { start := i5 }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  alloc.vec.Vec.push out 1#u32

/-- [range_keys::decode::agreeing]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.agreeing
  (x : Slice Std.U32) (y : Slice Std.U32) (f : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let i := Slice.len x
  let i1 ← 2#usize * f
  let i2 ← i1 + 1#usize
  if i < i2
  then ok none
  else
    let i3 := Slice.len x
    let v ← share.every i3
    let s := alloc.vec.Vec.deref v
    let found ← decode.on_curve x y f s
    let i4 := alloc.vec.Vec.len found
    let i5 ← 2#usize * f
    let i6 ← i5 + 1#usize
    let found1 ←
      if i4 < i6
      then
        do
        let i7 := Slice.len x
        let i8 ← i7 - f
        let i9 ← i8 - 1#usize
        let i10 ← i9 / 2#usize
        let v1 ← decode.locator x y f i10
        let s1 := alloc.vec.Vec.deref v1
        let v2 ← decode.off_roots s1 x
        let s2 := alloc.vec.Vec.deref v2
        decode.on_curve x y f s2
      else ok found
    let i7 := alloc.vec.Vec.len found1
    let i8 ← 2#usize * f
    if i7 > i8
    then ok (some found1)
    else ok none

/-- [range_keys::decode::fold]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.fold_loop.body
  (row : Slice Std.U32) (weights : Slice Std.U32) (total : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow (Std.U32 × Std.Usize) Std.U32)
  := do
  let i := Slice.len row
  if «at» < i
  then
    let i1 := Slice.len row
    let i2 ← i1 - «at»
    let «end» ←
      if i2 > 1024#usize
      then «at» + 1024#usize
      else ok (Slice.len row)
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) row { start := «at», «end» }
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) weights { start := «at», «end» }
    let i3 ← share.inner s s1
    let total1 ← mldsa.ring.add total i3
    ok (cont (total1, «end»))
  else ok (done total)

/-- [range_keys::decode::fold]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.fold_loop
  (row : Slice Std.U32) (weights : Slice Std.U32) (total : Std.U32)
  («at» : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (total1, at1) => decode.fold_loop.body row weights total1 at1)
    (total, «at»)

/-- [range_keys::decode::fold]:
    Source: 'range-keys/src/decode.rs' -/
@[reducible]
def _root_.range_keys.decode.fold
  (row : Slice Std.U32) (weights : Slice Std.U32) : Result Std.U32 := do
  decode.fold_loop row weights 0#u32 0#usize

/-- [range_keys::decode::sift]: loop body 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.sift_loop0.body
  (rows : Slice (alloc.vec.Vec Std.U32)) (weights : Slice Std.U32)
  (listed : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let i ← Slice.index_usize listed k
    let v ← Slice.index_usize rows i
    let s := alloc.vec.Vec.deref v
    let i1 ← decode.fold s weights
    let sums1 ← alloc.vec.Vec.push sums i1
    ok (cont (iter1, sums1))

/-- [range_keys::decode::sift]: loop 0:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.sift_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : Slice (alloc.vec.Vec Std.U32)) (weights : Slice Std.U32)
  (listed : Slice Std.Usize) (sums : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, sums1) => decode.sift_loop0.body rows weights listed iter1
      sums1)
    (iter, sums)

/-- [range_keys::decode::sift]: loop body 1:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop_body]
def _root_.range_keys.decode.sift_loop1.body
  (listed : Slice Std.Usize) (found : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (kept : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        found k
    let i1 ← Slice.index_usize listed i
    let kept1 ← alloc.vec.Vec.push kept i1
    ok (cont (iter1, kept1))

/-- [range_keys::decode::sift]: loop 1:
    Source: 'range-keys/src/decode.rs' -/
@[rust_loop]
def _root_.range_keys.decode.sift_loop1
  (iter : core.ops.range.Range Std.Usize) (listed : Slice Std.Usize)
  (found : alloc.vec.Vec Std.Usize) (kept : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, kept1) => decode.sift_loop1.body listed found iter1 kept1)
    (iter, kept)

/-- [range_keys::decode::sift]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.sift
  (points : Slice Std.U32) (rows : Slice (alloc.vec.Vec Std.U32))
  (f : Std.Usize) (weights : Slice Std.U32) (listed : Slice Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let i := Slice.len listed
  let sums ←
    decode.sift_loop0 { start := 0#usize, «end» := i } rows weights listed
      (alloc.vec.Vec.new Std.U32)
  let i1 := Slice.len listed
  let v ← decode.picked points listed i1
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref sums
  let o ← decode.agreeing s s1 f
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := alloc.vec.Vec.len val
    let kept ←
      decode.sift_loop1 { start := 0#usize, «end» := i2 } listed val
        (alloc.vec.Vec.new Std.Usize)
    ok (some kept)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.Usize) residual

/-- [range_keys::decode::at_zero]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.at_zero
  (points : Slice Std.U32) (rows : Slice (alloc.vec.Vec Std.U32))
  (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) points { «end» := count }
  let v ← share.lagrange s 0#u32
  let s1 := alloc.vec.Vec.deref v
  let v1 ← Slice.index_usize rows 0#usize
  let i := alloc.vec.Vec.len v1
  share.blend rows s1 0#usize i

/-- [range_keys::decode::robust]:
    Source: 'range-keys/src/decode.rs' -/
def _root_.range_keys.decode.robust
  (points : Slice Std.U32) (rows : Slice (alloc.vec.Vec Std.U32))
  (f : Std.Usize) (weights : Slice Std.U32) :
  Result (Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len weights
  let len ← i / 2#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) weights { «end» := len }
  let i1 := Slice.len points
  let v ← share.every i1
  let s1 := alloc.vec.Vec.deref v
  let o ← decode.sift points rows f s s1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) weights
        { start := len }
    let s3 := alloc.vec.Vec.deref val
    let o1 ← decode.sift points rows f s2 s3
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s4 := alloc.vec.Vec.deref val1
      let i2 ← f + 1#usize
      let v1 ← decode.picked points s4 i2
      let s5 := alloc.vec.Vec.deref v1
      let s6 := alloc.vec.Vec.deref val1
      let i3 ← f + 1#usize
      let v2 ← decode.picked_rows rows s6 i3
      let s7 := alloc.vec.Vec.deref v2
      let i4 ← f + 1#usize
      let values ← decode.at_zero s5 s7 i4
      let s8 := alloc.vec.Vec.deref val1
      let v3 ← decode.left_out points s8
      ok (some (values, v3))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8)) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8)) residual

end range_keys
