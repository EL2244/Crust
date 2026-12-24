-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Lot
import Rust.RangeKeys.Funs.Shape
import Rust.RangeKeys.Funs.Share
import Rust.RangeKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::deal::parcel_len]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.parcel_len
  (group : shape.Group) (shape1 : shape.Shape) (i : Std.Usize) (l : Std.Usize)
  :
  Result Std.Usize
  := do
  let b ← shape.Group.streams group i l
  if b
  then ok shape.CT_LEN
  else
    let i1 ← shape.Shape.values shape1 group
    let i2 ← wire.packed i1
    shape.CT_LEN + i2

/-- [range_keys::deal::DEAL]
    Source: 'range-keys/src/deal.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.deal.DEAL : Array Std.U8 15#usize :=
  Array.make 15#usize [
    114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 45#u8, 107#u8, 101#u8, 121#u8,
    115#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8
    ]

/-- [range_keys::deal::sealed]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.sealed
  (sid : Array Std.U8 64#usize) (i : Std.Usize) (once : Slice Std.U8)
  (header : Slice Std.U8) («seal» : Slice Std.U8) :
  Result Bool
  := do
  let i1 ← lift (UScalar.cast .U8 i)
  let digest ← label.header sid i1 header
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) «seal» { «end» := shape.ONCE_LEN }
  let a ← label.key s
  let s1 ← lift (Array.to_slice a)
  let b ← wire.equal once s1
  if b
  then
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) «seal»
        { «end» := shape.ONCE_LEN }
    let s3 ← lift (Array.to_slice deal.DEAL)
    let s4 ← lift (Array.to_slice digest)
    let s5 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) «seal»
        { start := shape.ONCE_LEN }
    nilas.ext.verify mldsa.params.Set.MlDsa87 s2 s3 s4 s5
  else ok false

/-- [range_keys::deal::item_in]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.item_in
  (group : shape.Group) (i : Std.Usize) (l : Std.Usize) (parcel : Slice Std.U8)
  (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let b ← shape.Group.streams group i l
  if b
  then ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U32))
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) parcel
        { start := shape.CT_LEN }
    wire.get_values s count

/-- [range_keys::deal::same_values]: loop body 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop_body]
def _root_.range_keys.deal.same_values_loop.body
  (a : Slice Std.U32) (b : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some k =>
    let i ← Slice.index_usize a k
    let i1 ← Slice.index_usize b k
    let i2 ← lift (i ^^^ i1)
    let differ1 ← lift (differ ||| i2)
    ok (cont (iter1, differ1))

/-- [range_keys::deal::same_values]: loop 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop]
def _root_.range_keys.deal.same_values_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) (differ : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, differ1) => deal.same_values_loop.body a b iter1 differ1)
    (iter, differ)

/-- [range_keys::deal::same_values]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.same_values
  (a : Slice Std.U32) (b : Slice Std.U32) : Result Bool := do
  let i := Slice.len a
  let differ ← deal.same_values_loop { start := 0#usize, «end» := i } a b 0#u32
  ext.open (differ = 0#u32)

/-- [range_keys::deal::claimed]: loop body 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop_body]
def _root_.range_keys.deal.claimed_loop.body
  (all : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some j =>
    let i ← shape.DEGREE_TESTS * j
    let i1 ← j + 1#usize
    let i2 ← shape.DEGREE_TESTS * i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        all { start := i, «end» := i2 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let rows1 ← alloc.vec.Vec.push rows v
    ok (cont (iter1, rows1))

/-- [range_keys::deal::claimed]: loop 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop]
def _root_.range_keys.deal.claimed_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32)
  (rows : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, rows1) => deal.claimed_loop.body all iter1 rows1)
    (iter, rows)

/-- [range_keys::deal::claimed]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.claimed
  (group : shape.Group) (i : Std.Usize) (l : Std.Usize) (header : Slice Std.U8)
  :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let i1 ← 64#usize * group.n
  let i2 ← 128#usize + i1
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) header
      { start := i2 }
  let i3 ← group.f + 1#usize
  let i4 ← shape.DEGREE_TESTS * i3
  let r ← wire.get_values s i4
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i5 ← group.f + 1#usize
    let rows ←
      deal.claimed_loop { start := 0#usize, «end» := i5 } val
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U32))
    let s1 := alloc.vec.Vec.deref rows
    let v ← shape.Group.base group i
    let s2 := alloc.vec.Vec.deref v
    let i6 ← lift (UScalar.cast .U32 l)
    let v1 ← share.lagrange s2 i6
    let s3 := alloc.vec.Vec.deref v1
    let v2 ← share.blend s1 s3 0#usize shape.DEGREE_TESTS
    ok (core.result.Result.Ok v2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual

/-- [range_keys::deal::test_weights]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.test_weights
  (group : shape.Group) (shape1 : shape.Shape) (sid : Array Std.U8 64#usize)
  (dealer : Std.U8) (front : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a ← label.core sid dealer front
  let i ← shape.Shape.lots shape1 group
  let i1 ← share.weight_count shape.DEGREE_TESTS i
  label.weights a i1

/-- [range_keys::deal::scores]: loop body 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop_body]
def _root_.range_keys.deal.scores_loop.body
  (points : Slice Std.U32) (lots : Std.Usize) (weights : Slice Std.U32)
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ← shape.LOT
    let i1 ← i * lots
    let i2 ← i1 + r
    let i3 ← Slice.index_usize points i2
    let s := alloc.vec.Vec.deref all
    let i4 ← share.score points s 0#usize weights r
    let i5 ← mldsa.ring.add i3 i4
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [range_keys::deal::scores]: loop 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop]
def _root_.range_keys.deal.scores_loop
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U32)
  (lots : Std.Usize) (weights : Slice Std.U32) (all : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => deal.scores_loop.body points lots weights all iter1
      out1)
    (iter, out)

/-- [range_keys::deal::scores]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.scores
  (points : Slice Std.U32) (lots : Std.Usize) (weights : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let all ← share.every lots
  let out := alloc.vec.Vec.with_capacity Std.U32 shape.DEGREE_TESTS
  deal.scores_loop { start := 0#usize, «end» := shape.DEGREE_TESTS } points
    lots weights all out

/-- [range_keys::deal::receive]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.receive
  (group : shape.Group) (shape1 : shape.Shape) (sid : Array Std.U8 64#usize)
  (i : Std.Usize) (l : Std.Usize) (header : Slice Std.U8)
  (parcel : Slice Std.U8) (secret : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let count ← shape.Shape.values shape1 group
  let r ← deal.claimed group i l header
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← deal.item_in group i l parcel count
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 ← lift (UScalar.cast .U8 i)
      let i2 ← lift (UScalar.cast .U8 l)
      let points ← label.stream sid i1 i2 secret count
      let b ← shape.Group.streams group i l
      let points1 ←
        if b
        then ok points
        else
          do
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut points)
          let s1 := alloc.vec.Vec.deref val1
          let s2 ← share.add_values s s1
          ok (deref_mut_back s2)
      let i3 ← lift (UScalar.cast .U8 i)
      let i4 ← 64#usize * group.n
      let i5 ← 128#usize + i4
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) header
          { «end» := i5 }
      let weights ← deal.test_weights group shape1 sid i3 s
      let s1 := alloc.vec.Vec.deref points1
      let i6 ← shape.Shape.lots shape1 group
      let s2 := alloc.vec.Vec.deref weights
      let found ← deal.scores s1 i6 s2
      let s3 := alloc.vec.Vec.deref found
      let s4 := alloc.vec.Vec.deref val
      let good ← deal.same_values s3 s4
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes) found
      if good
      then ok (core.result.Result.Ok points1)
      else
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) points1
        ok (core.result.Result.Err Abort.Dealers)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.U32) (core.convert.FromSame Abort) residual

/-- [range_keys::deal::secret_of]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.secret_of
  (seed : Array Std.U8 64#usize) (parcel : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let ciphertext := Array.repeat 1568#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut ciphertext)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) parcel { «end» := shape.CT_LEN }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let ciphertext1 := to_slice_mut_back s2
  ext.decapsulate seed ciphertext1

/-- [range_keys::deal::form_lots]: loop body 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop_body]
def _root_.range_keys.deal.form_lots_loop.body
  (group : shape.Group) (shape1 : shape.Shape) (sid : Array Std.U8 64#usize)
  (dealer : Std.U8) (fresh : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32)
  (digests : alloc.vec.Vec Std.U8) (bodies : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, digests, bodies))
  | some a =>
    let i ← shape.LOT
    let i1 ← i * a
    let i2 ← shape.LOT
    let i3 ← i2 * a
    let i4 ← i3 + shape.SEED
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) values { start := i1, «end» := i4 }
    let i5 ← shape.SEED * a
    let i6 ← shape.SEED * a
    let i7 ← i6 + shape.SEED
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) fresh { start := i5, «end» := i7 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let values1 := index_mut_back s2
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values1)
    let (digest, s4, bodies1) ← lot.form group shape1 sid dealer a s3 a bodies
    let s5 ← lift (Array.to_slice digest)
    let digests1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s5
    let values2 := deref_mut_back s4
    ok (cont (iter1, values2, digests1, bodies1))

/-- [range_keys::deal::form_lots]: loop 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop]
def _root_.range_keys.deal.form_lots_loop
  (iter : core.ops.range.Range Std.Usize) (group : shape.Group)
  (shape1 : shape.Shape) (sid : Array Std.U8 64#usize) (dealer : Std.U8)
  (fresh : Slice Std.U32) (values : alloc.vec.Vec Std.U32)
  (digests : alloc.vec.Vec Std.U8) (bodies : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, values1, digests1, bodies1) => deal.form_lots_loop.body group
      shape1 sid dealer fresh iter1 values1 digests1 bodies1)
    (iter, values, digests, bodies)

/-- [range_keys::deal::form_lots]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.form_lots
  (group : shape.Group) (shape1 : shape.Shape) (sid : Array Std.U8 64#usize)
  (dealer : Std.U8) (fresh : Slice Std.U32) :
  Result deal.Lots
  := do
  let lots ← shape.Shape.lots shape1 group
  let i ← shape.Shape.values shape1 group
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let (values1, digests, bodies) ←
    deal.form_lots_loop { start := 0#usize, «end» := lots } group shape1 sid
      dealer fresh values (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
  let i1 ← shape.LOT
  let i2 ← i1 * lots
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) values1 { start := i2 }
  let i3 ← shape.SEED * lots
  let i4 ← shape.SEED * lots
  let i5 ← i4 + shape.DEGREE_TESTS
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U32) fresh { start := i3, «end» := i5 }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
  let values2 := index_mut_back s2
  ok { values := values2, digests, bodies }

/-- [range_keys::deal::points_at]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.points_at
  (group : shape.Group) (dealer : Std.Usize)
  (base : Slice (alloc.vec.Vec Std.U32)) (l : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let v ← shape.Group.base group dealer
  let s := alloc.vec.Vec.deref v
  let i ← lift (UScalar.cast .U32 l)
  let v1 ← share.lagrange s i
  let s1 := alloc.vec.Vec.deref v1
  let v2 ← Slice.index_usize base 0#usize
  let i1 := alloc.vec.Vec.len v2
  share.blend base s1 0#usize i1

/-- [range_keys::deal::parcel]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.parcel
  (group : shape.Group) (sid : Array Std.U8 64#usize) (dealer : Std.Usize)
  (base : Slice (alloc.vec.Vec Std.U32)) (l : Std.Usize)
  (ciphertext : Slice Std.U8) (secret : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 ciphertext
  let b ← shape.Group.streams group dealer l
  if b
  then ok out
  else
    let item ← deal.points_at group dealer base l
    let i ← lift (UScalar.cast .U8 dealer)
    let i1 ← lift (UScalar.cast .U8 l)
    let i2 := alloc.vec.Vec.len item
    let stream ← label.stream sid i i1 secret i2
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut item)
    let s1 := alloc.vec.Vec.deref stream
    let s2 ← share.sub_values s s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) stream
    let item1 := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref item1
    ct.open_slice core.marker.CopyU32 s3
    let s4 := alloc.vec.Vec.deref item1
    wire.put_values out s4

/-- [range_keys::deal::close_header]: loop body 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop_body]
def _root_.range_keys.deal.close_header_loop.body
  (group : shape.Group) (shape1 : shape.Shape)
  (base : Slice (alloc.vec.Vec Std.U32)) (weights : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let v ← Slice.index_usize base j
    let s := alloc.vec.Vec.deref v
    let i ← shape.Shape.lots shape1 group
    let s1 := alloc.vec.Vec.deref weights
    let v1 ← deal.scores s i s1
    let s2 := alloc.vec.Vec.deref v1
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 all s2
    ok (cont (iter1, all1))

/-- [range_keys::deal::close_header]: loop 0:
    Source: 'range-keys/src/deal.rs' -/
@[rust_loop]
def _root_.range_keys.deal.close_header_loop
  (iter : core.ops.range.Range Std.Usize) (group : shape.Group)
  (shape1 : shape.Shape) (base : Slice (alloc.vec.Vec Std.U32))
  (weights : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, all1) => deal.close_header_loop.body group shape1 base weights
      iter1 all1)
    (iter, all)

/-- [range_keys::deal::close_header]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.close_header
  (group : shape.Group) (shape1 : shape.Shape) (sid : Array Std.U8 64#usize)
  (dealer : Std.U8) (base : Slice (alloc.vec.Vec Std.U32))
  (front : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref front
  let weights ← deal.test_weights group shape1 sid dealer s
  let i := Slice.len base
  let all ←
    deal.close_header_loop { start := 0#usize, «end» := i } group shape1 base
      weights (alloc.vec.Vec.new Std.U32)
  let s1 := alloc.vec.Vec.deref all
  ct.open_slice core.marker.CopyU32 s1
  let s2 := alloc.vec.Vec.deref all
  wire.put_values front s2

/-- [range_keys::deal::authentic]:
    Source: 'range-keys/src/deal.rs' -/
def _root_.range_keys.deal.authentic
  (sid : Array Std.U8 64#usize) (i : Std.Usize) (l : Std.Usize)
  (once : Slice Std.U8) (key : Slice Std.U8) (header : Slice Std.U8)
  («seal» : Slice Std.U8) (digests : Slice Std.U8) (parcel : Slice Std.U8) :
  Result Bool
  := do
  let i1 ← l - 1#usize
  let i2 ← 64#usize * i1
  let leaf ← 128#usize + i2
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) header { «end» := 64#usize }
  let a ← label.digests digests
  let s1 ← lift (Array.to_slice a)
  let b ← wire.equal s s1
  if b
  then
    let i3 ← leaf + 64#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) header { start := leaf, «end» := i3 }
    let a1 ← label.leaf key parcel
    let s3 ← lift (Array.to_slice a1)
    let b1 ← wire.equal s2 s3
    if b1
    then deal.sealed sid i once header «seal»
    else ok false
  else ok false

end range_keys
