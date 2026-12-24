-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Accept
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Describe
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Piece
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Steer
import Rust.Rime.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::group::{rime::group::Group}::mu]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.Group.mu
  (self : group.Group) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  frame.message_hash self.tr ctx msg

/-- [rime::group::{rime::group::Group}::image]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.Group.image
  (self : group.Group) (c : Std.U16) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let v ← sets.pieces self.row.t self.row.n
  let s := alloc.vec.Vec.deref v
  let i ← sets.index s c
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      (Array Std.I32 256#usize))) self.images i
  ok (alloc.vec.Vec.deref v1)

/-- [rime::group::{rime::group::Group}::key_id]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.Group.key_id
  (self : group.Group) (i : Std.U16) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 i j
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i j
  let i3 ← i1 - i2
  let i4 ← lift (core.convert.num.FromUsizeU16.from i3)
  let «at» ← 64#usize * i4
  let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i j
  let i6 ← lift (core.convert.num.FromUsizeU16.from i5)
  let i7 ← i6 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.ids i7
  let i8 ← «at» + 64#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := «at», «end» := i8 }

/-- [rime::group::{rime::group::Group}::seed_id]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.Group.seed_id
  (self : group.Group) (c : Std.U16) : Result (Slice Std.U8) := do
  let dealer ← sets.dealer c
  let v ← sets.dealt self.row.t self.row.n dealer
  let s := alloc.vec.Vec.deref v
  let i ← sets.index s c
  let «at» ← 64#usize * i
  let i1 ← lift (core.convert.num.FromUsizeU16.from dealer)
  let i2 ← i1 - 1#usize
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.ids i2
  let i3 ← «at» + 64#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v1
    { start := «at», «end» := i3 }

/-- [rime::group::certified]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.certified
  (gid : Array Std.U8 64#usize) (i : Std.U16) (boxed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
        ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let f3 ← frame.Framed.part f2 boxed
  frame.Framed.public 64#usize f3

/-- [rime::group::certifies]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.certifies
  (d : describe.Description) (gid : Array Std.U8 64#usize) (j : Std.U16)
  (boxed : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  let s ← describe.Description.key d j
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
        ]))
  let a ← group.certified gid j boxed
  let s2 ← lift (Array.to_slice a)
  describe.identity_verify s s1 s2 sig

/-- [rime::group::all_certify]: loop body 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop_body]
def _root_.rime.group.all_certify_loop.body
  (d : describe.Description) (gid : Array Std.U8 64#usize)
  (boxes : Slice (alloc.vec.Vec Std.U8)) (sigs : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some a =>
    if fine
    then
      let i ← lift (UScalar.cast .U16 a)
      let i1 ← i + 1#u16
      let v ← Slice.index_usize boxes a
      let s := alloc.vec.Vec.deref v
      let v1 ← Slice.index_usize sigs a
      let s1 := alloc.vec.Vec.deref v1
      let fine1 ← group.certifies d gid i1 s s1
      ok (cont (iter1, fine1))
    else ok (cont (iter1, false))

/-- [rime::group::all_certify]: loop 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop]
def _root_.rime.group.all_certify_loop
  (iter : core.ops.range.Range Std.Usize) (d : describe.Description)
  (gid : Array Std.U8 64#usize) (boxes : Slice (alloc.vec.Vec Std.U8))
  (sigs : Slice (alloc.vec.Vec Std.U8)) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => group.all_certify_loop.body d gid boxes sigs iter1
      fine1)
    (iter, fine)

/-- [rime::group::all_certify]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.all_certify
  (d : describe.Description) (gid : Array Std.U8 64#usize)
  (boxes : Slice (alloc.vec.Vec Std.U8)) (sigs : Slice (alloc.vec.Vec Std.U8))
  :
  Result Bool
  := do
  let i := Slice.len boxes
  group.all_certify_loop { start := 0#usize, «end» := i } d gid boxes sigs true

/-- [rime::group::read_box]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.read_box
  (r : pack.Reader) (b : Slice Std.U8) (len : Std.Usize)
  (all : group.Certifications) :
  Result ((core.result.Result Unit Abort) × pack.Reader × group.Certifications)
  := do
  let (r1, r2) ← pack.Reader.take r b len
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.take r2 b params.SIGNATURE
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v ← alloc.vec.Vec.push all.boxes val
      let v1 ← alloc.vec.Vec.push all.sigs val1
      ok (core.result.Result.Ok (), r4, { boxes := v, sigs := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r5 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r5, r4, all)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r3, r2, all)

/-- [rime::group::read_boxes]: loop body 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop_body]
def _root_.rime.group.read_boxes_loop.body
  (b : Slice Std.U8) (len : Std.Usize) (iter : core.ops.range.Range Std.U16)
  (r : pack.Reader) (all : group.Certifications) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × pack.Reader ×
    group.Certifications × Bool) (Bool × pack.Reader × group.Certifications))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (ok1, r, all))
  | some _ =>
    if ok1
    then
      let (r1, r2, all1) ← group.read_box r b len all
      let ok2 ← core.result.Result.is_ok r1
      ok (cont (iter1, r2, all1, ok2))
    else ok (cont (iter1, r, all, false))

/-- [rime::group::read_boxes]: loop 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop]
def _root_.rime.group.read_boxes_loop
  (iter : core.ops.range.Range Std.U16) (r : pack.Reader) (b : Slice Std.U8)
  (len : Std.Usize) (all : group.Certifications) (ok1 : Bool) :
  Result (Bool × pack.Reader × group.Certifications)
  := do
  loop
    (fun (iter1, r1, all1, ok2) => group.read_boxes_loop.body b len iter1 r1
      all1 ok2)
    (iter, r, all, ok1)

/-- [rime::group::read_boxes]:
    Source: 'rime/src/group.rs' -/
@[reducible]
def _root_.rime.group.read_boxes
  (r : pack.Reader) (b : Slice Std.U8) (len : Std.Usize) (n : Std.U16)
  (all : group.Certifications) :
  Result (Bool × pack.Reader × group.Certifications)
  := do
  group.read_boxes_loop { start := 0#u16, «end» := n } r b len all true

/-- [rime::group::set_of]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.set_of (k : Std.Usize) : Result mldsa.params.Set := do
  if k = 6#usize
  then ok mldsa.params.Set.MlDsa65
  else ok mldsa.params.Set.MlDsa87

/-- [rime::group::wide_shapes]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.wide_shapes
  (row : params.Row) : Result (alloc.vec.Vec gauss.Shape) := do
  let b ← alloc.vec.Vec.is_empty Global row.bases
  if b
  then ok (alloc.vec.Vec.new gauss.Shape)
  else
    let i ← Array.index_usize row.wide 0#usize
    let i1 ← Array.index_usize row.wide 1#usize
    let s ← gauss.Shape.new (i, 1#u64) (i1, 1#u64) row.level.l row.level.k
    let out ← alloc.vec.Vec.push (alloc.vec.Vec.new gauss.Shape) s
    let i2 ← Array.index_usize row.wide 2#usize
    let i3 ← Array.index_usize row.wide 3#usize
    let s1 ← gauss.Shape.new (i2, 1#u64) (i3, 1#u64) row.level.l row.level.k
    alloc.vec.Vec.push out s1

/-- [rime::group::blur_shapes]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.blur_shapes
  (row : params.Row) : Result (alloc.vec.Vec gauss.Shape) := do
  let f ← params.Row.form row
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Open
  if b
  then
    let i ← 1#u64 <<< 32#i32
    let i1 ← i - 16#u64
    let i2 ← 1#u64 <<< 28#i32
    let s ← gauss.Shape.new (i1, 1#u64) (i2, 1#u64) row.level.l row.level.k
    alloc.vec.Vec.push (alloc.vec.Vec.new gauss.Shape) s
  else ok (alloc.vec.Vec.new gauss.Shape)

/-- [rime::group::nonce_shape]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.nonce_shape
  (row : params.Row) («at» : Std.Usize) : Result gauss.Shape := do
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Place)
      row.places «at»
  let i ← 32#u64 * p.v
  gauss.Shape.new (i, 1#u64) (p.v, 1#u64) row.level.l row.level.k

/-- [rime::group::place_tables]: loop body 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop_body]
def _root_.rime.group.place_tables_loop.body
  (row : params.Row) (iter : core.ops.range.Range Std.Usize)
  (nonce : alloc.vec.Vec gauss.Shape)
  (trials : alloc.vec.Vec (Array Std.U64 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    gauss.Shape) × (alloc.vec.Vec (Array Std.U64 64#usize))) ((alloc.vec.Vec
    gauss.Shape) × (alloc.vec.Vec (Array Std.U64 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (nonce, trials))
  | some m =>
    let s ← group.nonce_shape row m
    let nonce1 ← alloc.vec.Vec.push nonce s
    let i ← params.Row.z row m
    let a ← accept.trials i
    let trials1 ← alloc.vec.Vec.push trials a
    ok (cont (iter1, nonce1, trials1))

/-- [rime::group::place_tables]: loop 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop]
def _root_.rime.group.place_tables_loop
  (iter : core.ops.range.Range Std.Usize) (row : params.Row)
  (nonce : alloc.vec.Vec gauss.Shape)
  (trials : alloc.vec.Vec (Array Std.U64 64#usize)) :
  Result ((alloc.vec.Vec gauss.Shape) × (alloc.vec.Vec (Array Std.U64
    64#usize)))
  := do
  loop
    (fun (iter1, nonce1, trials1) => group.place_tables_loop.body row iter1
      nonce1 trials1)
    (iter, nonce, trials)

/-- [rime::group::place_tables]:
    Source: 'rime/src/group.rs' -/
@[reducible]
def _root_.rime.group.place_tables
  (row : params.Row) (count : Std.Usize) :
  Result ((alloc.vec.Vec gauss.Shape) × (alloc.vec.Vec (Array Std.U64
    64#usize)))
  := do
  group.place_tables_loop { start := 0#usize, «end» := count } row
    (alloc.vec.Vec.new gauss.Shape) (alloc.vec.Vec.new (Array Std.U64
    64#usize))

/-- [rime::group::split_poly]: loop body 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop_body]
def _root_.rime.group.split_poly_loop.body
  (p : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (high : Array Std.I32 256#usize) (low : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize) × (Array Std.I32 256#usize)) ((Array Std.I32 256#usize) × (Array
    Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low))
  | some i =>
    let i1 ← Array.index_usize p i
    let (a, b) ← fips.power2round i1
    let a1 ← Array.update high i a
    let a2 ← Array.update low i b
    ok (cont (iter1, a1, a2))

/-- [rime::group::split_poly]: loop 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop]
def _root_.rime.group.split_poly_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (high : Array Std.I32 256#usize) (low : Array Std.I32 256#usize) :
  Result ((Array Std.I32 256#usize) × (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, high1, low1) => group.split_poly_loop.body p iter1 high1 low1)
    (iter, high, low)

/-- [rime::group::split_poly]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.split_poly
  (p : Array Std.I32 256#usize) :
  Result ((Array Std.I32 256#usize) × (Array Std.I32 256#usize))
  := do
  let high := Array.repeat 256#usize 0#i32
  let low := Array.repeat 256#usize 0#i32
  group.split_poly_loop { start := 0#usize, «end» := 256#usize } p high low

/-- [rime::group::split]: loop body 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop_body]
def _root_.rime.group.split_loop.body
  (key : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize)) × (alloc.vec.Vec (Array Std.I32 256#usize)))
    ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (Array Std.I32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t1, t0))
  | some l =>
    let a ← Slice.index_usize key l
    let (high, low) ← group.split_poly a
    let t11 ← alloc.vec.Vec.push t1 high
    let t01 ← alloc.vec.Vec.push t0 low
    ok (cont (iter1, t11, t01))

/-- [rime::group::split]: loop 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop]
def _root_.rime.group.split_loop
  (iter : core.ops.range.Range Std.Usize)
  (key : Slice (Array Std.I32 256#usize))
  (t1 : alloc.vec.Vec (Array Std.I32 256#usize))
  (t0 : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (Array
    Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, t11, t01) => group.split_loop.body key iter1 t11 t01)
    (iter, t1, t0)

/-- [rime::group::split]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.split
  (key : Slice (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.I32 256#usize)) × (alloc.vec.Vec (Array
    Std.I32 256#usize)))
  := do
  let i := Slice.len key
  group.split_loop { start := 0#usize, «end» := i } key (alloc.vec.Vec.new
    (Array Std.I32 256#usize)) (alloc.vec.Vec.new (Array Std.I32 256#usize))

/-- [rime::group::sum_images]: loop body 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop_body]
def _root_.rime.group.sum_images_loop.body
  (images : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (key : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key)
  | some m =>
    let v ← Slice.index_usize images m
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut key)
    let s2 ← arith.add_mod 1#i32 s s1
    let key1 := deref_mut_back s2
    ok (cont (iter1, key1))

/-- [rime::group::sum_images]: loop 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop]
def _root_.rime.group.sum_images_loop
  (iter : core.ops.range.Range Std.Usize)
  (images : Slice (alloc.vec.Vec (Array Std.I32 256#usize)))
  (key : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, key1) => group.sum_images_loop.body images iter1 key1)
    (iter, key)

/-- [rime::group::sum_images]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.sum_images
  (images : Slice (alloc.vec.Vec (Array Std.I32 256#usize))) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let key ← arith.zeros k
  let i := Slice.len images
  group.sum_images_loop { start := 0#usize, «end» := i } images key

/-- [rime::group::read_images]: loop body 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop_body]
def _root_.rime.group.read_images_loop.body
  (b : Slice Std.U8) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : pack.Reader)
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pack.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) × Bool)
    (pack.Reader × (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, images, ok1))
  | some _ =>
    if ok1
    then
      let (r1, r2) ← pack.Reader.mod_q r b k
      match r1 with
      | core.result.Result.Ok t =>
        let images1 ← alloc.vec.Vec.push images t
        ok (cont (iter1, r2, images1, true))
      | core.result.Result.Err _ => ok (cont (iter1, r2, images, false))
    else ok (cont (iter1, r, images, false))

/-- [rime::group::read_images]: loop 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop]
def _root_.rime.group.read_images_loop
  (iter : core.ops.range.Range Std.Usize) (r : pack.Reader) (b : Slice Std.U8)
  (k : Std.Usize)
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.I32 256#usize)))
  (ok1 : Bool) :
  Result (pack.Reader × (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32
    256#usize))) × Bool)
  := do
  loop
    (fun (iter1, r1, images1, ok2) => group.read_images_loop.body b k iter1 r1
      images1 ok2)
    (iter, r, images, ok1)

/-- [rime::group::read_images]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.read_images
  (r : pack.Reader) (b : Slice Std.U8) (count : Std.Usize) (k : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.I32
    256#usize))) Abort) × pack.Reader)
  := do
  let (r1, images, ok1) ←
    group.read_images_loop { start := 0#usize, «end» := count } r b k
      (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.I32 256#usize))) true
  if ok1
  then ok (core.result.Result.Ok images, r1)
  else ok (core.result.Result.Err Abort.Malformed, r1)

/-- [rime::group::read_ids]: loop body 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop_body]
def _root_.rime.group.read_ids_loop.body
  (b : Slice Std.U8) (row : params.Row) (iter : core.ops.range.Range Std.U16)
  (r : pack.Reader) (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × pack.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool) (pack.Reader ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done (r, ids, ok1))
  | some j =>
    if ok1
    then
      let i ← params.Row.ids_len row j
      let (r1, r2) ← pack.Reader.take r b i
      match r1 with
      | core.result.Result.Ok x =>
        let ids1 ← alloc.vec.Vec.push ids x
        ok (cont (iter1, r2, ids1, true))
      | core.result.Result.Err _ => ok (cont (iter1, r2, ids, false))
    else ok (cont (iter1, r, ids, false))

/-- [rime::group::read_ids]: loop 0:
    Source: 'rime/src/group.rs' -/
@[rust_loop]
def _root_.rime.group.read_ids_loop
  (iter : core.ops.range.Range Std.U16) (r : pack.Reader) (b : Slice Std.U8)
  (row : params.Row) (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool)
  :
  Result (pack.Reader × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, r1, ids1, ok2) => group.read_ids_loop.body b row iter1 r1 ids1
      ok2)
    (iter, r, ids, ok1)

/-- [rime::group::read_ids]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.read_ids
  (r : pack.Reader) (b : Slice Std.U8) (row : params.Row) (n : Std.U16) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort) ×
    pack.Reader)
  := do
  let i ← n + 1#u16
  let (r1, ids, ok1) ←
    group.read_ids_loop { start := 1#u16, «end» := i } r b row
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true
  if ok1
  then ok (core.result.Result.Ok ids, r1)
  else ok (core.result.Result.Err Abort.Malformed, r1)

/-- [rime::group::read_published]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.read_published
  (row : params.Row) (b : Slice Std.U8) :
  Result (core.result.Result group.Published Abort)
  := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 32#usize r b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r3, r4) ← pack.Reader.array 64#usize r2 b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r5, r6) ← group.read_ids r4 b row row.n
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v ← sets.pieces row.t row.n
        let i := alloc.vec.Vec.len v
        let (r7, r8) ← group.read_images r6 b i row.level.k
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r7
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let r9 ← pack.Reader.done r8 b
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r9
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok
              { rho := val, sid := val1, ids := val2, images := val3 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              group.Published (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            group.Published (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          group.Published (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        group.Published (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Published (core.convert.FromSame Abort) residual

/-- [rime::group::key_name]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.key_name
  (pid : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  («public» : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 103#u8, 114#u8, 111#u8, 117#u8, 112#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice pid)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice view)
  let f2 ← frame.Framed.part f1 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 117#u8, 98#u8, 108#u8, 105#u8, 99#u8 ]))
  let f3 ← frame.hk s3
  let f4 ← frame.Framed.part f3 «public»
  let a ← frame.Framed.public 64#usize f4
  let s4 ← lift (Array.to_slice a)
  let f5 ← frame.Framed.part f2 s4
  frame.Framed.public 64#usize f5

/-- [rime::group::{rime::group::Group}::new]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.Group.new
  (d : describe.Description) (view : Array Std.U8 64#usize)
  («public» : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← group.read_published d.row «public»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val.images
    let v ← group.sum_images s d.row.level.k
    let s1 := alloc.vec.Vec.deref v
    let (t1, t0) ← group.split s1
    let s2 ← lift (Array.to_slice val.rho)
    let pk ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
    let s3 := alloc.vec.Vec.deref t1
    let pk1 ← pack.put pk s3 10#u32
    let a ← fips.expand_a d.row.level val.rho
    let i := alloc.vec.Vec.len d.row.places
    let (nonce, trials) ← group.place_tables d.row i
    let set ← group.set_of d.row.level.k
    let s4 := alloc.vec.Vec.deref pk1
    let tr ← frame.key_hash s4
    let s5 := alloc.vec.Vec.deref pk1
    let o ← mldsa.verify.PublicKey.with_matrix set s5 a tr
    let s6 ← piece.piece_shape d.row
    let v1 ← group.blur_shapes d.row
    let v2 ← group.wide_shapes d.row
    let s7 := alloc.vec.Vec.deref t0
    let t ← steer.table a s7
    let a1 ← group.key_name d.pid view «public»
    let r1 ← params.Row.Insts.CoreCloneClone.clone d.row
    ok (core.result.Result.Ok
      {
        row := r1,
        pid := d.pid,
        gid := a1,
        sid := val.sid,
        ids := val.ids,
        a,
        images := val.images,
        pk := pk1,
        set,
        «public» := o,
        tr,
        steer := t,
        piece := s6,
        nonce,
        trials,
        blur := v1,
        wide := v2
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

/-- [rime::group::check]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.check
  (data : Slice Std.U8) : Result (core.result.Result group.Checked Abort) := do
  let r ← pack.Reader.new Abort.Malformed
  let (r1, r2) ← pack.Reader.array 4#usize r data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.num.U32.from_le_bytes val)
    let len ← lift (UScalar.cast .Usize i)
    let (r3, r4) ← pack.Reader.take r2 data len
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1
      let r5 ← describe.Description.read s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r6, r7) ← pack.Reader.array 64#usize r4 data
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r6
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let i1 ← params.Row.public_len val2.row
          let (r8, r9) ← pack.Reader.take r7 data i1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r8
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i2 ← params.Row.secret_len val2.row
            let i3 ← i2 + 64#usize
            let (b, r10, all) ←
              group.read_boxes r9 data i3 val2.row.n
                {
                  boxes := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
                  sigs := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                }
            if b
            then
              let r11 ← pack.Reader.done r10 data
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r11
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let s1 := alloc.vec.Vec.deref val4
                let r12 ← group.Group.new val2 val3 s1
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r12
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let s2 := alloc.vec.Vec.deref all.boxes
                  let s3 := alloc.vec.Vec.deref all.sigs
                  let b1 ← group.all_certify val2 val5.gid s2 s3
                  if b1
                  then
                    ok (core.result.Result.Ok
                      { g := val5, description := val2, boxes := all.boxes })
                  else ok (core.result.Result.Err Abort.Nobody)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    group.Checked (core.convert.FromSame Abort) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  group.Checked (core.convert.FromSame Abort) residual
            else ok (core.result.Result.Err Abort.Malformed)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              group.Checked (core.convert.FromSame Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            group.Checked (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          group.Checked (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        group.Checked (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Checked (core.convert.FromSame Abort) residual

/-- [rime::group::holds]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.holds
  (description : Slice Std.U8) (data : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len description
  let i1 ← lift (UScalar.cast .U32 i)
  let a ← lift (core.num.U32.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let head ← pack.join s description
  let i2 := Slice.len data
  let i3 := alloc.vec.Vec.len head
  if i2 >= i3
  then
    let i4 := alloc.vec.Vec.len head
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) data
        { «end» := i4 }
    let s2 := alloc.vec.Vec.deref head
    let b ← wipe.same s1 s2
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Refused)

/-- [rime::group::check_for]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.check_for
  (description : Slice Std.U8) (data : Slice Std.U8) :
  Result (core.result.Result group.Checked Abort)
  := do
  let r ← group.holds description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ => group.check data
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Checked (core.convert.FromSame Abort) residual

/-- [rime::group::{rime::group::Group}::public_key]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.Group.public_key (self : group.Group) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.pk)

/-- [rime::group::{rime::group::Group}::gid]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.Group.impl.gid
  (self : group.Group) : Result (Array Std.U8 64#usize) := do
  ok self.gid

/-- [rime::group::{rime::group::Group}::description_id]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.Group.description_id
  (self : group.Group) : Result (Array Std.U8 64#usize) := do
  ok self.pid

/-- [rime::group::{rime::group::Group}::row]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.Group.impl.row (self : group.Group) : Result params.Row := do
  ok self.row

/-- [rime::group::group]:
    Source: 'rime/src/group.rs' -/
def _root_.rime.group.group
  (description : Slice Std.U8) (data : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← group.check_for description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val.g)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

end rime
