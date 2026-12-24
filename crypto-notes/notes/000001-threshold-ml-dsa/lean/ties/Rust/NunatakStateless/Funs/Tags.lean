-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.Params
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::tags::POLY]
    Source: 'nunatak-stateless/src/tags.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.tags.POLY : Std.Usize := 256#usize

/-- [nunatak_stateless::tags::LASTING]
    Source: 'nunatak-stateless/src/tags.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.tags.LASTING : Result Std.Usize := params.KEY_POLYS * tags.POLY

/-- [nunatak_stateless::tags::place]: loop body 0:
    Source: 'nunatak-stateless/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.tags.place_loop.body
  («at» : Std.Usize) (v : Slice Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← «from» + j
    let i1 ← Slice.index_usize v i
    let i2 ← «at» + j
    let s ← Slice.update out i2 i1
    ok (cont (iter1, s))

/-- [nunatak_stateless::tags::place]: loop 0:
    Source: 'nunatak-stateless/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.tags.place_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  («at» : Std.Usize) (v : Slice Std.U32) («from» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => tags.place_loop.body «at» v «from» iter1 out1)
    (iter, out)

/-- [nunatak_stateless::tags::place]:
    Source: 'nunatak-stateless/src/tags.rs' -/
@[reducible]
def _root_.nunatak_stateless.tags.place
  (out : Slice Std.U32) («at» : Std.Usize) (v : Slice Std.U32)
  («from» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  tags.place_loop { start := 0#usize, «end» := tags.POLY } out «at» v «from»

/-- [nunatak_stateless::tags::alone]:
    Source: 'nunatak-stateless/src/tags.rs' -/
def _root_.nunatak_stateless.tags.alone
  (p : Std.Usize) (v : Slice Std.U32) («from» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let x1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let x2 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  if p < params.L
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x1)
    let i ← tags.POLY * p
    let s1 ← tags.place s i v «from»
    let x11 := deref_mut_back s1
    ok (x11, x2)
  else
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x2)
    let i ← p - params.L
    let i1 ← tags.POLY * i
    let s1 ← tags.place s i1 v «from»
    let x21 := deref_mut_back s1
    ok (x1, x21)

/-- [nunatak_stateless::tags::key_tags]: loop body 0:
    Source: 'nunatak-stateless/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.tags.key_tags_loop.body
  (chi : nunatak.tags.Chi) (masks : Slice (Array Std.U32 9#usize))
  (piece : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (tags1 : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags1)
  | some p =>
    let i ← tags.POLY * p
    let (s1, s2) ← tags.alone p piece i
    let i1 ← tags.POLY * p
    let i2 ← tags.POLY * p
    let i3 ← i2 + tags.POLY
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 9#usize)) masks { start := i1, «end» := i3 }
    let s3 := alloc.vec.Vec.deref s1
    let s4 := alloc.vec.Vec.deref s2
    let part ← nunatak.tags.key_tags chi s s3 s4
    let s5 := alloc.vec.Vec.deref part
    let tags2 ←
      alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 9#usize
        core.clone.CloneU32) tags1 s5
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) s2
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
        part
    ok (cont (iter1, tags2))

/-- [nunatak_stateless::tags::key_tags]: loop 0:
    Source: 'nunatak-stateless/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.tags.key_tags_loop
  (iter : core.ops.range.Range Std.Usize) (chi : nunatak.tags.Chi)
  (masks : Slice (Array Std.U32 9#usize)) (piece : Slice Std.U32)
  (tags1 : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, tags2) => tags.key_tags_loop.body chi masks piece iter1 tags2)
    (iter, tags1)

/-- [nunatak_stateless::tags::key_tags]:
    Source: 'nunatak-stateless/src/tags.rs' -/
def _root_.nunatak_stateless.tags.key_tags
  (chi : nunatak.tags.Chi) (masks : Slice (Array Std.U32 9#usize))
  (piece : Slice Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let i ← tags.LASTING
  let tags1 := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) i
  tags.key_tags_loop { start := 0#usize, «end» := params.KEY_POLYS } chi masks
    piece tags1

/-- [nunatak_stateless::tags::lasting]:
    Source: 'nunatak-stateless/src/tags.rs' -/
def _root_.nunatak_stateless.tags.lasting
  (seed_p : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (rules : Std.U32) (w : Std.Usize) :
  Result (nunatak.tags.Chi × (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let i ← lift (UScalar.cast .U32 w)
  let (values, masks) ← oracle.lasting seed_p kd rules i
  let c ← nunatak.tags.Chi.from_values values
  ok (c, masks)

/-- [nunatak_stateless::tags::expect]: loop body 0:
    Source: 'nunatak-stateless/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.tags.expect_loop.body
  (chi : nunatak.tags.Chi) (item_masks : Slice (Array Std.U32 9#usize))
  (key_masks : Slice (Array Std.U32 9#usize)) (c : Array Std.U32 256#usize)
  (polys : Slice Std.Usize) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let p ← Slice.index_usize polys i
    let i1 ← tags.POLY * i
    let (x1, x2) ← tags.alone p values i1
    let i2 ← tags.POLY * p
    let i3 ← tags.POLY * p
    let i4 ← i3 + tags.POLY
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 9#usize)) key_masks { start := i2, «end» := i4 }
    let shifted ← nunatak.tags.combine c s
    let s1 := alloc.vec.Vec.deref x1
    let s2 := alloc.vec.Vec.deref x2
    let a ← nunatak.tags.Chi.apply chi s1 s2
    let a1 ← Slice.index_usize item_masks i
    let a2 ← nunatak.tags.plus a a1
    let a3 ← nunatak.tags.plus a2 shifted
    let sum1 ← nunatak.tags.plus sum a3
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) x1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) x2
    ok (cont (iter1, sum1))

/-- [nunatak_stateless::tags::expect]: loop 0:
    Source: 'nunatak-stateless/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.tags.expect_loop
  (iter : core.ops.range.Range Std.Usize) (chi : nunatak.tags.Chi)
  (item_masks : Slice (Array Std.U32 9#usize))
  (key_masks : Slice (Array Std.U32 9#usize)) (c : Array Std.U32 256#usize)
  (polys : Slice Std.Usize) (values : Slice Std.U32)
  (sum : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, sum1) => tags.expect_loop.body chi item_masks key_masks c
      polys values iter1 sum1)
    (iter, sum)

/-- [nunatak_stateless::tags::expect]:
    Source: 'nunatak-stateless/src/tags.rs' -/
def _root_.nunatak_stateless.tags.expect
  (chi : nunatak.tags.Chi) (item_masks : Slice (Array Std.U32 9#usize))
  (key_masks : Slice (Array Std.U32 9#usize)) (c : Array Std.U32 256#usize)
  (polys : Slice Std.Usize) (values : Slice Std.U32) :
  Result (Array Std.U32 9#usize)
  := do
  let sum := Array.repeat 9#usize 0#u32
  let i := Slice.len polys
  tags.expect_loop { start := 0#usize, «end» := i } chi item_masks key_masks c
    polys values sum

/-- [nunatak_stateless::tags::prove]: loop body 0:
    Source: 'nunatak-stateless/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.tags.prove_loop.body
  (base : Slice (Array Std.U32 9#usize))
  (key_tags : Slice (Array Std.U32 9#usize)) (c : Array Std.U32 256#usize)
  (polys : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let p ← Slice.index_usize polys i
    let i1 ← tags.POLY * p
    let i2 ← tags.POLY * p
    let i3 ← i2 + tags.POLY
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.U32 9#usize)) key_tags { start := i1, «end» := i3 }
    let shifted ← nunatak.tags.combine c s
    let a ← Slice.index_usize base i
    let a1 ← nunatak.tags.plus a shifted
    let sum1 ← nunatak.tags.plus sum a1
    ok (cont (iter1, sum1))

/-- [nunatak_stateless::tags::prove]: loop 0:
    Source: 'nunatak-stateless/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.tags.prove_loop
  (iter : core.ops.range.Range Std.Usize)
  (base : Slice (Array Std.U32 9#usize))
  (key_tags : Slice (Array Std.U32 9#usize)) (c : Array Std.U32 256#usize)
  (polys : Slice Std.Usize) (sum : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, sum1) => tags.prove_loop.body base key_tags c polys iter1
      sum1)
    (iter, sum)

/-- [nunatak_stateless::tags::prove]:
    Source: 'nunatak-stateless/src/tags.rs' -/
def _root_.nunatak_stateless.tags.prove
  (base : Slice (Array Std.U32 9#usize))
  (key_tags : Slice (Array Std.U32 9#usize)) (c : Array Std.U32 256#usize)
  (polys : Slice Std.Usize) :
  Result (Array Std.U32 9#usize)
  := do
  let sum := Array.repeat 9#usize 0#u32
  let i := Slice.len polys
  tags.prove_loop { start := 0#usize, «end» := i } base key_tags c polys sum

/-- [nunatak_stateless::tags::poly_tag]:
    Source: 'nunatak-stateless/src/tags.rs' -/
def _root_.nunatak_stateless.tags.poly_tag
  (chi : nunatak.tags.Chi) (poly : Std.Usize) (x : Slice Std.U32) :
  Result (Array Std.U32 9#usize)
  := do
  let (x1, x2) ← tags.alone poly x 0#usize
  let s := alloc.vec.Vec.deref x1
  let s1 := alloc.vec.Vec.deref x2
  let tag ← nunatak.tags.Chi.apply chi s s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) x1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) x2
  ok tag

end nunatak_stateless
