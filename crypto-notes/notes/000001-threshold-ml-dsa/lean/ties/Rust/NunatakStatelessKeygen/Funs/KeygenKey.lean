-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.NunatakStatelessKeygen.Funs.Bytes
import Rust.NunatakStatelessKeygen.Funs.Engine
import Rust.NunatakStatelessKeygen.Funs.KeygenSeeds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::keygen::key::tag_bytes]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.tag_bytes_loop.body
  (t : Slice (Array Std.U32 9#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a ← Slice.index_usize t k
    let out1 ← nunatak.tags.encode a out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::key::tag_bytes]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.tag_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 9#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keygen.key.tag_bytes_loop.body t iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::key::tag_bytes]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.tag_bytes
  (t : Slice (Array Std.U32 9#usize)) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len t
  let i1 ← nunatak.tags.TAG_BYTES
  let i2 ← i1 * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := Slice.len t
  keygen.key.tag_bytes_loop { start := 0#usize, «end» := i3 } t out

/-- [nunatak_stateless::keygen::key::read_key_tags]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.read_key_tags_loop0_loop0.body
  (bytes1 : Slice Std.U8) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (high : Std.U32)
  (t : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × (Array
    Std.U32 9#usize)) (Std.U32 × (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, t))
  | some r =>
    let i ← nunatak.tags.TAG_BYTES
    let i1 ← i * k
    let i2 ← 3#usize * r
    let «at» ← i1 + i2
    let i3 ← Slice.index_usize bytes1 «at»
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← «at» + 1#usize
    let i6 ← Slice.index_usize bytes1 i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< 8#i32
    let i9 ← lift (i4 ||| i8)
    let i10 ← «at» + 2#usize
    let i11 ← Slice.index_usize bytes1 i10
    let i12 ← lift (UScalar.cast .U32 i11)
    let i13 ← i12 <<< 16#i32
    let i14 ← lift (i9 ||| i13)
    let t1 ← Array.update t r i14
    let i15 ← mldsa.ring.Q - 1#u32
    let i16 ← Array.index_usize t1 r
    let i17 ← lift (core.num.U32.wrapping_sub i15 i16)
    let i18 ← i17 >>> 31#i32
    let high1 ← lift (high ||| i18)
    ok (cont (iter1, high1, t1))

/-- [nunatak_stateless::keygen::key::read_key_tags]: loop 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.read_key_tags_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (high : Std.U32) (k : Std.Usize) (t : Array Std.U32 9#usize) :
  Result (Std.U32 × (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, high1, t1) => keygen.key.read_key_tags_loop0_loop0.body bytes1
      k iter1 high1 t1)
    (iter, high, t)

/-- [nunatak_stateless::keygen::key::read_key_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.read_key_tags_loop0.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) (high : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize)) × Std.U32) ((alloc.vec.Vec (Array Std.U32 9#usize)) ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, high))
  | some k =>
    let t := Array.repeat 9#usize 0#u32
    let (high1, t1) ←
      keygen.key.read_key_tags_loop0_loop0
        { start := 0#usize, «end» := nunatak.params.TAG_ROWS } bytes1 high k t
    let out1 ← alloc.vec.Vec.push out t1
    ok (cont (iter1, out1, high1))

/-- [nunatak_stateless::keygen::key::read_key_tags]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.read_key_tags_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) (high : Std.U32) :
  Result ((alloc.vec.Vec (Array Std.U32 9#usize)) × Std.U32)
  := do
  loop
    (fun (iter1, out1, high1) => keygen.key.read_key_tags_loop0.body bytes1
      iter1 out1 high1)
    (iter, out, high)

/-- [nunatak_stateless::keygen::key::read_key_tags]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.read_key_tags
  (bytes1 : Slice Std.U8) :
  Result (Option (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let i := Slice.len bytes1
  let i1 ← tags.LASTING
  let i2 ← nunatak.tags.TAG_BYTES
  let i3 ← i1 * i2
  if i != i3
  then ok none
  else
    let i4 ← tags.LASTING
    let out := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) i4
    let i5 ← tags.LASTING
    let (out1, high) ←
      keygen.key.read_key_tags_loop0 { start := 0#usize, «end» := i5 } bytes1
        out 0#u32
    let i6 ← ct.open core.marker.CopyU32 high
    if i6 = 0#u32
    then ok (some out1)
    else
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
          9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
          out1
      ok none

/-- [nunatak_stateless::keygen::key::tags_digest]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.tags_digest
  (kd : Array Std.U8 64#usize) (p : Std.Usize) (w : Std.Usize)
  (bytes1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let i := Slice.len bytes1
  let i1 ← 72#usize + i
  let c ← bytes.Code.with_room i1
  let s ← lift (Array.to_slice kd)
  let c1 ← bytes.Code.fixed c s
  let i2 ← lift (UScalar.cast .U32 p)
  let c2 ← bytes.Code.number c1 i2
  let i3 ← lift (UScalar.cast .U32 w)
  let c3 ← bytes.Code.number c2 i3
  let code1 ← bytes.Code.fixed c3 bytes1
  let s1 ←
    lift (Array.to_slice
      (Array.make 8#usize [
        107#u8, 101#u8, 121#u8, 45#u8, 116#u8, 97#u8, 103#u8, 115#u8
        ]))
  let s2 := alloc.vec.Vec.deref code1.bytes
  let out ← oracle.view s1 s2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) code1.bytes
  ok out

/-- [nunatak_stateless::keygen::key::VALUES]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.key.VALUES : Std.Usize := 5635#usize

/-- [nunatak_stateless::keygen::key::TRITS]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.key.TRITS : Std.Usize := 5632#usize

/-- [nunatak_stateless::keygen::key::COEFFS]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keygen.key.COEFFS : Result Std.Usize := keygen.key.TRITS / 2#usize

/-- [nunatak_stateless::keygen::key::RHO_VALUES]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.key.RHO_VALUES : Std.Usize := 20#usize

/-- [nunatak_stateless::keygen::key::ROOT_POWER]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.key.ROOT_POWER : Std.U32 := 1862315#u32

/-- [nunatak_stateless::keygen::key::SPREAD]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.key.SPREAD : Std.U32 := 1898495#u32

/-- [nunatak_stateless::keygen::key::STEP_CUBES]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.key.STEP_CUBES : Std.U8 := 3#u8

/-- [nunatak_stateless::keygen::key::STEP_KEY]
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keygen.key.STEP_KEY : Std.U8 := 4#u8

/-- [nunatak_stateless::keygen::key::power]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.power_loop.body
  (e : Std.U32) (base : Std.U32) (out : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U32) Std.U32)
  := do
  if e > 0#u32
  then
    let i ← lift (e &&& 1#u32)
    let out1 ← if i = 1#u32
               then mldsa.ring.mul out base
               else ok out
    let base1 ← mldsa.ring.mul base base
    let e1 ← e >>> 1#i32
    ok (cont (e1, base1, out1))
  else ok (done out)

/-- [nunatak_stateless::keygen::key::power]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.power_loop
  (e : Std.U32) (base : Std.U32) (out : Std.U32) : Result Std.U32 := do
  loop
    (fun (e1, base1, out1) => keygen.key.power_loop.body e1 base1 out1)
    (e, base, out)

/-- [nunatak_stateless::keygen::key::power]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.key.power (x : Std.U32) (e : Std.U32) : Result Std.U32 := do
  keygen.key.power_loop e x 1#u32

/-- [nunatak_stateless::keygen::key::inverse]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.inverse (x : Std.U32) : Result Std.U32 := do
  let i ← mldsa.ring.Q - 2#u32
  keygen.key.power x i

/-- [nunatak_stateless::keygen::key::first_view]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.first_view
  (kd0 : Array Std.U8 64#usize) (index : Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        107#u8, 101#u8, 121#u8, 45#u8, 115#u8, 116#u8, 97#u8, 114#u8, 116#u8
        ]))
  let c ← bytes.Code.new
  let s1 ← lift (Array.to_slice kd0)
  let c1 ← bytes.Code.fixed c s1
  let c2 ← bytes.Code.number c1 index
  let s2 := alloc.vec.Vec.deref c2.bytes
  oracle.view s s2

/-- [nunatak_stateless::keygen::key::next_view]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.next_view_loop.body
  (opened : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (code1 : bytes.Code) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Code)
    bytes.Code)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done code1)
  | some i =>
    let i1 ← Slice.index_usize opened i
    let code2 ← bytes.Code.number code1 i1
    ok (cont (iter1, code2))

/-- [nunatak_stateless::keygen::key::next_view]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.next_view_loop
  (iter : core.ops.range.Range Std.Usize) (opened : Slice Std.U32)
  (code1 : bytes.Code) :
  Result bytes.Code
  := do
  loop
    (fun (iter1, code2) => keygen.key.next_view_loop.body opened iter1 code2)
    (iter, code1)

/-- [nunatak_stateless::keygen::key::next_view]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.next_view
  (v : Array Std.U8 64#usize) (opened : Slice Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice v)
  let c1 ← bytes.Code.fixed c s
  let i := Slice.len opened
  let i1 ← lift (UScalar.cast .U32 i)
  let code1 ← bytes.Code.number c1 i1
  let i2 := Slice.len opened
  let code2 ←
    keygen.key.next_view_loop { start := 0#usize, «end» := i2 } opened code1
  let s1 ←
    lift (Array.to_slice
      (Array.make 8#usize [
        107#u8, 101#u8, 121#u8, 45#u8, 118#u8, 105#u8, 101#u8, 119#u8
        ]))
  let s2 := alloc.vec.Vec.deref code2.bytes
  oracle.view s1 s2

/-- [nunatak_stateless::keygen::key::label]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.label
  (v : Array Std.U8 64#usize) («name» : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  engine.label «name» v 0#u32

/-- [nunatak_stateless::keygen::key::squares]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.squares
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (v0 : Array Std.U8 64#usize) :
  Result engine.Product
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 116#u8, 114#u8, 105#u8, 116#u8 ]))
  let v ← keygen.key.label v0 s
  let s1 := alloc.vec.Vec.deref v
  let a ← engine.rand_share seeds me s1 keygen.key.VALUES
  let s2 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        115#u8, 113#u8, 117#u8, 97#u8, 114#u8, 101#u8, 45#u8, 109#u8, 97#u8,
        115#u8, 107#u8
        ]))
  let v1 ← keygen.key.label v0 s2
  let s3 := alloc.vec.Vec.deref v1
  let mask ← engine.rand_share seeds me s3 keygen.key.VALUES
  let s4 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        115#u8, 113#u8, 117#u8, 97#u8, 114#u8, 101#u8, 45#u8, 122#u8, 101#u8,
        114#u8, 111#u8
        ]))
  let v2 ← keygen.key.label v0 s4
  let s5 := alloc.vec.Vec.deref v2
  let zero ← engine.rand_share seeds me s5 keygen.key.VALUES
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 a
  ok { x := v3, y := a, mask, zero }

/-- [nunatak_stateless::keygen::key::cubes]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.cubes_loop.body
  (first : engine.Product) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (square : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (engine.Product × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, square))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        first.mask i
    let i2 ← Slice.index_usize opened i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        square i
    let square1 := index_mut_back i3
    ok (cont (iter1, square1))

/-- [nunatak_stateless::keygen::key::cubes]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.cubes_loop
  (iter : core.ops.range.Range Std.Usize) (first : engine.Product)
  (opened : Slice Std.U32) (square : alloc.vec.Vec Std.U32) :
  Result (engine.Product × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, square1) => keygen.key.cubes_loop.body first opened iter1
      square1)
    (iter, square)

/-- [nunatak_stateless::keygen::key::cubes]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.cubes
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (v1 : Array Std.U8 64#usize) (first : engine.Product)
  (opened : Slice Std.U32) :
  Result engine.Product
  := do
  let square ← alloc.vec.from_elem core.clone.CloneU32 0#u32 keygen.key.VALUES
  let (first1, square1) ←
    keygen.key.cubes_loop { start := 0#usize, «end» := keygen.key.VALUES }
      first opened square
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        99#u8, 117#u8, 98#u8, 101#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8
        ]))
  let v ← keygen.key.label v1 s
  let s1 := alloc.vec.Vec.deref v
  let mask ← engine.rand_share seeds me s1 keygen.key.VALUES
  let s2 ←
    lift (Array.to_slice
      (Array.make 9#usize [
        99#u8, 117#u8, 98#u8, 101#u8, 45#u8, 122#u8, 101#u8, 114#u8, 111#u8
        ]))
  let v2 ← keygen.key.label v1 s2
  let s3 := alloc.vec.Vec.deref v2
  let zero ← engine.rand_share seeds me s3 keygen.key.VALUES
  let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU32 first1.x
  ok { x := square1, y := v3, mask, zero }

/-- [nunatak_stateless::keygen::key::cube_vector]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.cube_vector_loop.body
  (second : engine.Product) (opened : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        second.mask i
    let i2 ← Slice.index_usize opened i
    let i3 ← mldsa.ring.add i1 i2
    let out1 ← alloc.vec.Vec.push out i3
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::key::cube_vector]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.cube_vector_loop
  (iter : core.ops.range.Range Std.Usize) (second : engine.Product)
  (opened : Slice Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keygen.key.cube_vector_loop.body second opened iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keygen::key::cube_vector]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.cube_vector
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (v0 : Array Std.U8 64#usize) (second : engine.Product)
  (opened : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← keygen.key.VALUES + keygen.key.RHO_VALUES
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let out1 ←
    keygen.key.cube_vector_loop
      { start := 0#usize, «end» := keygen.key.VALUES } second opened out
  let s ← lift (Array.to_slice (Array.make 3#usize [ 114#u8, 104#u8, 111#u8 ]))
  let v ← keygen.key.label v0 s
  let s1 := alloc.vec.Vec.deref v
  let v1 ← engine.rand_share seeds me s1 keygen.key.RHO_VALUES
  let s2 := alloc.vec.Vec.deref v1
  alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out1 s2

/-- [nunatak_stateless::keygen::key::factors]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.factors_loop.body
  (cubes : Slice Std.U32) (scale : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
    ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2, fine))
  | some i =>
    let c ← Slice.index_usize cubes i
    if c != 0#u32
    then
      let i1 := alloc.vec.Vec.len v
      if i1 < keygen.key.TRITS
      then
        let fine1 : Bool ←
          if fine
          then
            do
            let i2 ← mldsa.ring.Q - 1#u32
            let i3 ← i2 / 3#u32
            let i4 ← keygen.key.power c i3
            ok (i4 = 1#u32)
          else ok false
        let i2 ← keygen.key.power c keygen.key.ROOT_POWER
        let u ← keygen.key.inverse i2
        let v3 ← alloc.vec.Vec.push v i
        let i3 ← mldsa.ring.mul u scale
        let v4 ← alloc.vec.Vec.push v1 i3
        let i4 ← mldsa.ring.mul u u
        let i5 ← mldsa.ring.mul i4 scale
        let i6 ← mldsa.ring.sub 0#u32 i5
        let v5 ← alloc.vec.Vec.push v2 i6
        ok (cont (iter1, v3, v4, v5, fine1))
      else ok (cont (iter1, v, v1, v2, fine))
    else ok (cont (iter1, v, v1, v2, fine))

/-- [nunatak_stateless::keygen::key::factors]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.factors_loop
  (iter : core.ops.range.Range Std.Usize) (cubes : Slice Std.U32)
  (scale : Std.U32) (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (fine : Bool) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U32) × Bool)
  := do
  loop
    (fun (iter1, v3, v4, v5, fine1) => keygen.key.factors_loop.body cubes scale
      iter1 v3 v4 v5 fine1)
    (iter, v, v1, v2, fine)

/-- [nunatak_stateless::keygen::key::factors]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.factors
  (cubes : Slice Std.U32) :
  Result (core.result.Result keygen.key.Factors Abort)
  := do
  let i := Slice.len cubes
  if i != keygen.key.VALUES
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let scale ← keygen.key.inverse keygen.key.SPREAD
    let v := alloc.vec.Vec.with_capacity Std.Usize keygen.key.TRITS
    let v1 := alloc.vec.Vec.with_capacity Std.U32 keygen.key.TRITS
    let v2 := alloc.vec.Vec.with_capacity Std.U32 keygen.key.TRITS
    let (v3, v4, v5, fine) ←
      keygen.key.factors_loop { start := 0#usize, «end» := keygen.key.VALUES }
        cubes scale v v1 v2 true
    if fine
    then
      let i1 := alloc.vec.Vec.len v3
      if i1 < keygen.key.TRITS
      then ok (core.result.Result.Err Abort.Claim)
      else ok (core.result.Result.Ok { places := v3, alpha := v4, beta := v5 })
    else ok (core.result.Result.Err Abort.Claim)

/-- [nunatak_stateless::keygen::key::key_from]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.key_from_loop.body
  (f : keygen.key.Factors) (a : Slice Std.U32) (square : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some c =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        f.places c
    let i ← keygen.key.COEFFS
    let i1 ← i + c
    let k2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        f.places i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        f.alpha c
    let i3 ← Slice.index_usize a k1
    let i4 ← mldsa.ring.mul i2 i3
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        f.beta c
    let i6 ← Slice.index_usize square k1
    let i7 ← mldsa.ring.mul i5 i6
    let t1 ← mldsa.ring.add i4 i7
    let i8 ← keygen.key.COEFFS
    let i9 ← i8 + c
    let i10 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        f.alpha i9
    let i11 ← Slice.index_usize a k2
    let i12 ← mldsa.ring.mul i10 i11
    let i13 ← keygen.key.COEFFS
    let i14 ← i13 + c
    let i15 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        f.beta i14
    let i16 ← Slice.index_usize square k2
    let i17 ← mldsa.ring.mul i15 i16
    let t2 ← mldsa.ring.add i12 i17
    let i18 ← mldsa.ring.mul 3#u32 t1
    let i19 ← mldsa.ring.add i18 t2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) s
        c
    let s1 := index_mut_back i19
    ok (cont (iter1, s1))

/-- [nunatak_stateless::keygen::key::key_from]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.key_from_loop
  (iter : core.ops.range.Range Std.Usize) (f : keygen.key.Factors)
  (a : Slice Std.U32) (square : Slice Std.U32) (s : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, s1) => keygen.key.key_from_loop.body f a square iter1 s1)
    (iter, s)

/-- [nunatak_stateless::keygen::key::key_from]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.key_from
  (f : keygen.key.Factors) (a : Slice Std.U32) (square : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← keygen.key.COEFFS
  let s ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 ← keygen.key.COEFFS
  keygen.key.key_from_loop { start := 0#usize, «end» := i1 } f a square s

/-- [nunatak_stateless::keygen::key::rho_of]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.rho_of_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (limbs : Array Std.U64 8#usize)
  (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × Std.U64) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done limbs)
  | some k =>
    let i ← Array.index_usize limbs k
    let i1 ← lift (UScalar.cast .U64 mldsa.ring.Q)
    let i2 ← i * i1
    let x ← i2 + carry
    let i3 ← lift (x &&& 4294967295#u64)
    let a ← Array.update limbs k i3
    let carry1 ← x >>> 32#i32
    ok (cont (iter1, a, carry1))

/-- [nunatak_stateless::keygen::key::rho_of]: loop 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.rho_of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (limbs : Array Std.U64 8#usize)
  (carry : Std.U64) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, limbs1, carry1) => keygen.key.rho_of_loop0_loop0.body iter1
      limbs1 carry1)
    (iter, limbs, carry)

/-- [nunatak_stateless::keygen::key::rho_of]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.rho_of_loop0.body
  (v : Slice Std.U32) (limbs : Array Std.U64 8#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 8#usize) × Std.Usize) (Array Std.U64
    8#usize))
  := do
  if i > 0#usize
  then
    let i1 ← i - 1#usize
    let i2 ← Slice.index_usize v i1
    let carry ← lift (UScalar.cast .U64 i2)
    let limbs1 ←
      keygen.key.rho_of_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        limbs carry
    ok (cont (limbs1, i1))
  else ok (done limbs)

/-- [nunatak_stateless::keygen::key::rho_of]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.rho_of_loop0
  (v : Slice Std.U32) (limbs : Array Std.U64 8#usize) (i : Std.Usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (limbs1, i1) => keygen.key.rho_of_loop0.body v limbs1 i1)
    (limbs, i)

/-- [nunatak_stateless::keygen::key::rho_of]: loop body 2:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.rho_of_loop1.body
  (limbs : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← 4#usize * k
    let i1 ← 4#usize * k
    let i2 ← i1 + 4#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i, «end» := i2 }
    let i3 ← Array.index_usize limbs k
    let i4 ← lift (UScalar.cast .U32 i3)
    let a ← lift (core.num.U32.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keygen::key::rho_of]: loop 2:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.rho_of_loop1
  (iter : core.ops.range.Range Std.Usize) (limbs : Array Std.U64 8#usize)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.key.rho_of_loop1.body limbs iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::key::rho_of]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.rho_of
  (v : Slice Std.U32) : Result (Array Std.U8 32#usize) := do
  let limbs := Array.repeat 8#usize 0#u64
  let i := Slice.len v
  let limbs1 ← keygen.key.rho_of_loop0 v limbs i
  let out := Array.repeat 32#usize 0#u8
  keygen.key.rho_of_loop1 { start := 0#usize, «end» := 8#usize } limbs1 out

/-- [nunatak_stateless::keygen::key::t_of]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.t_of_loop.body
  (s : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) t i
    let i2 ← params.NONCE_LEN + i
    let i3 ← Slice.index_usize s i2
    let i4 ← mldsa.ring.add i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) t
        i
    let t1 := index_mut_back i4
    ok (cont (iter1, t1))

/-- [nunatak_stateless::keygen::key::t_of]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.t_of_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U32)
  (t : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, t1) => keygen.key.t_of_loop.body s iter1 t1)
    (iter, t)

/-- [nunatak_stateless::keygen::key::t_of]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.t_of
  (rho : Array Std.U8 32#usize) (s : Slice Std.U32) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let (a, good) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 rho
  if good
  then
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s
        { «end» := params.NONCE_LEN }
    let t ← pieces.times_a a s1
    let t1 ←
      keygen.key.t_of_loop { start := 0#usize, «end» := params.COMMIT_LEN } s t
    ok (core.result.Result.Ok t1)
  else ok (core.result.Result.Err Abort.Key)

/-- [nunatak_stateless::keygen::key::pieces]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.pieces_loop0_loop0.body
  (opened : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (l : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done l)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) l i
    let i2 ← Slice.index_usize opened i
    let i3 ← mldsa.ring.add i1 i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) l
        i
    let l1 := index_mut_back i3
    ok (cont (iter1, l1))

/-- [nunatak_stateless::keygen::key::pieces]: loop 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.pieces_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (opened : Slice Std.U32)
  (l : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, l1) => keygen.key.pieces_loop0_loop0.body opened iter1 l1)
    (iter, l)

/-- [nunatak_stateless::keygen::key::pieces]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.pieces_loop0.body
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (v0 : Array Std.U8 64#usize) (opened : Slice Std.U32)
  (f : keygen.key.Factors) (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Std.U32) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 4#usize)) (Array (alloc.vec.Vec Std.U32) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != me
    then
      let a ← alloc.vec.from_elem core.clone.CloneU32 0#u32 keygen.key.VALUES
      let l ← alloc.vec.from_elem core.clone.CloneU32 0#u32 keygen.key.VALUES
      let a1 ← Array.index_usize seeds j
      let s ←
        lift (Array.to_slice
          (Array.make 4#usize [ 116#u8, 114#u8, 105#u8, 116#u8 ]))
      let v ← keygen.key.label v0 s
      let s1 := alloc.vec.Vec.deref v
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
      let s3 ← engine.stream a1 s1 s2
      let a2 ← Array.index_usize seeds j
      let s4 ←
        lift (Array.to_slice
          (Array.make 11#usize [
            115#u8, 113#u8, 117#u8, 97#u8, 114#u8, 101#u8, 45#u8, 109#u8,
            97#u8, 115#u8, 107#u8
            ]))
      let v1 ← keygen.key.label v0 s4
      let s5 := alloc.vec.Vec.deref v1
      let (s6, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut l)
      let s7 ← engine.stream a2 s5 s6
      if j = 0#usize
      then
        let l1 := deref_mut_back1 s7
        let a3 := deref_mut_back s3
        let l2 ←
          keygen.key.pieces_loop0_loop0
            { start := 0#usize, «end» := keygen.key.VALUES } opened l1
        let s8 := alloc.vec.Vec.deref a3
        let s9 := alloc.vec.Vec.deref l2
        let v2 ← keygen.key.key_from f s8 s9
        massert (j < 4#usize)
        let (v3, index_mut_back) ← Array.index_mut_usize out j
        let out1 := index_mut_back v3
        let a4 ← Array.update out1 j v2
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) a3
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) l2
        ok (cont (iter1, a4))
      else
        let a3 := deref_mut_back s3
        let s8 := alloc.vec.Vec.deref a3
        let l1 := deref_mut_back1 s7
        let s9 := alloc.vec.Vec.deref l1
        let v2 ← keygen.key.key_from f s8 s9
        massert (j < 4#usize)
        let (v3, index_mut_back) ← Array.index_mut_usize out j
        let out1 := index_mut_back v3
        let a4 ← Array.update out1 j v2
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) a3
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) l1
        ok (cont (iter1, a4))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keygen::key::pieces]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.pieces_loop0
  (iter : core.ops.range.Range Std.Usize)
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (v0 : Array Std.U8 64#usize) (opened : Slice Std.U32)
  (f : keygen.key.Factors) (out : Array (alloc.vec.Vec Std.U32) 4#usize) :
  Result (Array (alloc.vec.Vec Std.U32) 4#usize)
  := do
  loop
    (fun (iter1, out1) => keygen.key.pieces_loop0.body seeds me v0 opened f
      iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keygen::key::pieces]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.key.pieces
  (seeds : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (v0 : Array Std.U8 64#usize) (opened : Slice Std.U32)
  (f : keygen.key.Factors) :
  Result (Array (alloc.vec.Vec Std.U32) 4#usize)
  := do
  keygen.key.pieces_loop0 { start := 0#usize, «end» := params.PARTIES } seeds
    me v0 opened f
    (Array.make 4#usize [
      alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new
      Std.U32, alloc.vec.Vec.new Std.U32
      ])

/-- [nunatak_stateless::keygen::key::final_digest]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.final_digest
  (kd0 : Array Std.U8 64#usize) (last : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ 107#u8, 100#u8 ]))
  let c ← bytes.Code.new
  let s1 ← lift (Array.to_slice kd0)
  let c1 ← bytes.Code.fixed c s1
  let s2 ← lift (Array.to_slice last)
  let c2 ← bytes.Code.fixed c1 s2
  let s3 := alloc.vec.Vec.deref c2.bytes
  oracle.view s s3

/-- [nunatak_stateless::keygen::key::final_body]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.final_body_loop.body
  (t : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (code1 : bytes.Code) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Code)
    bytes.Code)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done code1)
  | some i =>
    let i1 ← Slice.index_usize t i
    let code2 ← bytes.Code.number code1 i1
    ok (cont (iter1, code2))

/-- [nunatak_stateless::keygen::key::final_body]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.final_body_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice Std.U32)
  (code1 : bytes.Code) :
  Result bytes.Code
  := do
  loop
    (fun (iter1, code2) => keygen.key.final_body_loop.body t iter1 code2)
    (iter, code1)

/-- [nunatak_stateless::keygen::key::final_body]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.final_body
  (kd : Array Std.U8 64#usize) (rho : Array Std.U8 32#usize)
  (t : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice rho)
  let c1 ← bytes.Code.fixed c s
  let i := Slice.len t
  let i1 ← lift (UScalar.cast .U32 i)
  let code1 ← bytes.Code.number c1 i1
  let i2 := Slice.len t
  let code2 ←
    keygen.key.final_body_loop { start := 0#usize, «end» := i2 } t code1
  let c2 ← bytes.Code.new
  let s1 ← lift (Array.to_slice kd)
  let c3 ← bytes.Code.fixed c2 s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 10#usize [
        112#u8, 117#u8, 98#u8, 108#u8, 105#u8, 99#u8, 45#u8, 107#u8, 101#u8,
        121#u8
        ]))
  let s3 := alloc.vec.Vec.deref code2.bytes
  let a ← oracle.view s2 s3
  let s4 ← lift (Array.to_slice a)
  let c4 ← bytes.Code.fixed c3 s4
  ok c4.bytes

/-- [nunatak_stateless::keygen::key::values_digest]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.values_digest_loop.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (code1 : bytes.Code) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × bytes.Code)
    bytes.Code)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done code1)
  | some i =>
    let i1 ← Slice.index_usize v i
    let code2 ← bytes.Code.number code1 i1
    ok (cont (iter1, code2))

/-- [nunatak_stateless::keygen::key::values_digest]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.values_digest_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (code1 : bytes.Code) :
  Result bytes.Code
  := do
  loop
    (fun (iter1, code2) => keygen.key.values_digest_loop.body v iter1 code2)
    (iter, code1)

/-- [nunatak_stateless::keygen::key::values_digest]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.values_digest
  (v : Slice Std.U32) : Result (Array Std.U8 64#usize) := do
  let c ← bytes.Code.new
  let i := Slice.len v
  let i1 ← lift (UScalar.cast .U32 i)
  let code1 ← bytes.Code.number c i1
  let i2 := Slice.len v
  let code2 ←
    keygen.key.values_digest_loop { start := 0#usize, «end» := i2 } v code1
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 118#u8, 97#u8, 108#u8, 117#u8, 101#u8, 115#u8 ]))
  let s1 := alloc.vec.Vec.deref code2.bytes
  oracle.view s s1

/-- [nunatak_stateless::keygen::key::open_tag]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.open_tag
  (pair : Array Std.U8 32#usize) (kd0 : Array Std.U8 64#usize) (step : Std.U8)
  (v : Array Std.U8 64#usize) («from» : Std.Usize) («to» : Std.Usize)
  (values : Slice Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice kd0)
  let c1 ← bytes.Code.fixed c s
  let i ← lift (UScalar.cast .U32 step)
  let c2 ← bytes.Code.number c1 i
  let s1 ← lift (Array.to_slice v)
  let c3 ← bytes.Code.fixed c2 s1
  let i1 ← lift (UScalar.cast .U32 «from»)
  let c4 ← bytes.Code.number c3 i1
  let i2 ← lift (UScalar.cast .U32 «to»)
  let code1 ← bytes.Code.number c4 i2
  let s2 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 111#u8, 112#u8, 101#u8, 110#u8 ]))
  let a ← keygen.key.values_digest values
  let s3 ← lift (Array.to_slice a)
  let c5 ← bytes.Code.fixed code1 s3
  let s4 := alloc.vec.Vec.deref c5.bytes
  oracle.mac pair s2 s4

/-- [nunatak_stateless::keygen::key::open_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.open_tags_loop.body
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize) (me : Std.Usize)
  (kd0 : Array Std.U8 64#usize) (step : Std.U8) (v : Array Std.U8 64#usize)
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize)) (Array (Array Std.U8 32#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some j =>
    let o1 ← Array.index_usize pair j
    match o1 with
    | none => ok (cont (iter1, t))
    | some k =>
      if j != me
      then
        let a ← keygen.key.open_tag k kd0 step v me j values
        let a1 ← Array.update t j a
        ok (cont (iter1, a1))
      else ok (cont (iter1, t))

/-- [nunatak_stateless::keygen::key::open_tags]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.open_tags_loop
  (iter : core.ops.range.Range Std.Usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize) (me : Std.Usize)
  (kd0 : Array Std.U8 64#usize) (step : Std.U8) (v : Array Std.U8 64#usize)
  (values : Slice Std.U32) (t : Array (Array Std.U8 32#usize) 4#usize) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  loop
    (fun (iter1, t1) => keygen.key.open_tags_loop.body pair me kd0 step v
      values iter1 t1)
    (iter, t)

/-- [nunatak_stateless::keygen::key::open_tags]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.open_tags
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize) (me : Std.Usize)
  (kd0 : Array Std.U8 64#usize) (step : Std.U8) (v : Array Std.U8 64#usize)
  (values : Slice Std.U32) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  let a := Array.repeat 32#usize 0#u8
  let t := Array.repeat 4#usize a
  keygen.key.open_tags_loop { start := 0#usize, «end» := params.PARTIES } pair
    me kd0 step v values t

/-- [nunatak_stateless::keygen::key::tag_on_line]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.tag_on_line
  (o : keygen.key.Opening) (own : Slice Std.U32)
  (other : (Std.Usize × (alloc.vec.Vec Std.U32))) (i : Std.Usize)
  (tag : Array Std.U8 32#usize) :
  Result Bool
  := do
  if i = o.me
  then ok false
  else
    let o1 ← Array.index_usize o.pair i
    match o1 with
    | none => ok false
    | some k =>
      let (i1, v) := other
      let s ← lift (Array.to_slice (Array.make 2#usize [ o.me, i1 ]))
      let s1 := alloc.vec.Vec.deref v
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ own, s1 ]))
      let i2 ← engine.point i
      let «at» ← engine.interpolate s s2 i2
      let s3 := alloc.vec.Vec.deref «at»
      let a ← keygen.key.open_tag k o.kd0 o.step o.view i o.me s3
      let s4 ← lift (Array.to_slice a)
      let s5 ← lift (Array.to_slice tag)
      code.same s4 s5

/-- [nunatak_stateless::keygen::key::tags_on_line]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.tags_on_line_loop.body
  (me : Std.Usize) (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (kd0 : Array Std.U8 64#usize) (step : Std.U8) (view : Array Std.U8 64#usize)
  (own : Slice Std.U32) (other : (Std.Usize × (alloc.vec.Vec Std.U32)))
  (tags1 : Array (Array Std.U8 32#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (good : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let a ← Array.index_usize tags1 i
    let b ← keygen.key.tag_on_line { me, pair, kd0, step, view } own other i a
    if b
    then let good1 ← good + 1#usize
         ok (cont (iter1, good1))
    else ok (cont (iter1, good))

/-- [nunatak_stateless::keygen::key::tags_on_line]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.tags_on_line_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (kd0 : Array Std.U8 64#usize) (step : Std.U8) (view : Array Std.U8 64#usize)
  (own : Slice Std.U32) (other : (Std.Usize × (alloc.vec.Vec Std.U32)))
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) (good : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, good1) => keygen.key.tags_on_line_loop.body me pair kd0 step
      view own other tags1 iter1 good1)
    (iter, good)

/-- [nunatak_stateless::keygen::key::tags_on_line]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[reducible]
def _root_.nunatak_stateless.keygen.key.tags_on_line
  (me : Std.Usize) (pair : Array (Option (Array Std.U8 32#usize)) 4#usize)
  (kd0 : Array Std.U8 64#usize) (step : Std.U8) (view : Array Std.U8 64#usize)
  (own : Slice Std.U32) (other : (Std.Usize × (alloc.vec.Vec Std.U32)))
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result Std.Usize
  := do
  keygen.key.tags_on_line_loop { start := 0#usize, «end» := params.PARTIES } me
    pair kd0 step view own other tags1 0#usize

/-- [nunatak_stateless::keygen::key::accept_opening]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.accept_opening
  (o : keygen.key.Opening) (own : Slice Std.U32)
  (other : (Std.Usize × (alloc.vec.Vec Std.U32)))
  (tags1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U32) Abort)
  := do
  let (b, v) := other
  if b = o.me
  then ok (core.result.Result.Err Abort.Malformed)
  else
    if b >= params.PARTIES
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i := alloc.vec.Vec.len v
      let i1 := Slice.len own
      if i != i1
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i2 ←
          keygen.key.tags_on_line o.me o.pair o.kd0 o.step o.view own other
            tags1
        let i3 ← 2#usize * keygen.seeds.FAULTS
        if i2 < i3
        then ok (core.result.Result.Err Abort.Tag)
        else
          let s ← lift (Array.to_slice (Array.make 2#usize [ o.me, b ]))
          let s1 := alloc.vec.Vec.deref v
          let s2 ← lift (Array.to_slice (Array.make 2#usize [ own, s1 ]))
          let v1 ← engine.interpolate s s2 0#u32
          ok (core.result.Result.Ok v1)

/-- [nunatak_stateless::keygen::key::signing_key]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.signing_key
  (k : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (purpose : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice kd)
  oracle.derive k purpose s

/-- [nunatak_stateless::keygen::key::full_giver]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.full_giver
  (p : Std.Usize) (w : Std.Usize) : Result Std.Usize := do
  let g ← keys.givers p w
  if p < w
  then Array.index_usize g 0#usize
  else Array.index_usize g 1#usize

/-- [nunatak_stateless::keygen::key::given_code]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.given_code
  (kd : Array Std.U8 64#usize) (full : Bool) (g : Std.Usize) (p : Std.Usize)
  (w : Std.Usize) :
  Result bytes.Code
  := do
  let c ← bytes.Code.new
  let s ← lift (Array.to_slice kd)
  let c1 ← bytes.Code.fixed c s
  let i ← lift (UScalar.cast_fromBool .U32 full)
  let c2 ← bytes.Code.number c1 i
  let i1 ← lift (UScalar.cast .U32 g)
  let c3 ← bytes.Code.number c2 i1
  let i2 ← lift (UScalar.cast .U32 p)
  let c4 ← bytes.Code.number c3 i2
  let i3 ← lift (UScalar.cast .U32 w)
  bytes.Code.number c4 i3

/-- [nunatak_stateless::keygen::key::given_pad]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.given_pad
  (pair : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize) (full : Bool)
  (g : Std.Usize) (p : Std.Usize) (w : Std.Usize) (poly : Std.Usize)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 n
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        107#u8, 101#u8, 121#u8, 45#u8, 116#u8, 97#u8, 103#u8, 115#u8
        ]))
  let c ← keygen.key.given_code kd full g p w
  let i ← lift (UScalar.cast .U32 poly)
  let c1 ← bytes.Code.number c i
  let s1 := alloc.vec.Vec.deref c1.bytes
  let s2 ← oracle.prf pair s s1
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  ok (deref_mut_back s4)

/-- [nunatak_stateless::keygen::key::given_mac]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.given_mac
  (pair : Array Std.U8 32#usize) (code1 : bytes.Code) (masked : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        107#u8, 101#u8, 121#u8, 45#u8, 116#u8, 97#u8, 103#u8, 115#u8
        ]))
  let c ← bytes.Code.string code1 masked
  let s1 := alloc.vec.Vec.deref c.bytes
  oracle.mac pair s s1

/-- [nunatak_stateless::keygen::key::make_key_tags]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.make_key_tags
  (seed_p : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize) (w : Std.Usize)
  (piece_w : Slice Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let i ← oracle.RULES
  let (chi, masks) ← tags.lasting seed_p kd i w
  let s := alloc.vec.Vec.deref masks
  let out ← tags.key_tags chi s piece_w
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) masks
  ok out

/-- [nunatak_stateless::keygen::key::give_one]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.give_one_loop0_loop0.body
  («at» : Std.Usize) (pad : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) pad i
    let i2 ← «at» + i
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        body i2
    let i4 ← lift (i3 ^^^ i1)
    let body1 := index_mut_back i4
    ok (cont (iter1, body1))

/-- [nunatak_stateless::keygen::key::give_one]: loop 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.give_one_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) (pad : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => keygen.key.give_one_loop0_loop0.body «at» pad iter1
      body1)
    (iter, body)

/-- [nunatak_stateless::keygen::key::give_one]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.give_one_loop0.body
  (pair : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize) (g : Std.Usize)
  (p : Std.Usize) (w : Std.Usize) (full : Bool) (block : Std.Usize)
  (body : alloc.vec.Vec Std.U8) («at» : Std.Usize) (poly : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize × Std.Usize)
    (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len body
  if «at» < i
  then
    let pad ← keygen.key.given_pad pair kd full g p w poly block
    let body1 ←
      keygen.key.give_one_loop0_loop0 { start := 0#usize, «end» := block } body
        «at» pad
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) pad
    let at1 ← «at» + block
    let poly1 ← poly + 1#usize
    ok (cont (body1, at1, poly1))
  else ok (done body)

/-- [nunatak_stateless::keygen::key::give_one]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.give_one_loop0
  (pair : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize) (g : Std.Usize)
  (p : Std.Usize) (w : Std.Usize) (full : Bool) (body : alloc.vec.Vec Std.U8)
  (block : Std.Usize) («at» : Std.Usize) (poly : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (body1, at1, poly1) => keygen.key.give_one_loop0.body pair kd g p w
      full block body1 at1 poly1)
    (body, «at», poly)

/-- [nunatak_stateless::keygen::key::give_one]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.give_one
  (pair : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize) (g : Std.Usize)
  (p : Std.Usize) (w : Std.Usize) (full : Bool)
  (tags_pw : Slice (Array Std.U32 9#usize)) :
  Result keygen.wire.Given
  := do
  let bytes1 ← keygen.key.tag_bytes tags_pw
  let i := alloc.vec.Vec.len bytes1
  let i1 ← i + 32#usize
  let body := alloc.vec.Vec.with_capacity Std.U8 i1
  let body1 ←
    if full
    then
      let s := alloc.vec.Vec.deref bytes1
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s
    else
      do
      let s := alloc.vec.Vec.deref bytes1
      let a ← keygen.key.tags_digest kd p w s
      let s1 ← lift (Array.to_slice a)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  let block ←
    if full
    then do
         let i2 ← nunatak.tags.TAG_BYTES
         256#usize * i2
    else ok (alloc.vec.Vec.len body1)
  let body2 ←
    keygen.key.give_one_loop0 pair kd g p w full body1 block 0#usize 0#usize
  let c ← keygen.key.given_code kd full g p w
  let s := alloc.vec.Vec.deref body2
  let tag ← keygen.key.given_mac pair c s
  let s1 ← lift (Array.to_slice tag)
  let body3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body2 s1
  ok { «from» := g, «to» := p, about := w, full, body := body3 }

/-- [nunatak_stateless::keygen::key::given_len]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.given_len (full : Bool) : Result Std.Usize := do
  if full
  then let i ← tags.LASTING
       let i1 ← nunatak.tags.TAG_BYTES
       i * i1
  else ok 64#usize

/-- [nunatak_stateless::keygen::key::block_len]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.block_len (full : Bool) : Result Std.Usize := do
  if full
  then let i ← nunatak.tags.TAG_BYTES
       256#usize * i
  else ok 64#usize

/-- [nunatak_stateless::keygen::key::open_given]: loop body 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.open_given_loop0_loop0.body
  («at» : Std.Usize) (pad : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done body)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) pad i
    let i2 ← «at» + i
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        body i2
    let i4 ← lift (i3 ^^^ i1)
    let body1 := index_mut_back i4
    ok (cont (iter1, body1))

/-- [nunatak_stateless::keygen::key::open_given]: loop 1:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.open_given_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (body : alloc.vec.Vec Std.U8)
  («at» : Std.Usize) (pad : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, body1) => keygen.key.open_given_loop0_loop0.body «at» pad
      iter1 body1)
    (iter, body)

/-- [nunatak_stateless::keygen::key::open_given]: loop body 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keygen.key.open_given_loop0.body
  (given : keygen.wire.Given) (pair : Array Std.U8 32#usize)
  (kd : Array Std.U8 64#usize) (me : Std.Usize) (want : Std.Usize)
  (block : Std.Usize) (body : alloc.vec.Vec Std.U8) («at» : Std.Usize)
  (poly : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.Usize × Std.Usize)
    (alloc.vec.Vec Std.U8))
  := do
  if «at» < want
  then
    let pad ←
      keygen.key.given_pad pair kd given.full given.from me given.about poly
        block
    let body1 ←
      keygen.key.open_given_loop0_loop0 { start := 0#usize, «end» := block }
        body «at» pad
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) pad
    let at1 ← «at» + block
    let poly1 ← poly + 1#usize
    ok (cont (body1, at1, poly1))
  else ok (done body)

/-- [nunatak_stateless::keygen::key::open_given]: loop 0:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keygen.key.open_given_loop0
  (given : keygen.wire.Given) (pair : Array Std.U8 32#usize)
  (kd : Array Std.U8 64#usize) (me : Std.Usize) (want : Std.Usize)
  (body : alloc.vec.Vec Std.U8) (block : Std.Usize) («at» : Std.Usize)
  (poly : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (body1, at1, poly1) => keygen.key.open_given_loop0.body given pair kd
      me want block body1 at1 poly1)
    (body, «at», poly)

/-- [nunatak_stateless::keygen::key::open_given]:
    Source: 'nunatak-stateless/src/keygen/key.rs' -/
def _root_.nunatak_stateless.keygen.key.open_given
  (pair : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize) (me : Std.Usize)
  (given : keygen.wire.Given) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let want ← keygen.key.given_len given.full
  if given.to != me
  then ok none
  else
    if given.from = me
    then ok none
    else
      if given.about = me
      then ok none
      else
        if given.from = given.about
        then ok none
        else
          let i := alloc.vec.Vec.len given.body
          let i1 ← want + 32#usize
          if i != i1
          then ok none
          else
            let s ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                Std.U8) given.body { «end» := want }
            let body ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
            let c ←
              keygen.key.given_code kd given.full given.from me given.about
            let s1 := alloc.vec.Vec.deref body
            let tag ← keygen.key.given_mac pair c s1
            let s2 ← lift (Array.to_slice tag)
            let s3 ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                given.body { start := want }
            let b ← code.same s2 s3
            if b
            then
              let block ← keygen.key.block_len given.full
              let body1 ←
                keygen.key.open_given_loop0 given pair kd me want body block
                  0#usize 0#usize
              ok (some body1)
            else ok none

end nunatak_stateless
