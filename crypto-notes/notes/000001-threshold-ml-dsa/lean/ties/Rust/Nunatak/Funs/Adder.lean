-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
import Rust.Nunatak.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::adder::{impl core::clone::Clone for nunatak::adder::Side}::clone]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.Insts.CoreCloneClone.clone
  (self : adder.Side) : Result adder.Side := do
  ok self

/-- Trait implementation: [nunatak::adder::{impl core::clone::Clone for nunatak::adder::Side}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Side.Insts.CoreCloneClone : core.clone.Clone adder.Side := {
  clone := adder.Side.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak::adder::{impl core::marker::Copy for nunatak::adder::Side}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Side.Insts.CoreMarkerCopy : core.marker.Copy adder.Side := {
  cloneInst := adder.Side.Insts.CoreCloneClone
}

/-- [nunatak::adder::{impl core::fmt::Debug for nunatak::adder::Side}::fmt]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.Insts.CoreFmtDebug.fmt
  (self : adder.Side) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | adder.Side.Nonce => core.fmt.Formatter.write_str f (Rust.toStr "Nonce")
  | adder.Side.Commit => core.fmt.Formatter.write_str f (Rust.toStr "Commit")
  | adder.Side.BandNonce => core.fmt.Formatter.write_str f (Rust.toStr "BandNonce")
  | adder.Side.BandCommit =>
    core.fmt.Formatter.write_str f (Rust.toStr "BandCommit")

/-- Trait implementation: [nunatak::adder::{impl core::fmt::Debug for nunatak::adder::Side}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Side.Insts.CoreFmtDebug : core.fmt.Debug adder.Side := {
  fmt := adder.Side.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nunatak::adder::{impl core::marker::StructuralPartialEq for nunatak::adder::Side}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Side.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq adder.Side := {
}

/-- [nunatak::adder::{impl core::cmp::PartialEq<nunatak::adder::Side> for nunatak::adder::Side}::eq]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.Insts.CoreCmpPartialEqSide.eq
  (self : adder.Side) (other : adder.Side) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [nunatak::adder::{impl core::cmp::PartialEq<nunatak::adder::Side> for nunatak::adder::Side}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
impl_def adder.Side.Insts.CoreCmpPartialEqSide : core.cmp.PartialEq adder.Side
  adder.Side := {
  eq := adder.Side.Insts.CoreCmpPartialEqSide.eq
  ne := core.cmp.PartialEq.ne.trait_default
    adder.Side.Insts.CoreCmpPartialEqSide
}

/-- [nunatak::adder::{impl core::cmp::Eq for nunatak::adder::Side}::assert_fields_are_eq]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.Insts.CoreCmpEq.assert_fields_are_eq
  (self : adder.Side) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::adder::{impl core::cmp::Eq for nunatak::adder::Side}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Side.Insts.CoreCmpEq : core.cmp.Eq adder.Side := {
  partialEqInst := adder.Side.Insts.CoreCmpPartialEqSide
  assert_fields_are_eq := adder.Side.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak::adder::{nunatak::adder::Side}::precision]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.precision (self : adder.Side) : Result Std.Usize := do
  match self with
  | adder.Side.Nonce => ok 16#usize
  | adder.Side.Commit => ok 14#usize
  | adder.Side.BandNonce => ok 17#usize
  | adder.Side.BandCommit => ok 16#usize

/-- [nunatak::adder::{nunatak::adder::Side}::top]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.top (self : adder.Side) : Result Std.Usize := do
  match self with
  | adder.Side.Nonce => ok 3#usize
  | adder.Side.Commit => ok 4#usize
  | adder.Side.BandNonce => ok 3#usize
  | adder.Side.BandCommit => ok 4#usize

/-- [nunatak::adder::{nunatak::adder::Side}::width]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.width (self : adder.Side) : Result Std.Usize := do
  let i ← adder.Side.precision self
  let i1 ← adder.Side.top self
  i + i1

/-- [nunatak::adder::{nunatak::adder::Side}::steps]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.steps (self : adder.Side) : Result Std.Usize := do
  let i ← adder.Side.precision self
  i - 3#usize

/-- [nunatak::adder::{nunatak::adder::Side}::openings]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.openings (self : adder.Side) : Result Std.Usize := do
  let i ← adder.Side.steps self
  let i1 ← adder.Side.top self
  i + i1

/-- [nunatak::adder::{nunatak::adder::Side}::dealt]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Side.dealt (self : adder.Side) : Result Std.Usize := do
  let i ← adder.Side.width self
  let i1 ← i - 1#usize
  let i2 ← i1 + 4#usize
  let i3 ← adder.Side.steps self
  i2 + i3

/-- [nunatak::adder::quotient]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.quotient (x : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← i * 2201172575745#u128
  let i2 ← i1 >>> 64#i32
  let estimate ← lift (UScalar.cast .U64 i2)
  let i3 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i4 ← lift (core.num.U64.wrapping_mul estimate i3)
  let rest ← lift (core.num.U64.wrapping_sub x i4)
  let i5 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i6 ← i5 - 1#u64
  let i7 ← lift (core.num.U64.wrapping_sub i6 rest)
  let i8 ← i7 >>> 63#i32
  ok (core.num.U64.wrapping_add estimate i8)

/-- [nunatak::adder::index]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.index (side : adder.Side) (x : Std.U64) : Result Std.U32 := do
  let i ← adder.Side.precision side
  let i1 ← x <<< i
  let i2 ← adder.quotient i1
  ok (UScalar.cast .U32 i2)

/-- [nunatak::adder::{impl core::clone::Clone for nunatak::adder::Planes}::clone]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.Insts.CoreCloneClone.clone
  (self : adder.Planes) : Result adder.Planes := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.words)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.data
  ok { words := i, data := v }

/-- Trait implementation: [nunatak::adder::{impl core::clone::Clone for nunatak::adder::Planes}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Planes.Insts.CoreCloneClone : core.clone.Clone adder.Planes := {
  clone := adder.Planes.Insts.CoreCloneClone.clone
}

/-- [nunatak::adder::{impl core::ops::drop::Drop for nunatak::adder::Planes}::drop]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.Insts.CoreOpsDropDrop.drop
  (self : adder.Planes) : Result adder.Planes := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.data
  ok { self with data := v }

/-- Trait implementation: [nunatak::adder::{impl core::ops::drop::Drop for nunatak::adder::Planes}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Planes.Insts.CoreOpsDropDrop : core.ops.drop.Drop adder.Planes := {
  drop := adder.Planes.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::adder::{nunatak::adder::Planes}::zero]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.zero
  (count : Std.Usize) (words : Std.Usize) : Result adder.Planes := do
  let i ← count * words
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  ok { words, data := v }

/-- [nunatak::adder::{nunatak::adder::Planes}::get]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.get
  (self : adder.Planes) (p : Std.Usize) (w : Std.Usize) : Result Std.U64 := do
  let i ← p * self.words
  let i1 ← i + w
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) 
    self.data i1

/-- [nunatak::adder::{nunatak::adder::Planes}::set]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.set
  (self : adder.Planes) (p : Std.Usize) (w : Std.Usize) (value : Std.U64) :
  Result adder.Planes
  := do
  let i ← p * self.words
  let i1 ← i + w
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.data i1
  let v := index_mut_back value
  ok { self with data := v }

/-- [nunatak::adder::{nunatak::adder::Planes}::count]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.count (self : adder.Planes) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.data
  i / self.words

/-- [nunatak::adder::{nunatak::adder::Planes}::slice]: loop body 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Planes.slice_loop0_loop0.body
  (values : Slice Std.U32) (words : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    adder.Planes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some p =>
    let i ← Slice.index_usize values c
    let i1 ← i >>> p
    let i2 ← lift (i1 &&& 1#u32)
    let bit ← lift (UScalar.cast .U64 i2)
    let i3 ← c % 64#usize
    let i4 ← bit <<< i3
    let i5 ← p * words
    let i6 ← c / 64#usize
    let i7 ← i5 + i6
    let (i8, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        planes.data i7
    let i9 ← lift (i8 ||| i4)
    let v := index_mut_back i9
    ok (cont (iter1, { planes with data := v }))

/-- [nunatak::adder::{nunatak::adder::Planes}::slice]: loop 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Planes.slice_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (words : Std.Usize) (planes : adder.Planes) (c : Std.Usize) :
  Result adder.Planes
  := do
  loop
    (fun (iter1, planes1) => adder.Planes.slice_loop0_loop0.body values words c
      iter1 planes1)
    (iter, planes)

/-- [nunatak::adder::{nunatak::adder::Planes}::slice]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Planes.slice_loop0.body
  (values : Slice Std.U32) (width : Std.Usize) (words : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    adder.Planes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let planes1 ←
      adder.Planes.slice_loop0_loop0 { start := 0#usize, «end» := width }
        values words planes c
    ok (cont (iter1, planes1))

/-- [nunatak::adder::{nunatak::adder::Planes}::slice]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Planes.slice_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (width : Std.Usize) (words : Std.Usize) (planes : adder.Planes) :
  Result adder.Planes
  := do
  loop
    (fun (iter1, planes1) => adder.Planes.slice_loop0.body values width words
      iter1 planes1)
    (iter, planes)

/-- [nunatak::adder::{nunatak::adder::Planes}::slice]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.slice
  (values : Slice Std.U32) (width : Std.Usize) : Result adder.Planes := do
  let i := Slice.len values
  let words ← i / 64#usize
  let planes ← adder.Planes.zero width words
  let i1 := Slice.len values
  adder.Planes.slice_loop0 { start := 0#usize, «end» := i1 } values width words
    planes

/-- [nunatak::adder::{nunatak::adder::Planes}::unslice]: loop body 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Planes.unslice_loop0_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some p =>
    let i1 ← p * i
    let i2 ← c / 64#usize
    let i3 ← i1 + i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i3
    let i5 ← c % 64#usize
    let i6 ← i4 >>> i5
    let i7 ← lift (i6 &&& 1#u64)
    let i8 ← lift (UScalar.cast .U32 i7)
    let i9 ← i8 <<< p
    let (i10, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values c
    let i11 ← lift (i10 ||| i9)
    let values1 := index_mut_back i11
    ok (cont (iter1, values1))

/-- [nunatak::adder::{nunatak::adder::Planes}::unslice]: loop 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Planes.unslice_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (values : alloc.vec.Vec Std.U32) (c : Std.Usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => adder.Planes.unslice_loop0_loop0.body i v c iter1
      values1)
    (iter, values)

/-- [nunatak::adder::{nunatak::adder::Planes}::unslice]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Planes.unslice_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let values1 ←
      adder.Planes.unslice_loop0_loop0 { start := 0#usize, «end» := count } i v
        values c
    ok (cont (iter1, values1))

/-- [nunatak::adder::{nunatak::adder::Planes}::unslice]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Planes.unslice_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (count : Std.Usize)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values1) => adder.Planes.unslice_loop0.body i v count iter1
      values1)
    (iter, values)

/-- [nunatak::adder::{nunatak::adder::Planes}::unslice]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.unslice
  (self : adder.Planes) : Result (alloc.vec.Vec Std.U32) := do
  let count ← adder.Planes.count self
  let i ← 64#usize * self.words
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := alloc.vec.Vec.len values
  adder.Planes.unslice_loop0 { start := 0#usize, «end» := i1 } self.words
    self.data count values

/-- [nunatak::adder::{nunatak::adder::Planes}::draw]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Planes.draw_loop.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (stream : mldsa.keccak.Stream) (b : Array Std.U8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × mldsa.keccak.Stream × (Array Std.U8 8#usize)) ((alloc.vec.Vec
    Std.U64) × mldsa.keccak.Stream × (Array Std.U8 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, stream, b))
  | some i =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let b1 := to_slice_mut_back s1
    let i1 ← lift (core.num.U64.from_le_bytes b1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let v1 := index_mut_back i1
    ok (cont (iter1, v1, stream1, b1))

/-- [nunatak::adder::{nunatak::adder::Planes}::draw]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Planes.draw_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (stream : mldsa.keccak.Stream) (b : Array Std.U8 8#usize) :
  Result ((alloc.vec.Vec Std.U64) × mldsa.keccak.Stream × (Array Std.U8
    8#usize))
  := do
  loop
    (fun (iter1, v1, stream1, b1) => adder.Planes.draw_loop.body iter1 v1
      stream1 b1)
    (iter, v, stream, b)

/-- [nunatak::adder::{nunatak::adder::Planes}::draw]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.draw
  (self : adder.Planes) (stream : mldsa.keccak.Stream) (first : Std.Usize)
  (count : Std.Usize) :
  Result (adder.Planes × mldsa.keccak.Stream)
  := do
  let b := Array.repeat 8#usize 0#u8
  let i ← first * self.words
  let i1 ← first + count
  let i2 ← i1 * self.words
  let (v, stream1, b1) ←
    adder.Planes.draw_loop { start := i, «end» := i2 } self.data stream b
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) b1
  ok ({ self with data := v }, stream1)

/-- [nunatak::adder::{nunatak::adder::Planes}::put]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Planes.put_loop.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak::adder::{nunatak::adder::Planes}::put]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Planes.put_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => adder.Planes.put_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak::adder::{nunatak::adder::Planes}::put]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.put
  (self : adder.Planes) (first : Std.Usize) (count : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← first * self.words
  let i1 ← first + count
  let i2 ← i1 * self.words
  adder.Planes.put_loop { start := i, «end» := i2 } self.data out

/-- [nunatak::adder::{nunatak::adder::Planes}::take]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Planes.take_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) (place : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.Usize) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let b := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let i1 ← place + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := place, «end» := i1 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let b1 := to_slice_mut_back s2
    let i2 ← lift (core.num.U64.from_le_bytes b1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        i
    let place1 ← place + 8#usize
    let v1 := index_mut_back i2
    ok (cont (iter1, v1, place1))

/-- [nunatak::adder::{nunatak::adder::Planes}::take]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Planes.take_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (bytes : Slice Std.U8) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1, place1) => adder.Planes.take_loop.body bytes iter1 v1
      place1)
    (iter, v, place)

/-- [nunatak::adder::{nunatak::adder::Planes}::take]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Planes.take
  (self : adder.Planes) (first : Std.Usize) (count : Std.Usize)
  (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result ((Option Std.Usize) × adder.Planes)
  := do
  let i ← 8#usize * count
  let i1 ← i * self.words
  let «end» ← «at» + i1
  let i2 := Slice.len bytes
  if «end» > i2
  then ok (none, self)
  else
    let i3 ← first * self.words
    let i4 ← first + count
    let i5 ← i4 * self.words
    let v ←
      adder.Planes.take_loop { start := i3, «end» := i5 } self.data bytes «at»
    ok (some «end», { self with data := v })

/-- [nunatak::adder::{nunatak::adder::Draw}::first]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Draw.first
  (side : adder.Side) (words : Std.Usize) (stream : mldsa.keccak.Stream) :
  Result (adder.Draw × mldsa.keccak.Stream)
  := do
  let b ← adder.Side.precision side
  let width ← adder.Side.width side
  let p ← adder.Planes.zero width words
  let p1 ← adder.Planes.zero 4#usize words
  let p2 ← adder.Planes.zero b words
  let p3 ← adder.Planes.zero b words
  let i ← width - 1#usize
  let (p4, stream1) ← adder.Planes.draw p stream 1#usize i
  let (p5, stream2) ← adder.Planes.draw p1 stream1 0#usize 4#usize
  let i1 ← b - 3#usize
  let (p6, stream3) ← adder.Planes.draw p2 stream2 3#usize i1
  let i2 ← b - 3#usize
  let (p7, stream4) ← adder.Planes.draw p3 stream3 3#usize i2
  ok ({ carry := p4, product := p5, mask := p6, masked := p7 }, stream4)

/-- [nunatak::adder::{nunatak::adder::Draw}::second]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Draw.second
  (side : adder.Side) (words : Std.Usize) (stream : mldsa.keccak.Stream) :
  Result (adder.Planes × mldsa.keccak.Stream)
  := do
  let i ← adder.Side.precision side
  let mask ← adder.Planes.zero i words
  let i1 ← adder.Side.steps side
  adder.Planes.draw mask stream 3#usize i1

/-- [nunatak::adder::{nunatak::adder::Dealt}::encode]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Dealt.encode
  (self : adder.Dealt) (side : adder.Side) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← adder.Side.width side
  let i1 ← i - 1#usize
  let out1 ← adder.Planes.put self.carry 1#usize i1 out
  let out2 ← adder.Planes.put self.product 0#usize 4#usize out1
  let i2 ← adder.Side.steps side
  adder.Planes.put self.masked 3#usize i2 out2

/-- [nunatak::adder::{nunatak::adder::Dealt}::decode]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Dealt.decode
  (side : adder.Side) (words : Std.Usize) (bytes : Slice Std.U8)
  («at» : Std.Usize) :
  Result (Option (adder.Dealt × Std.Usize))
  := do
  let i ← adder.Side.width side
  let p ← adder.Planes.zero i words
  let p1 ← adder.Planes.zero 4#usize words
  let i1 ← adder.Side.precision side
  let p2 ← adder.Planes.zero i1 words
  let i2 ← adder.Side.width side
  let i3 ← i2 - 1#usize
  let (o, p3) ← adder.Planes.take p 1#usize i3 bytes «at»
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o1, p4) ← adder.Planes.take p1 0#usize 4#usize bytes val
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i4 ← adder.Side.steps side
      let (o2, p5) ← adder.Planes.take p2 3#usize i4 bytes val1
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (some ({ carry := p3, product := p4, masked := p5 }, val2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (adder.Dealt × Std.Usize) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (adder.Dealt × Std.Usize) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (adder.Dealt × Std.Usize) residual

/-- [nunatak::adder::{nunatak::adder::Dealt}::bytes]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Dealt.bytes
  (side : adder.Side) (words : Std.Usize) : Result Std.Usize := do
  let i ← 8#usize * words
  let i1 ← adder.Side.dealt side
  i * i1

/-- [nunatak::adder::majority]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.majority
  (x : Std.U64) (y : Std.U64) (z : Std.U64) : Result Std.U64 := do
  let i ← lift (x &&& y)
  let i1 ← lift (x ^^^ y)
  let i2 ← lift (z &&& i1)
  ok (i ^^^ i2)

/-- [nunatak::adder::sum_word]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.sum_word_loop.body
  (ia : adder.Planes) (ib : adder.Planes) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (carry : adder.Planes)
  (a : adder.Planes) (k : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes ×
    adder.Planes × Std.U64) (adder.Planes × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (carry, a))
  | some i =>
    let carry1 ← adder.Planes.set carry i w k
    let i1 ← adder.Planes.get ia i w
    let i2 ← adder.Planes.get ib i w
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← lift (i3 ^^^ k)
    let a1 ← adder.Planes.set a i w i4
    let i5 ← adder.Planes.get ia i w
    let i6 ← adder.Planes.get ib i w
    let k1 ← adder.majority i5 i6 k
    ok (cont (iter1, carry1, a1, k1))

/-- [nunatak::adder::sum_word]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.sum_word_loop
  (iter : core.ops.range.Range Std.Usize) (ia : adder.Planes)
  (ib : adder.Planes) (w : Std.Usize) (carry : adder.Planes) (a : adder.Planes)
  (k : Std.U64) :
  Result (adder.Planes × adder.Planes)
  := do
  loop
    (fun (iter1, carry1, a1, k1) => adder.sum_word_loop.body ia ib w iter1
      carry1 a1 k1)
    (iter, carry, a, k)

/-- [nunatak::adder::sum_word]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.sum_word
  (side : adder.Side) (ia : adder.Planes) (ib : adder.Planes) (w : Std.Usize)
  (carry : adder.Planes) (a : adder.Planes) :
  Result (adder.Planes × adder.Planes)
  := do
  let i ← adder.Side.width side
  adder.sum_word_loop { start := 0#usize, «end» := i } ia ib w carry a 0#u64

/-- [nunatak::adder::products_of]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.products_of
  (a0 : Std.U64) (a1 : Std.U64) (a2 : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← lift (a0 &&& a1)
  let i1 ← lift (a0 &&& a2)
  let i2 ← lift (a1 &&& a2)
  let i3 ← lift (a0 &&& a1)
  let i4 ← lift (i3 &&& a2)
  ok (Array.make 4#usize [ i, i1, i2, i4 ])

/-- [nunatak::adder::deal]: loop body 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.deal_loop0_loop0.body
  (first : adder.Draw) (carry : adder.Planes) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    (adder.Draw × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, p))
  | some i =>
    let i1 ← adder.Planes.get carry i w
    let i2 ← adder.Planes.get first.carry i w
    let i3 ← lift (i1 ^^^ i2)
    let p1 ← adder.Planes.set p i w i3
    ok (cont (iter1, p1))

/-- [nunatak::adder::deal]: loop 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.deal_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (first : adder.Draw)
  (carry : adder.Planes) (p : adder.Planes) (w : Std.Usize) :
  Result (adder.Draw × adder.Planes)
  := do
  loop
    (fun (iter1, p1) => adder.deal_loop0_loop0.body first carry w iter1 p1)
    (iter, p)

/-- [nunatak::adder::deal]: loop body 2:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.deal_loop0_loop1.body
  (first : adder.Draw) (w : Std.Usize) (products : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (p : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    (adder.Draw × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, p))
  | some p1 =>
    let i ← Array.index_usize products p1
    let i1 ← adder.Planes.get first.product p1 w
    let i2 ← lift (i ^^^ i1)
    let p2 ← adder.Planes.set p p1 w i2
    ok (cont (iter1, p2))

/-- [nunatak::adder::deal]: loop 2:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.deal_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (first : adder.Draw)
  (p : adder.Planes) (w : Std.Usize) (products : Array Std.U64 4#usize) :
  Result (adder.Draw × adder.Planes)
  := do
  loop
    (fun (iter1, p1) => adder.deal_loop0_loop1.body first w products iter1 p1)
    (iter, p)

/-- [nunatak::adder::deal]: loop body 3:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.deal_loop0_loop2.body
  (first : adder.Draw) (mask2 : adder.Planes) (a : adder.Planes)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize) (p : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    (adder.Draw × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, p))
  | some i =>
    let i1 ← adder.Planes.get first.mask i w
    let i2 ← adder.Planes.get mask2 i w
    let m ← lift (i1 ^^^ i2)
    let i3 ← adder.Planes.get a i w
    let i4 ← lift (m &&& i3)
    let i5 ← adder.Planes.get first.masked i w
    let i6 ← lift (i4 ^^^ i5)
    let p1 ← adder.Planes.set p i w i6
    ok (cont (iter1, p1))

/-- [nunatak::adder::deal]: loop 3:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.deal_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (first : adder.Draw)
  (mask2 : adder.Planes) (a : adder.Planes) (p : adder.Planes) (w : Std.Usize)
  :
  Result (adder.Draw × adder.Planes)
  := do
  loop
    (fun (iter1, p1) => adder.deal_loop0_loop2.body first mask2 a w iter1 p1)
    (iter, p)

/-- [nunatak::adder::deal]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.deal_loop0.body
  (side : adder.Side) (words : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (ib : adder.Planes) (mask2 : adder.Planes)
  (iter : core.ops.range.Range Std.Usize) (first : adder.Draw)
  (carry : adder.Planes) (a : adder.Planes) (p : adder.Planes)
  (p1 : adder.Planes) (p2 : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Draw ×
    adder.Planes × adder.Planes × adder.Planes × adder.Planes × adder.Planes)
    (adder.Planes × adder.Planes × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, p1, p2))
  | some w =>
    let (carry1, a1) ← adder.sum_word side { words, data := v } ib w carry a
    let i ← adder.Side.width side
    let (first1, p3) ←
      adder.deal_loop0_loop0 { start := 1#usize, «end» := i } first carry1 p w
    let i1 ← adder.Planes.get a1 0#usize w
    let i2 ← adder.Planes.get a1 1#usize w
    let i3 ← adder.Planes.get a1 2#usize w
    let products ← adder.products_of i1 i2 i3
    let (first2, p4) ←
      adder.deal_loop0_loop1 { start := 0#usize, «end» := 4#usize } first1 p1 w
        products
    let i4 ← adder.Side.precision side
    let (first3, p5) ←
      adder.deal_loop0_loop2 { start := 3#usize, «end» := i4 } first2 mask2 a1
        p2 w
    ok (cont (iter1, first3, carry1, a1, p3, p4, p5))

/-- [nunatak::adder::deal]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (side : adder.Side)
  (words : Std.Usize) (v : alloc.vec.Vec Std.U64) (ib : adder.Planes)
  (first : adder.Draw) (mask2 : adder.Planes) (carry : adder.Planes)
  (a : adder.Planes) (p : adder.Planes) (p1 : adder.Planes) (p2 : adder.Planes)
  :
  Result (adder.Planes × adder.Planes × adder.Planes)
  := do
  loop
    (fun (iter1, first1, carry1, a1, p3, p4, p5) => adder.deal_loop0.body side
      words v ib mask2 iter1 first1 carry1 a1 p3 p4 p5)
    (iter, first, carry, a, p, p1, p2)

/-- [nunatak::adder::deal]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.deal
  (side : adder.Side) (ia : adder.Planes) (ib : adder.Planes)
  (first : adder.Draw) (mask2 : adder.Planes) :
  Result adder.Dealt
  := do
  let i ← adder.Side.width side
  let carry ← adder.Planes.zero i ia.words
  let i1 ← adder.Side.width side
  let a ← adder.Planes.zero i1 ia.words
  let i2 ← adder.Side.width side
  let p ← adder.Planes.zero i2 ia.words
  let p1 ← adder.Planes.zero 4#usize ia.words
  let i3 ← adder.Side.precision side
  let p2 ← adder.Planes.zero i3 ia.words
  let (p3, p4, p5) ←
    adder.deal_loop0 { start := 0#usize, «end» := ia.words } side ia.words
      ia.data ib first mask2 carry a p p1 p2
  ok { carry := p3, product := p4, masked := p5 }

/-- [nunatak::adder::{nunatak::adder::Shares}::first]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Shares.first_loop.body
  (v : alloc.vec.Vec Std.U64) (draw1 : adder.Draw)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (adder.Draw × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (draw1, v1))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        draw1.carry.data i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i
    let i3 ← lift (i1 ^^^ i2)
    let v2 := index_mut_back i3
    ok (cont (iter1, v2))

/-- [nunatak::adder::{nunatak::adder::Shares}::first]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Shares.first_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (draw1 : adder.Draw) (v1 : alloc.vec.Vec Std.U64) :
  Result (adder.Draw × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v2) => adder.Shares.first_loop.body v draw1 iter1 v2)
    (iter, v1)

/-- [nunatak::adder::{nunatak::adder::Shares}::first]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Shares.first
  (side : adder.Side) (ia : adder.Planes) (draw1 : adder.Draw) :
  Result adder.Shares
  := do
  let i ← adder.Side.width side
  let a ← adder.Planes.zero i ia.words
  let i1 := alloc.vec.Vec.len a.data
  let (draw2, v) ←
    adder.Shares.first_loop { start := 0#usize, «end» := i1 } ia.data draw1
      a.data
  let p ← adder.Planes.Insts.CoreCloneClone.clone draw2.product
  let p1 ← adder.Planes.Insts.CoreCloneClone.clone draw2.mask
  let p2 ← adder.Planes.Insts.CoreCloneClone.clone draw2.masked
  ok { a := { a with data := v }, product := p, mask := p1, masked := p2 }

/-- [nunatak::adder::{nunatak::adder::Shares}::second]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Shares.second_loop.body
  (v : alloc.vec.Vec Std.U64) (dealt : adder.Dealt)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (adder.Dealt × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dealt, v1))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        dealt.carry.data i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i
    let i3 ← lift (i1 ^^^ i2)
    let v2 := index_mut_back i3
    ok (cont (iter1, v2))

/-- [nunatak::adder::{nunatak::adder::Shares}::second]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Shares.second_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (dealt : adder.Dealt) (v1 : alloc.vec.Vec Std.U64) :
  Result (adder.Dealt × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v2) => adder.Shares.second_loop.body v dealt iter1 v2)
    (iter, v1)

/-- [nunatak::adder::{nunatak::adder::Shares}::second]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Shares.second
  (side : adder.Side) (ib : adder.Planes) (dealt : adder.Dealt)
  (mask2 : adder.Planes) :
  Result adder.Shares
  := do
  let i ← adder.Side.width side
  let a ← adder.Planes.zero i ib.words
  let i1 := alloc.vec.Vec.len a.data
  let (dealt1, v) ←
    adder.Shares.second_loop { start := 0#usize, «end» := i1 } ib.data dealt
      a.data
  let p ← adder.Planes.Insts.CoreCloneClone.clone dealt1.product
  let p1 ← adder.Planes.Insts.CoreCloneClone.clone mask2
  let p2 ← adder.Planes.Insts.CoreCloneClone.clone dealt1.masked
  ok { a := { a with data := v }, product := p, mask := p1, masked := p2 }

/-- [nunatak::adder::{nunatak::adder::Shares}::monomial]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Shares.monomial
  (self : adder.Shares) (s : Std.Usize) (w : Std.Usize) : Result Std.U64 := do
  match s.val with
  | 1 => adder.Planes.get self.a 0#usize w
  | 2 => adder.Planes.get self.a 1#usize w
  | 3 => adder.Planes.get self.product 0#usize w
  | 4 => adder.Planes.get self.a 2#usize w
  | 5 => adder.Planes.get self.product 1#usize w
  | 6 => adder.Planes.get self.product 2#usize w
  | _ => adder.Planes.get self.product 3#usize w

/-- [nunatak::adder::FIRST_CARRY]
    Source: 'nunatak/src/adder.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.adder.FIRST_CARRY : Array Std.U8 8#usize :=
  Array.make 8#usize [
    0#u8, 128#u8, 64#u8, 224#u8, 16#u8, 152#u8, 84#u8, 254#u8
    ]

/-- [nunatak::adder::coefficient]: loop body 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.coefficient_loop0_loop0.body
  (r : adder.Planes) (w : Std.Usize) (rho : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (equal : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done equal)
  | some j =>
    let bit ← adder.Planes.get r j w
    let i ← rho >>> j
    let i1 ← lift (i &&& 1#usize)
    let bit1 ← if i1 = 1#usize
               then ok bit
               else ok (~~~ bit)
    let equal1 ← lift (equal &&& bit1)
    ok (cont (iter1, equal1))

/-- [nunatak::adder::coefficient]: loop 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.coefficient_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (r : adder.Planes) (w : Std.Usize)
  (rho : Std.Usize) (equal : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, equal1) => adder.coefficient_loop0_loop0.body r w rho iter1
      equal1)
    (iter, equal)

/-- [nunatak::adder::coefficient]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.coefficient_loop0.body
  (r : adder.Planes) (w : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some rho =>
    let equal ← lift (~~~ 0#u64)
    let equal1 ←
      adder.coefficient_loop0_loop0 { start := 0#usize, «end» := 3#usize } r w
        rho equal
    let i ← Array.index_usize adder.FIRST_CARRY rho
    let i1 ← i >>> s
    let i2 ← lift (i1 &&& 1#u8)
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_sub 0#u64 i3)
    let i5 ← lift (equal1 &&& i4)
    let c1 ← lift (c ^^^ i5)
    ok (cont (iter1, c1))

/-- [nunatak::adder::coefficient]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.coefficient_loop0
  (iter : core.ops.range.Range Std.Usize) (r : adder.Planes) (w : Std.Usize)
  (s : Std.Usize) (c : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, c1) => adder.coefficient_loop0.body r w s iter1 c1)
    (iter, c)

/-- [nunatak::adder::coefficient]:
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.coefficient
  (r : adder.Planes) (w : Std.Usize) (s : Std.Usize) : Result Std.U64 := do
  adder.coefficient_loop0 { start := 0#usize, «end» := 8#usize } r w s 0#u64

/-- [nunatak::adder::{impl core::ops::drop::Drop for nunatak::adder::Evaluator}::drop]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.Insts.CoreOpsDropDrop.drop
  (self : adder.Evaluator) : Result adder.Evaluator := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.carry
  ok { self with carry := v }

/-- Trait implementation: [nunatak::adder::{impl core::ops::drop::Drop for nunatak::adder::Evaluator}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Evaluator.Insts.CoreOpsDropDrop : core.ops.drop.Drop adder.Evaluator
  := {
  drop := adder.Evaluator.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::adder::{nunatak::adder::Evaluator}::new]: loop body 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Evaluator.new_loop0_loop0.body
  (shares : adder.Shares) (words : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (carry : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carry)
  | some s =>
    let i ← adder.coefficient { words, data := v } w s
    let i1 ← adder.Shares.monomial shares s w
    let i2 ← lift (i &&& i1)
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        carry w
    let i4 ← lift (i3 ^^^ i2)
    let carry1 := index_mut_back i4
    ok (cont (iter1, carry1))

/-- [nunatak::adder::{nunatak::adder::Evaluator}::new]: loop 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Evaluator.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (shares : adder.Shares)
  (words : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (carry : alloc.vec.Vec Std.U64) (w : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, carry1) => adder.Evaluator.new_loop0_loop0.body shares words v
      w iter1 carry1)
    (iter, carry)

/-- [nunatak::adder::{nunatak::adder::Evaluator}::new]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Evaluator.new_loop0.body
  (shares : adder.Shares) (words : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (carry : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done carry)
  | some w =>
    let carry1 ←
      adder.Evaluator.new_loop0_loop0 { start := 1#usize, «end» := 8#usize }
        shares words v carry w
    ok (cont (iter1, carry1))

/-- [nunatak::adder::{nunatak::adder::Evaluator}::new]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Evaluator.new_loop0
  (iter : core.ops.range.Range Std.Usize) (shares : adder.Shares)
  (words : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (carry : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, carry1) => adder.Evaluator.new_loop0.body shares words v iter1
      carry1)
    (iter, carry)

/-- [nunatak::adder::{nunatak::adder::Evaluator}::new]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.new
  (side : adder.Side) (first : Bool) (shares : adder.Shares) (r : adder.Planes)
  :
  Result adder.Evaluator
  := do
  let carry ← alloc.vec.from_elem core.clone.CloneU64 0#u64 r.words
  let carry1 ←
    adder.Evaluator.new_loop0 { start := 0#usize, «end» := r.words } shares
      r.words r.data carry
  let i ← adder.Side.openings side
  let p ← adder.Planes.zero i r.words
  ok { side, first, shares, r, carry := carry1, opened := p, done := 0#usize }

/-- [nunatak::adder::{nunatak::adder::Evaluator}::done]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.impl.done (self : adder.Evaluator) : Result Std.Usize := do
  ok self.done

/-- [nunatak::adder::{nunatak::adder::Evaluator}::share]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Evaluator.share_loop.body
  (s : adder.Side) (s1 : adder.Shares) (words : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64) (i : Std.Usize)
  (steps : Std.Usize) (iter : core.ops.range.Range Std.Usize) (b : Bool)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let (b1, iter2, i1) ←
      if i < steps
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            v1 w
        let i3 ← 3#usize + i
        let i4 ← adder.Planes.get s1.mask i3 w
        let i5 ← lift (i2 ^^^ i4)
        ok (b, iter1, i5)
      else
        do
        let i2 ← adder.Side.precision s
        let i3 ← i2 + i
        let i4 ← i3 - steps
        let constant ←
          if b
          then adder.Planes.get { words, data := v } i4 w
          else ok 0#u64
        let i5 ← adder.Planes.get s1.a i4 w
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
            v1 w
        let i7 ← lift (i5 ^^^ i6)
        let i8 ← lift (i7 ^^^ constant)
        ok (b, iter1, i8)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out w
    let out1 := index_mut_back i1
    ok (cont (iter2, b1, out1))

/-- [nunatak::adder::{nunatak::adder::Evaluator}::share]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Evaluator.share_loop
  (iter : core.ops.range.Range Std.Usize) (s : adder.Side) (b : Bool)
  (s1 : adder.Shares) (words : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U64) (i : Std.Usize) (steps : Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, b1, out1) => adder.Evaluator.share_loop.body s s1 words v v1 i
      steps iter1 b1 out1)
    (iter, b, out)

/-- [nunatak::adder::{nunatak::adder::Evaluator}::share]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.share
  (self : adder.Evaluator) : Result (alloc.vec.Vec Std.U64) := do
  let steps ← adder.Side.steps self.side
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 self.r.words
  adder.Evaluator.share_loop { start := 0#usize, «end» := self.r.words }
    self.side self.first self.shares self.r.words self.r.data self.carry
    self.done steps out

/-- [nunatak::adder::{nunatak::adder::Evaluator}::next_carry]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.next_carry
  (self : adder.Evaluator) (w : Std.Usize) (value : Std.U64) :
  Result Std.U64
  := do
  let steps ← adder.Side.steps self.side
  let i ← lift (UScalar.cast_fromBool .U64 self.first)
  let mine ← lift (core.num.U64.wrapping_sub 0#u64 i)
  if self.done < steps
  then
    let i1 ← 3#usize + self.done
    let ri ← adder.Planes.get self.r i1 w
    let i2 ← lift (ri ^^^ value)
    let i3 ← adder.Planes.get self.shares.a i1 w
    let i4 ← lift (i2 &&& i3)
    let i5 ← adder.Planes.get self.shares.mask i1 w
    let i6 ← lift (ri &&& i5)
    let i7 ← lift (i4 ^^^ i6)
    let i8 ← adder.Planes.get self.shares.masked i1 w
    let i9 ← lift (i7 ^^^ i8)
    let i10 ← lift (mine &&& ri)
    let i11 ← lift (i10 &&& value)
    ok (i9 ^^^ i11)
  else
    let i1 ← adder.Side.precision self.side
    let i2 ← i1 + self.done
    let i3 ← i2 - steps
    let i4 ← adder.Planes.get self.r i3 w
    let t ← lift (value ^^^ i4)
    let i5 ← lift (mine &&& t)
    let i6 ← adder.Planes.get self.r i3 w
    let i7 ← lift (i5 &&& i6)
    let i8 ← lift (~~~ t)
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.carry w
    let i10 ← lift (i8 &&& i9)
    ok (i7 ^^^ i10)

/-- [nunatak::adder::{nunatak::adder::Evaluator}::open]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Evaluator.open_loop.body
  (s : adder.Side) (b : Bool) (s1 : adder.Shares) (words : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (i : Std.Usize) (other : Slice Std.U64)
  (own : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64)
  (p : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × adder.Planes) ((alloc.vec.Vec Std.U64) × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, p))
  | some w =>
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) own
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2 w
    let i2 ← Slice.index_usize other w
    let value ← lift (i1 ^^^ i2)
    let p1 ← adder.Planes.set p i w value
    let i3 ←
      adder.Evaluator.next_carry
        {
          side := s,
          first := b,
          shares := s1,
          r := { words, data := v },
          carry := v1,
          opened := p1,
          done := i
        } w value
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 w
    let v3 := index_mut_back i3
    ok (cont (iter1, v3, p1))

/-- [nunatak::adder::{nunatak::adder::Evaluator}::open]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Evaluator.open_loop
  (iter : core.ops.range.Range Std.Usize) (s : adder.Side) (b : Bool)
  (s1 : adder.Shares) (words : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U64) (p : adder.Planes) (i : Std.Usize)
  (other : Slice Std.U64) (own : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result ((alloc.vec.Vec Std.U64) × adder.Planes)
  := do
  loop
    (fun (iter1, v2, p1) => adder.Evaluator.open_loop.body s b s1 words v i
      other own iter1 v2 p1)
    (iter, v1, p)

/-- [nunatak::adder::{nunatak::adder::Evaluator}::open]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.open
  (self : adder.Evaluator) (other : Slice Std.U64) :
  Result (Bool × adder.Evaluator)
  := do
  let i := Slice.len other
  if i != self.r.words
  then ok (false, self)
  else
    let i1 ← adder.Side.openings self.side
    if self.done = i1
    then ok (false, self)
    else
      let v ← adder.Evaluator.share self
      let own ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
      let (v1, p) ←
        adder.Evaluator.open_loop { start := 0#usize, «end» := self.r.words }
          self.side self.first self.shares self.r.words self.r.data self.carry
          self.opened self.done other own
      let i2 ← self.done + 1#usize
      ok (true, { self with carry := v1, opened := p, done := i2 })

/-- [nunatak::adder::{nunatak::adder::Evaluator}::output]: loop body 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Evaluator.output_loop0_loop0.body
  (p : adder.Planes) (steps : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    adder.Planes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← steps + j
    let i1 ← adder.Planes.get p i w
    let out1 ← adder.Planes.set out j w i1
    ok (cont (iter1, out1))

/-- [nunatak::adder::{nunatak::adder::Evaluator}::output]: loop 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Evaluator.output_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : adder.Planes)
  (steps : Std.Usize) (out : adder.Planes) (j : Std.Usize) :
  Result adder.Planes
  := do
  loop
    (fun (iter1, out1) => adder.Evaluator.output_loop0_loop0.body p steps j
      iter1 out1)
    (iter, out)

/-- [nunatak::adder::{nunatak::adder::Evaluator}::output]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Evaluator.output_loop0.body
  (self : adder.Evaluator) (p : adder.Planes) (steps : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes)
    adder.Planes)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      adder.Evaluator.output_loop0_loop0
        { start := 0#usize, «end» := self.r.words } p steps out j
    ok (cont (iter1, out1))

/-- [nunatak::adder::{nunatak::adder::Evaluator}::output]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Evaluator.output_loop0
  (self : adder.Evaluator) (iter : core.ops.range.Range Std.Usize)
  (p : adder.Planes) (steps : Std.Usize) (out : adder.Planes) :
  Result adder.Planes
  := do
  loop
    (fun (iter1, out1) => adder.Evaluator.output_loop0.body self p steps iter1
      out1)
    (iter, out)

/-- [nunatak::adder::{nunatak::adder::Evaluator}::output]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.output (self : adder.Evaluator) : Result adder.Planes := do
  let steps ← adder.Side.steps self.side
  let top ← adder.Side.top self.side
  let out ← adder.Planes.zero top self.r.words
  adder.Evaluator.output_loop0 self { start := 0#usize, «end» := top }
    self.opened steps out

/-- [nunatak::adder::{nunatak::adder::Evaluator}::opened]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.impl.opened
  (self : adder.Evaluator) : Result adder.Planes := do
  ok self.opened

/-- [nunatak::adder::{nunatak::adder::Evaluator}::shares]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.impl.shares
  (self : adder.Evaluator) : Result adder.Shares := do
  ok self.shares

/-- [nunatak::adder::{nunatak::adder::Evaluator}::r]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Evaluator.impl.r (self : adder.Evaluator) : Result adder.Planes := do
  ok self.r

/-- [nunatak::adder::{impl core::clone::Clone for nunatak::adder::Proof}::clone]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Proof.Insts.CoreCloneClone.clone
  (self : adder.Proof) : Result adder.Proof := do
  ok self

/-- Trait implementation: [nunatak::adder::{impl core::clone::Clone for nunatak::adder::Proof}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Proof.Insts.CoreCloneClone : core.clone.Clone adder.Proof := {
  clone := adder.Proof.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak::adder::{impl core::marker::Copy for nunatak::adder::Proof}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Proof.Insts.CoreMarkerCopy : core.marker.Copy adder.Proof := {
  cloneInst := adder.Proof.Insts.CoreCloneClone
}

/-- [nunatak::adder::{impl core::fmt::Debug for nunatak::adder::Proof}::fmt]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Proof.Insts.CoreFmtDebug.fmt
  (self : adder.Proof) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | adder.Proof.Dealer => core.fmt.Formatter.write_str f (Rust.toStr "Dealer")
  | adder.Proof.First => core.fmt.Formatter.write_str f (Rust.toStr "First")

/-- Trait implementation: [nunatak::adder::{impl core::fmt::Debug for nunatak::adder::Proof}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Proof.Insts.CoreFmtDebug : core.fmt.Debug adder.Proof := {
  fmt := adder.Proof.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nunatak::adder::{impl core::marker::StructuralPartialEq for nunatak::adder::Proof}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Proof.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq adder.Proof := {
}

/-- [nunatak::adder::{impl core::cmp::PartialEq<nunatak::adder::Proof> for nunatak::adder::Proof}::eq]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Proof.Insts.CoreCmpPartialEqProof.eq
  (self : adder.Proof) (other : adder.Proof) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [nunatak::adder::{impl core::cmp::PartialEq<nunatak::adder::Proof> for nunatak::adder::Proof}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
impl_def adder.Proof.Insts.CoreCmpPartialEqProof : core.cmp.PartialEq
  adder.Proof adder.Proof := {
  eq := adder.Proof.Insts.CoreCmpPartialEqProof.eq
  ne := core.cmp.PartialEq.ne.trait_default
    adder.Proof.Insts.CoreCmpPartialEqProof
}

/-- [nunatak::adder::{impl core::cmp::Eq for nunatak::adder::Proof}::assert_fields_are_eq]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Proof.Insts.CoreCmpEq.assert_fields_are_eq
  (self : adder.Proof) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::adder::{impl core::cmp::Eq for nunatak::adder::Proof}]
    Source: 'nunatak/src/adder.rs' -/
@[reducible]
def _root_.nunatak.adder.Proof.Insts.CoreCmpEq : core.cmp.Eq adder.Proof := {
  partialEqInst := adder.Proof.Insts.CoreCmpPartialEqProof
  assert_fields_are_eq := adder.Proof.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak::adder::shape]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.shape_loop.body
  (iter : core.ops.range.Range Std.Usize) (products : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done products)
  | some j =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        products j
    let products1 := index_mut_back 3#u32
    ok (cont (iter1, products1))

/-- [nunatak::adder::shape]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.shape_loop
  (iter : core.ops.range.Range Std.Usize) (products : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, products1) => adder.shape_loop.body iter1 products1)
    (iter, products)

/-- [nunatak::adder::shape]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.shape
  (side : adder.Side) (proof1 : adder.Proof) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let b ← adder.Proof.Insts.CoreCmpPartialEqProof.eq proof1 adder.Proof.Dealer
  if b
  then
    let i ← adder.Side.dealt side
    alloc.vec.from_elem core.clone.CloneU32 2#u32 i
  else
    let i ← adder.Side.openings side
    let products ← alloc.vec.from_elem core.clone.CloneU32 2#u32 i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        products 0#usize
    let i1 ← adder.Side.steps side
    let i2 ← adder.Side.openings side
    let products1 := index_mut_back 7#u32
    adder.shape_loop { start := i1, «end» := i2 } products1

/-- [nunatak::adder::{nunatak::adder::Part}::new]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.Part.new_loop.body
  (products : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (slots : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        products j
    let i1 ← lift (UScalar.cast .Usize i)
    let slots1 ← slots + i1
    ok (cont (iter1, slots1))

/-- [nunatak::adder::{nunatak::adder::Part}::new]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.Part.new_loop
  (iter : core.ops.range.Range Std.Usize) (products : alloc.vec.Vec Std.U32)
  (slots : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, slots1) => adder.Part.new_loop.body products iter1 slots1)
    (iter, slots)

/-- [nunatak::adder::{nunatak::adder::Part}::new]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.Part.new
  (side : adder.Side) (proof1 : adder.Proof) (words : Std.Usize) :
  Result adder.Part
  := do
  let products ← adder.shape side proof1
  let i := alloc.vec.Vec.len products
  let slots ←
    adder.Part.new_loop { start := 0#usize, «end» := i } products 0#usize
  let p ← adder.Planes.zero slots words
  let i1 := alloc.vec.Vec.len products
  let p1 ← adder.Planes.zero i1 words
  ok { factors := p, linear := p1 }

/-- [nunatak::adder::product_relation]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.product_relation
  (part : adder.Part) (relation : Std.Usize) (w : Std.Usize) (y : Std.U64)
  (z : Std.U64) (x : Std.U64) (v_side : Bool) :
  Result adder.Part
  := do
  let p ←
    if v_side
    then
      do
      let i ← 2#usize * relation
      let p1 ← adder.Planes.set part.factors i w z
      let i1 ← 2#usize * relation
      let i2 ← i1 + 1#usize
      adder.Planes.set p1 i2 w y
    else
      do
      let i ← 2#usize * relation
      let p1 ← adder.Planes.set part.factors i w y
      let i1 ← 2#usize * relation
      let i2 ← i1 + 1#usize
      adder.Planes.set p1 i2 w z
  let i ← lift (y &&& z)
  let i1 ← lift (x ^^^ i)
  let p1 ← adder.Planes.set part.linear relation w i1
  ok { factors := p, linear := p1 }

/-- [nunatak::adder::dealer_part]: loop body 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.dealer_part_loop0_loop0.body
  (words : Std.Usize) (v : alloc.vec.Vec Std.U64) (carry : adder.Planes)
  (v_side : Bool) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (part : adder.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Part)
    adder.Part)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some i =>
    let x ← adder.Planes.get { words, data := v } i w
    let k ← adder.Planes.get carry i w
    let p ←
      if v_side
      then
        do
        let i1 ← 2#usize * i
        let i2 ← lift (x ^^^ k)
        let p1 ← adder.Planes.set part.factors i1 w i2
        let i3 ← 2#usize * i
        let i4 ← i3 + 1#usize
        adder.Planes.set p1 i4 w x
      else
        do
        let i1 ← 2#usize * i
        let p1 ← adder.Planes.set part.factors i1 w x
        let i2 ← 2#usize * i
        let i3 ← i2 + 1#usize
        adder.Planes.set p1 i3 w k
    let i1 ← i + 1#usize
    let i2 ← adder.Planes.get carry i1 w
    let i3 ← lift (x &&& k)
    let i4 ← lift (i2 ^^^ i3)
    let p1 ← adder.Planes.set part.linear i w i4
    ok (cont (iter1, { factors := p, linear := p1 }))

/-- [nunatak::adder::dealer_part]: loop 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.dealer_part_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (carry : adder.Planes) (v_side : Bool)
  (part : adder.Part) (w : Std.Usize) :
  Result adder.Part
  := do
  loop
    (fun (iter1, part1) => adder.dealer_part_loop0_loop0.body words v carry
      v_side w iter1 part1)
    (iter, part)

/-- [nunatak::adder::dealer_part]: loop body 2:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.dealer_part_loop0_loop1.body
  (p : adder.Planes) (p1 : adder.Planes) (v_side : Bool) (w : Std.Usize)
  («at» : Std.Usize) (a : adder.Planes) (iter : core.ops.range.Range Std.Usize)
  (part : adder.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Part)
    adder.Part)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some i =>
    let m ← adder.Planes.get p i w
    let x ← adder.Planes.get p1 i w
    let i1 ← «at» + 4#usize
    let i2 ← i1 + i
    let i3 ← i2 - 3#usize
    let i4 ← adder.Planes.get a i w
    let part1 ← adder.product_relation part i3 w m i4 x v_side
    ok (cont (iter1, part1))

/-- [nunatak::adder::dealer_part]: loop 2:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.dealer_part_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (p : adder.Planes)
  (p1 : adder.Planes) (v_side : Bool) (part : adder.Part) (w : Std.Usize)
  («at» : Std.Usize) (a : adder.Planes) :
  Result adder.Part
  := do
  loop
    (fun (iter1, part1) => adder.dealer_part_loop0_loop1.body p p1 v_side w
      «at» a iter1 part1)
    (iter, part)

/-- [nunatak::adder::dealer_part]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.dealer_part_loop0.body
  (side : adder.Side) (words : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (carry : adder.Planes) (shares : adder.Shares) (v_side : Bool)
  (iter : core.ops.range.Range Std.Usize) (part : adder.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Part)
    adder.Part)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some w =>
    let i ← adder.Side.width side
    let i1 ← i - 1#usize
    let part1 ←
      adder.dealer_part_loop0_loop0 { start := 0#usize, «end» := i1 } words v
        carry v_side part w
    let i2 ← adder.Side.width side
    let «at» ← i2 - 1#usize
    let i3 ← adder.Planes.get shares.a 0#usize w
    let i4 ← adder.Planes.get shares.a 1#usize w
    let i5 ← adder.Planes.get shares.product 0#usize w
    let part2 ← adder.product_relation part1 «at» w i3 i4 i5 v_side
    let i6 ← «at» + 1#usize
    let i7 ← adder.Planes.get shares.a 0#usize w
    let i8 ← adder.Planes.get shares.a 2#usize w
    let i9 ← adder.Planes.get shares.product 1#usize w
    let part3 ← adder.product_relation part2 i6 w i7 i8 i9 v_side
    let i10 ← «at» + 2#usize
    let i11 ← adder.Planes.get shares.a 1#usize w
    let i12 ← adder.Planes.get shares.a 2#usize w
    let i13 ← adder.Planes.get shares.product 2#usize w
    let part4 ← adder.product_relation part3 i10 w i11 i12 i13 v_side
    let i14 ← «at» + 3#usize
    let i15 ← adder.Planes.get shares.product 0#usize w
    let i16 ← adder.Planes.get shares.a 2#usize w
    let i17 ← adder.Planes.get shares.product 3#usize w
    let part5 ← adder.product_relation part4 i14 w i15 i16 i17 v_side
    let i18 ← adder.Side.precision side
    let part6 ←
      adder.dealer_part_loop0_loop1 { start := 3#usize, «end» := i18 }
        shares.mask shares.masked v_side part5 w «at» shares.a
    ok (cont (iter1, part6))

/-- [nunatak::adder::dealer_part]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.dealer_part_loop0
  (iter : core.ops.range.Range Std.Usize) (side : adder.Side)
  (words : Std.Usize) (v : alloc.vec.Vec Std.U64) (carry : adder.Planes)
  (shares : adder.Shares) (v_side : Bool) (part : adder.Part) :
  Result adder.Part
  := do
  loop
    (fun (iter1, part1) => adder.dealer_part_loop0.body side words v carry
      shares v_side iter1 part1)
    (iter, part)

/-- [nunatak::adder::dealer_part]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.dealer_part
  (side : adder.Side) (index : adder.Planes) (carry : adder.Planes)
  (shares : adder.Shares) (v_side : Bool) :
  Result adder.Part
  := do
  let part ← adder.Part.new side adder.Proof.Dealer index.words
  adder.dealer_part_loop0 { start := 0#usize, «end» := index.words } side
    index.words index.data carry shares v_side part

/-- [nunatak::adder::signer_dealer]: loop body 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.signer_dealer_loop0_loop0.body
  (words : Std.Usize) (v : alloc.vec.Vec Std.U64) (p : adder.Planes)
  (p1 : adder.Planes) (p2 : adder.Planes) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (part : adder.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Part)
    adder.Part)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some s =>
    let i ← s - 1#usize
    let i1 ←
      adder.Shares.monomial
        { a := { words, data := v }, product := p, mask := p1, masked := p2 } s
        w
    let p3 ← adder.Planes.set part.factors i w i1
    ok (cont (iter1, { part with factors := p3 }))

/-- [nunatak::adder::signer_dealer]: loop 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.signer_dealer_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (p : adder.Planes) (p1 : adder.Planes)
  (p2 : adder.Planes) (part : adder.Part) (w : Std.Usize) :
  Result adder.Part
  := do
  loop
    (fun (iter1, part1) => adder.signer_dealer_loop0_loop0.body words v p p1 p2
      w iter1 part1)
    (iter, part)

/-- [nunatak::adder::signer_dealer]: loop body 2:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.signer_dealer_loop0_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (p : adder.Planes)
  (p1 : adder.Planes) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p2 : adder.Planes) (p3 : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes ×
    adder.Planes) (adder.Planes × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p2, p3))
  | some j =>
    let i1 ← 2#usize + j
    let i2 ← j - 1#usize
    let i3 ← 2#usize * i2
    let i4 ← 7#usize + i3
    let i5 ← adder.Planes.get { words := i, data := v } i1 w
    let p4 ← adder.Planes.set p2 i4 w i5
    let i6 ← j - 1#usize
    let i7 ← 2#usize * i6
    let i8 ← 8#usize + i7
    let i9 ← adder.Planes.get p i1 w
    let p5 ← adder.Planes.set p4 i8 w i9
    let i10 ← adder.Planes.get p1 i1 w
    let i11 ← i1 + 1#usize
    let i12 ← adder.Planes.get p i11 w
    let i13 ← lift (i10 ^^^ i12)
    let p6 ← adder.Planes.set p3 j w i13
    ok (cont (iter1, p5, p6))

/-- [nunatak::adder::signer_dealer]: loop 2:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.signer_dealer_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (p : adder.Planes) (p1 : adder.Planes)
  (p2 : adder.Planes) (p3 : adder.Planes) (w : Std.Usize) :
  Result (adder.Planes × adder.Planes)
  := do
  loop
    (fun (iter1, p4, p5) => adder.signer_dealer_loop0_loop1.body i v p p1 w
      iter1 p4 p5)
    (iter, p2, p3)

/-- [nunatak::adder::signer_dealer]: loop body 3:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.signer_dealer_loop0_loop2.body
  (side : adder.Side) (i : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (p : adder.Planes) (p1 : adder.Planes) (b : Std.Usize) (w : Std.Usize)
  (base : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p2 : adder.Planes) (p3 : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes ×
    adder.Planes) (adder.Planes × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p2, p3))
  | some j =>
    let i1 ← 3#usize * j
    let i2 ← base + i1
    let i3 ← b - 1#usize
    let i4 ← adder.Planes.get { words := i, data := v } i3 w
    let p4 ← adder.Planes.set p2 i2 w i4
    let i5 ← 3#usize * j
    let i6 ← base + i5
    let i7 ← i6 + 1#usize
    let i8 ← b - 1#usize
    let i9 ← adder.Planes.get p i8 w
    let p5 ← adder.Planes.set p4 i7 w i9
    let i10 ← 3#usize * j
    let i11 ← base + i10
    let i12 ← i11 + 2#usize
    let i13 ← b - 1#usize
    let i14 ← adder.Planes.get p1 i13 w
    let p6 ← adder.Planes.set p5 i12 w i14
    let i15 ← adder.Side.steps side
    let i16 ← i15 + j
    let i17 ← b + j
    let i18 ← adder.Planes.get { words := i, data := v } i17 w
    let p7 ← adder.Planes.set p3 i16 w i18
    ok (cont (iter1, p6, p7))

/-- [nunatak::adder::signer_dealer]: loop 3:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.signer_dealer_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (side : adder.Side) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (p : adder.Planes) (p1 : adder.Planes)
  (b : Std.Usize) (p2 : adder.Planes) (p3 : adder.Planes) (w : Std.Usize)
  (base : Std.Usize) :
  Result (adder.Planes × adder.Planes)
  := do
  loop
    (fun (iter1, p4, p5) => adder.signer_dealer_loop0_loop2.body side i v p p1
      b w base iter1 p4 p5)
    (iter, p2, p3)

/-- [nunatak::adder::signer_dealer]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.signer_dealer_loop0.body
  (side : adder.Side) (words : Std.Usize) (v : alloc.vec.Vec Std.U64)
  (p : adder.Planes) (p1 : adder.Planes) (p2 : adder.Planes) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (part : adder.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Part)
    adder.Part)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some w =>
    let part1 ←
      adder.signer_dealer_loop0_loop0 { start := 1#usize, «end» := 8#usize }
        words v p p1 p2 part w
    let i ← adder.Planes.get p1 3#usize w
    let p3 ← adder.Planes.set part1.linear 0#usize w i
    let i1 ← adder.Side.steps side
    let (p4, p5) ←
      adder.signer_dealer_loop0_loop1 { start := 1#usize, «end» := i1 } words v
        p1 p2 part1.factors p3 w
    let i2 ← adder.Side.steps side
    let i3 ← i2 - 1#usize
    let i4 ← 2#usize * i3
    let base ← 7#usize + i4
    let i5 ← adder.Side.top side
    let (p6, p7) ←
      adder.signer_dealer_loop0_loop2 { start := 0#usize, «end» := i5 } side
        words v p1 p2 b p4 p5 w base
    ok (cont (iter1, { factors := p6, linear := p7 }))

/-- [nunatak::adder::signer_dealer]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.signer_dealer_loop0
  (iter : core.ops.range.Range Std.Usize) (side : adder.Side)
  (words : Std.Usize) (v : alloc.vec.Vec Std.U64) (p : adder.Planes)
  (p1 : adder.Planes) (p2 : adder.Planes) (b : Std.Usize) (part : adder.Part) :
  Result adder.Part
  := do
  loop
    (fun (iter1, part1) => adder.signer_dealer_loop0.body side words v p p1 p2
      b iter1 part1)
    (iter, part)

/-- [nunatak::adder::signer_dealer]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.signer_dealer
  (side : adder.Side) (shares : adder.Shares) : Result adder.Part := do
  let b ← adder.Side.precision side
  let part ← adder.Part.new side adder.Proof.First shares.a.words
  adder.signer_dealer_loop0 { start := 0#usize, «end» := shares.a.words } side
    shares.a.words shares.a.data shares.product shares.mask shares.masked b
    part

/-- [nunatak::adder::signer_peer_word]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.signer_peer_word_loop0.body
  (r : adder.Planes) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (part : adder.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Part)
    adder.Part)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some s =>
    let i ← s - 1#usize
    let i1 ← adder.coefficient r w s
    let p ← adder.Planes.set part.factors i w i1
    ok (cont (iter1, { part with factors := p }))

/-- [nunatak::adder::signer_peer_word]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.signer_peer_word_loop0
  (iter : core.ops.range.Range Std.Usize) (r : adder.Planes) (w : Std.Usize)
  (part : adder.Part) :
  Result adder.Part
  := do
  loop
    (fun (iter1, part1) => adder.signer_peer_word_loop0.body r w iter1 part1)
    (iter, part)

/-- [nunatak::adder::signer_peer_word]: loop body 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.signer_peer_word_loop1.body
  (r : adder.Planes) (opened : adder.Planes) (received : adder.Planes)
  (w : Std.Usize) (mine : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (p : adder.Planes) (p1 : adder.Planes) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes ×
    adder.Planes) (adder.Planes × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, p1))
  | some j =>
    let i ← 2#usize + j
    let ri ← adder.Planes.get r i w
    let i1 ← j - 1#usize
    let e ← adder.Planes.get opened i1 w
    let i2 ← j - 1#usize
    let i3 ← 2#usize * i2
    let i4 ← 7#usize + i3
    let i5 ← lift (ri ^^^ e)
    let p2 ← adder.Planes.set p i4 w i5
    let i6 ← j - 1#usize
    let i7 ← 2#usize * i6
    let i8 ← 8#usize + i7
    let p3 ← adder.Planes.set p2 i8 w ri
    let i9 ← adder.Planes.get received j w
    let i10 ← lift (mine &&& ri)
    let i11 ← lift (i10 &&& e)
    let i12 ← lift (i9 ^^^ i11)
    let p4 ← adder.Planes.set p1 j w i12
    ok (cont (iter1, p3, p4))

/-- [nunatak::adder::signer_peer_word]: loop 1:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.signer_peer_word_loop1
  (iter : core.ops.range.Range Std.Usize) (r : adder.Planes)
  (opened : adder.Planes) (received : adder.Planes) (w : Std.Usize)
  (p : adder.Planes) (p1 : adder.Planes) (mine : Std.U64) :
  Result (adder.Planes × adder.Planes)
  := do
  loop
    (fun (iter1, p2, p3) => adder.signer_peer_word_loop1.body r opened received
      w mine iter1 p2 p3)
    (iter, p, p1)

/-- [nunatak::adder::signer_peer_word]: loop body 2:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.signer_peer_word_loop2.body
  (r : adder.Planes) (opened : adder.Planes) (received : adder.Planes)
  (w : Std.Usize) (b : Std.Usize) (steps : Std.Usize) (mine : Std.U64)
  (base : Std.Usize) (rl : Std.U64) (el : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (p : adder.Planes)
  (p1 : adder.Planes) (alpha : Std.U64) (beta : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Planes ×
    adder.Planes × Std.U64 × Std.U64) (adder.Planes × adder.Planes))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, p1))
  | some j =>
    let i ← b + j
    let i1 ← 3#usize * j
    let i2 ← base + i1
    let i3 ← lift (rl ^^^ el)
    let i4 ← lift (beta &&& i3)
    let p2 ← adder.Planes.set p i2 w i4
    let i5 ← 3#usize * j
    let i6 ← base + i5
    let i7 ← i6 + 1#usize
    let i8 ← lift (beta &&& rl)
    let p3 ← adder.Planes.set p2 i7 w i8
    let i9 ← 3#usize * j
    let i10 ← base + i9
    let i11 ← i10 + 2#usize
    let p4 ← adder.Planes.set p3 i11 w beta
    let i12 ← adder.Planes.get r i w
    let i13 ← lift (i12 ^^^ alpha)
    let i14 ← lift (beta &&& rl)
    let i15 ← lift (i14 &&& el)
    let i16 ← lift (i13 ^^^ i15)
    let constant ← lift (mine &&& i16)
    let i17 ← steps + j
    let i18 ← steps + j
    let i19 ← adder.Planes.get received i18 w
    let i20 ← lift (i19 ^^^ constant)
    let p5 ← adder.Planes.set p1 i17 w i20
    let i21 ← steps + j
    let i22 ← adder.Planes.get opened i21 w
    let i23 ← adder.Planes.get r i w
    let t ← lift (i22 ^^^ i23)
    let i24 ← adder.Planes.get r i w
    let i25 ← lift (t &&& i24)
    let i26 ← lift (~~~ t)
    let i27 ← lift (i26 &&& alpha)
    let alpha1 ← lift (i25 ^^^ i27)
    let i28 ← lift (~~~ t)
    let beta1 ← lift (beta &&& i28)
    ok (cont (iter1, p4, p5, alpha1, beta1))

/-- [nunatak::adder::signer_peer_word]: loop 2:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.signer_peer_word_loop2
  (iter : core.ops.range.Range Std.Usize) (r : adder.Planes)
  (opened : adder.Planes) (received : adder.Planes) (w : Std.Usize)
  (p : adder.Planes) (p1 : adder.Planes) (b : Std.Usize) (steps : Std.Usize)
  (mine : Std.U64) (base : Std.Usize) (rl : Std.U64) (el : Std.U64)
  (alpha : Std.U64) (beta : Std.U64) :
  Result (adder.Planes × adder.Planes)
  := do
  loop
    (fun (iter1, p2, p3, alpha1, beta1) => adder.signer_peer_word_loop2.body r
      opened received w b steps mine base rl el iter1 p2 p3 alpha1 beta1)
    (iter, p, p1, alpha, beta)

/-- [nunatak::adder::signer_peer_word]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.signer_peer_word
  (side : adder.Side) (first : Bool) (r : adder.Planes) (opened : adder.Planes)
  (received : adder.Planes) (w : Std.Usize) (part : adder.Part) :
  Result adder.Part
  := do
  let b ← adder.Side.precision side
  let steps ← adder.Side.steps side
  let mine ← if first
             then ok (~~~ 0#u64)
             else ok 0#u64
  let part1 ←
    adder.signer_peer_word_loop0 { start := 1#usize, «end» := 8#usize } r w
      part
  let i ← adder.Planes.get received 0#usize w
  let p ← adder.Planes.set part1.linear 0#usize w i
  let (p1, p2) ←
    adder.signer_peer_word_loop1 { start := 1#usize, «end» := steps } r opened
      received w part1.factors p mine
  let i1 ← steps - 1#usize
  let i2 ← 2#usize * i1
  let base ← 7#usize + i2
  let i3 ← b - 1#usize
  let rl ← adder.Planes.get r i3 w
  let i4 ← steps - 1#usize
  let el ← adder.Planes.get opened i4 w
  let beta ← lift (~~~ 0#u64)
  let i5 ← adder.Side.top side
  let (p3, p4) ←
    adder.signer_peer_word_loop2 { start := 0#usize, «end» := i5 } r opened
      received w p1 p2 b steps mine base rl el 0#u64 beta
  ok { factors := p3, linear := p4 }

/-- [nunatak::adder::signer_peer]: loop body 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop_body]
def _root_.nunatak.adder.signer_peer_loop.body
  (side : adder.Side) (first : Bool) (words : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (opened : adder.Planes) (received : adder.Planes)
  (iter : core.ops.range.Range Std.Usize) (part : adder.Part) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × adder.Part)
    adder.Part)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some w =>
    let part1 ←
      adder.signer_peer_word side first { words, data := v } opened received w
        part
    ok (cont (iter1, part1))

/-- [nunatak::adder::signer_peer]: loop 0:
    Source: 'nunatak/src/adder.rs' -/
@[rust_loop]
def _root_.nunatak.adder.signer_peer_loop
  (iter : core.ops.range.Range Std.Usize) (side : adder.Side) (first : Bool)
  (words : Std.Usize) (v : alloc.vec.Vec Std.U64) (opened : adder.Planes)
  (received : adder.Planes) (part : adder.Part) :
  Result adder.Part
  := do
  loop
    (fun (iter1, part1) => adder.signer_peer_loop.body side first words v
      opened received iter1 part1)
    (iter, part)

/-- [nunatak::adder::signer_peer]:
    Source: 'nunatak/src/adder.rs' -/
def _root_.nunatak.adder.signer_peer
  (side : adder.Side) (first : Bool) (r : adder.Planes) (opened : adder.Planes)
  (received : adder.Planes) :
  Result adder.Part
  := do
  let part ← adder.Part.new side adder.Proof.First r.words
  adder.signer_peer_loop { start := 0#usize, «end» := r.words } side first
    r.words r.data opened received part

end nunatak
