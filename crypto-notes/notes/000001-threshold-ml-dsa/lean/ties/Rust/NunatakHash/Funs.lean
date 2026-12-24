-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_hash

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.nunatak_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.nunatak_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- [nunatak::hash::stream]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.stream
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (label : Slice Std.U8) (number : Std.U32) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice key)
  let s1 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 112#u8,
        114#u8, 102#u8
        ]))
  let x ← mldsa.keccak.Xof.kmac256 s s1
  let s2 ← lift (Array.to_slice sid)
  let x1 ← mldsa.keccak.Xof.absorb x s2
  let i := Slice.len label
  let i1 ← lift (UScalar.cast .U64 i)
  let x2 ← mldsa.keccak.Xof.absorb_number x1 i1
  let x3 ← mldsa.keccak.Xof.absorb x2 label
  let a ← lift (core.num.U32.to_le_bytes number)
  let s3 ← lift (Array.to_slice a)
  let x4 ← mldsa.keccak.Xof.absorb x3 s3
  mldsa.keccak.Xof.finish_kmac_xof x4

/-- [nunatak::hash::sid]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.sid (request : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let x ← mldsa.keccak.Xof.sha3_512
  let x1 ← mldsa.keccak.Xof.with x request
  mldsa.keccak.Xof.digest64 x1

/-- [nunatak::hash::pad_name]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.pad_name
  (sid : Array Std.U8 64#usize) (transcript : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let x ← mldsa.keccak.Xof.sha3_512
  let s ← lift (Array.to_slice sid)
  let x1 ← mldsa.keccak.Xof.with x s
  let x2 ← mldsa.keccak.Xof.with x1 transcript
  mldsa.keccak.Xof.digest64 x2

/-- [nunatak::hash::coin]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.coin
  (sid : Array Std.U8 64#usize) (chain : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 99#u8,
        111#u8, 105#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice sid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 chain
  mldsa.keccak.Xof.finish x2

/-- [nunatak::hash::weights]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.weights
  (seed : Array Std.U8 32#usize) : Result mldsa.keccak.Stream := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 119#u8,
        101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  mldsa.keccak.Xof.finish x1

/-- [nunatak::hash::digest]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.digest
  (salt : Array Std.U8 32#usize) (data : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let out := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice salt)
  let s1 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 100#u8,
        105#u8, 103#u8, 101#u8, 115#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.kmac256 s s1
  let x1 ← mldsa.keccak.Xof.with x data
  let stream ← mldsa.keccak.Xof.finish_kmac_xof x1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze stream s2
  ok (to_slice_mut_back s3)

/-- [nunatak::hash::mac]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.mac
  (key : Array Std.U8 32#usize) (label : Slice Std.U8) (data : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice key)
  let s1 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 109#u8,
        97#u8, 99#u8
        ]))
  let x ← mldsa.keccak.Xof.kmac256 s s1
  let i := Slice.len label
  let i1 ← lift (UScalar.cast .U64 i)
  let x1 ← mldsa.keccak.Xof.absorb_number x i1
  let x2 ← mldsa.keccak.Xof.absorb x1 label
  let x3 ← mldsa.keccak.Xof.absorb x2 data
  let stream ← mldsa.keccak.Xof.finish_kmac_xof x3
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze stream s2
  ok (to_slice_mut_back s3)

/-- [nunatak::hash::hedge]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.hedge
  (seed : Array Std.U8 32#usize) (clock : Std.U64)
  (key : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let a := Array.repeat 64#usize 0#u8
  let mixed := Array.repeat 32#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 110#u8,
        111#u8, 110#u8, 99#u8, 101#u8, 45#u8, 104#u8, 101#u8, 100#u8, 103#u8,
        101#u8
        ]))
  let s1 ← hash.stream key a s 0#u32
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut mixed)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  let s4 ←
    lift (Array.to_slice
      (Array.make 13#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 104#u8,
        101#u8, 100#u8, 103#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s4
  let s5 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s5
  let a1 ← lift (core.num.U64.to_le_bytes clock)
  let s6 ← lift (Array.to_slice a1)
  let x2 ← mldsa.keccak.Xof.with x1 s6
  let mixed1 := to_slice_mut_back s3
  let s7 ← lift (Array.to_slice mixed1)
  let x3 ← mldsa.keccak.Xof.with x2 s7
  let out ← mldsa.keccak.Xof.digest32 x3
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) mixed1
  ok out

/-- [nunatak::hash::coins]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.coins
  (own : Array Std.U8 32#usize) (ek : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 109#u8, 45#u8, 99#u8, 111#u8, 105#u8, 110#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice own)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 ek
  mldsa.keccak.Xof.digest32 x2

/-- [nunatak::params::NONCE_LEN]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_hash.params.NONCE_LEN : Std.Usize := 1280#usize

/-- [nunatak::hash::small]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.small_loop.body
  (mask : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (stream : mldsa.keccak.Stream) (out : Slice Std.U8)
  (b : Array Std.U8 1#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U8) × (Array Std.U8 1#usize)) (mldsa.keccak.Stream × (Slice
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, out))
  | some i =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let b1 := to_slice_mut_back s1
    let i1 ← Array.index_usize b1 0#usize
    let i2 ← lift (i1 &&& mask)
    let s2 ← Slice.update out i i2
    ok (cont (iter1, stream1, s2, b1))

/-- [nunatak::hash::small]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.small_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : Slice Std.U8) (mask : Std.U8) (b : Array Std.U8 1#usize) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  loop
    (fun (iter1, stream1, out1, b1) => hash.small_loop.body mask iter1 stream1
      out1 b1)
    (iter, stream, out, b)

/-- [nunatak::hash::small]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.small
  (stream : mldsa.keccak.Stream) (bits : Std.U32) (out : Slice Std.U8) :
  Result (mldsa.keccak.Stream × (Slice Std.U8))
  := do
  let i ← 1#u32 <<< bits
  let i1 ← i - 1#u32
  let mask ← lift (UScalar.cast .U8 i1)
  let b := Array.repeat 1#usize 0#u8
  let i2 := Slice.len out
  hash.small_loop { start := 0#usize, «end» := i2 } stream out mask b

/-- [nunatak::hash::below_q]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.below_q_loop.body
  (stream : mldsa.keccak.Stream) (z : Std.U32) :
  Result (ControlFlow (mldsa.keccak.Stream × Std.U32) (Std.U32 ×
    mldsa.keccak.Stream))
  := do
  let b ← ct.open core.core.marker.CopyBool (z >= mldsa.ring.Q)
  if b
  then
    let b1 := Array.repeat 3#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b1)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let b2 := to_slice_mut_back s1
    let i ← Array.index_usize b2 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize b2 1#usize
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← i3 <<< 8#i32
    let i5 ← lift (i1 ||| i4)
    let i6 ← Array.index_usize b2 2#usize
    let i7 ← lift (i6 &&& 127#u8)
    let i8 ← lift (UScalar.cast .U32 i7)
    let i9 ← i8 <<< 16#i32
    let z1 ← lift (i5 ||| i9)
    ok (cont (stream1, z1))
  else ok (done (z, stream))

/-- [nunatak::hash::below_q]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.below_q_loop
  (stream : mldsa.keccak.Stream) (z : Std.U32) :
  Result (Std.U32 × mldsa.keccak.Stream)
  := do
  loop
    (fun (stream1, z1) => hash.below_q_loop.body stream1 z1)
    (stream, z)

/-- [nunatak::hash::below_q]:
    Source: 'nunatak/src/hash.rs' -/
@[reducible]
def _root_.nunatak_hash.hash.below_q
  (stream : mldsa.keccak.Stream) : Result (Std.U32 × mldsa.keccak.Stream) := do
  hash.below_q_loop stream mldsa.ring.Q

/-- [nunatak::hash::uniform]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.uniform_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.U32)) (mldsa.keccak.Stream × (Slice Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, out))
  | some i =>
    let (i1, stream1) ← hash.below_q stream
    let s ← Slice.update out i i1
    ok (cont (iter1, stream1, s))

/-- [nunatak::hash::uniform]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.uniform_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : Slice Std.U32) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  loop
    (fun (iter1, stream1, out1) => hash.uniform_loop.body iter1 stream1 out1)
    (iter, stream, out)

/-- [nunatak::hash::uniform]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.uniform
  (stream : mldsa.keccak.Stream) (out : Slice Std.U32) :
  Result (mldsa.keccak.Stream × (Slice Std.U32))
  := do
  let i := Slice.len out
  hash.uniform_loop { start := 0#usize, «end» := i } stream out

/-- [nunatak::hash::nonce_piece]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.nonce_piece
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (number : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 110#u8,
        111#u8, 110#u8, 99#u8, 101#u8
        ]))
  let s1 ← hash.stream key sid s number
  let y ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let dither ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.NONCE_LEN
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut y)
  let (s3, s4) ← hash.uniform s1 s2
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut dither)
  let (_, s6) ← hash.small s3 3#u32 s5
  let y1 := deref_mut_back s4
  let dither1 := deref_mut_back1 s6
  ok (y1, dither1)

/-- [nunatak::params::MASK2_VALUES]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_hash.params.MASK2_VALUES : Std.U32 := 18#u32

/-- [nunatak::params::MASK2_LOW]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_hash.params.MASK2_LOW : Std.I32 := (-9)#i32

/-- [nunatak::params::MASK_VALUES]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_hash.params.MASK_VALUES : Std.U32 := 342#u32

/-- [nunatak::params::MASK_LOW]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_hash.params.MASK_LOW : Std.I32 := (-171)#i32

/-- [nunatak::params::COMMIT_LEN]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_hash.params.COMMIT_LEN : Std.Usize := 1536#usize

/-- [nunatak::hash::below]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.below_loop.body
  (bound : Std.U32) (mask : Std.U32) (stream : mldsa.keccak.Stream)
  (z : Std.U32) :
  Result (ControlFlow (mldsa.keccak.Stream × Std.U32) (Std.U32 ×
    mldsa.keccak.Stream))
  := do
  let b ← ct.open core.core.marker.CopyBool (z >= bound)
  if b
  then
    let b1 := Array.repeat 2#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b1)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let b2 := to_slice_mut_back s1
    let i ← Array.index_usize b2 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize b2 1#usize
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← i3 <<< 8#i32
    let i5 ← lift (i1 ||| i4)
    let z1 ← lift (i5 &&& mask)
    ok (cont (stream1, z1))
  else ok (done (z, stream))

/-- [nunatak::hash::below]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.below_loop
  (stream : mldsa.keccak.Stream) (bound : Std.U32) (mask : Std.U32)
  (z : Std.U32) :
  Result (Std.U32 × mldsa.keccak.Stream)
  := do
  loop
    (fun (stream1, z1) => hash.below_loop.body bound mask stream1 z1)
    (stream, z)

/-- [nunatak::hash::below]:
    Source: 'nunatak/src/hash.rs' -/
@[reducible]
def _root_.nunatak_hash.hash.below
  (stream : mldsa.keccak.Stream) (bound : Std.U32) (mask : Std.U32) :
  Result (Std.U32 × mldsa.keccak.Stream)
  := do
  hash.below_loop stream bound mask bound

/-- [nunatak::hash::range]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.range_loop.body
  (low : Std.I32) (count : Std.U32) (mask : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : Slice Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice Std.I32)) (mldsa.keccak.Stream × (Slice Std.I32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, out))
  | some i =>
    let (i1, stream1) ← hash.below stream count mask
    let i2 ← lift (UScalar.hcast .I32 i1)
    let i3 ← low + i2
    let s ← Slice.update out i i3
    ok (cont (iter1, stream1, s))

/-- [nunatak::hash::range]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.range_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (low : Std.I32) (count : Std.U32) (mask : Std.U32) (out : Slice Std.I32) :
  Result (mldsa.keccak.Stream × (Slice Std.I32))
  := do
  loop
    (fun (iter1, stream1, out1) => hash.range_loop.body low count mask iter1
      stream1 out1)
    (iter, stream, out)

/-- [nunatak::hash::range]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.range
  (stream : mldsa.keccak.Stream) (low : Std.I32) (count : Std.U32)
  (mask : Std.U32) (out : Slice Std.I32) :
  Result (mldsa.keccak.Stream × (Slice Std.I32))
  := do
  let i := Slice.len out
  hash.range_loop { start := 0#usize, «end» := i } stream low count mask out

/-- [nunatak::hash::attempt_piece]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.attempt_piece
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (number : Std.U32) :
  Result ((alloc.vec.Vec Std.I32) × (alloc.vec.Vec Std.I32) × (alloc.vec.Vec
    Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 97#u8,
        116#u8, 116#u8, 101#u8, 109#u8, 112#u8, 116#u8
        ]))
  let s1 ← hash.stream key sid s number
  let mask ← alloc.vec.from_elem core.clone.CloneI32 0#i32 params.NONCE_LEN
  let mask2 ← alloc.vec.from_elem core.clone.CloneI32 0#i32 params.COMMIT_LEN
  let dither2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.COMMIT_LEN
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut mask)
  let (s3, s4) ← hash.range s1 params.MASK_LOW params.MASK_VALUES 511#u32 s2
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut mask2)
  let (s6, s7) ← hash.range s3 params.MASK2_LOW params.MASK2_VALUES 31#u32 s5
  let (s8, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut dither2)
  let (_, s9) ← hash.small s6 4#u32 s8
  let mask1 := deref_mut_back s4
  let mask21 := deref_mut_back1 s7
  let dither21 := deref_mut_back2 s9
  ok (mask1, mask21, dither21)

/-- [nunatak::hash::eta]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.eta
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (number : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 101#u8,
        116#u8, 97#u8
        ]))
  let s1 ← hash.stream key sid s number
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.COMMIT_LEN
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s3) ← hash.small s1 4#u32 s2
  ok (deref_mut_back s3)

/-- [nunatak::hash::eta_key]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.eta_key
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (number : Std.U32) :
  Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 101#u8,
        116#u8, 97#u8, 45#u8, 107#u8, 101#u8, 121#u8
        ]))
  let s1 ← hash.stream key sid s number
  let delta := Array.repeat 32#usize 0#u8
  let beta := Array.repeat 32#usize 0#u8
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut delta)
  let (s3, s4) ← mldsa.keccak.Stream.squeeze s1 s2
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut beta)
  let (_, s6) ← mldsa.keccak.Stream.squeeze s3 s5
  let delta1 := to_slice_mut_back s4
  let beta1 := to_slice_mut_back1 s6
  ok (delta1, beta1)

/-- [nunatak::hash::tag_masks]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.tag_masks
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (number : Std.U32) :
  Result ((Array Std.U32 9#usize) × (Array Std.U32 9#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 116#u8,
        97#u8, 103#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8, 115#u8
        ]))
  let s1 ← hash.stream key sid s number
  let mask := Array.repeat 9#usize 0#u32
  let mask2 := Array.repeat 9#usize 0#u32
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut mask)
  let (s3, s4) ← hash.uniform s1 s2
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut mask2)
  let (_, s6) ← hash.uniform s3 s5
  let mask1 := to_slice_mut_back s4
  let mask21 := to_slice_mut_back1 s6
  ok (mask1, mask21)

/-- [nunatak::params::TAG_ROWS]
    Source: 'nunatak/src/params.rs' -/
@[global_simps, irreducible] def _root_.nunatak_hash.params.TAG_ROWS : Std.Usize := 9#usize

/-- [nunatak::hash::chi]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.chi
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 99#u8,
        104#u8, 105#u8
        ]))
  let s1 ← hash.stream key sid s 0#u32
  let i ← params.NONCE_LEN + params.COMMIT_LEN
  let i1 ← params.TAG_ROWS * i
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s3) ← hash.uniform s1 s2
  ok (deref_mut_back s3)

/-- [nunatak::hash::key_masks]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.key_masks_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32
    9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 9#usize)) out k
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (s2, s3) ← hash.uniform s s1
    let a1 := to_slice_mut_back s3
    let out1 := index_mut_back a1
    ok (cont (iter1, s2, out1))

/-- [nunatak::hash::key_masks]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.key_masks_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, s1, out1) => hash.key_masks_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [nunatak::hash::key_masks]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.key_masks
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 107#u8,
        101#u8, 121#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8, 115#u8
        ]))
  let s1 ← hash.stream key sid s 0#u32
  let a := Array.repeat 9#usize 0#u32
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 9#usize core.clone.CloneU32) a
      256#usize
  hash.key_masks_loop { start := 0#usize, «end» := 256#usize } s1 out

/-- [nunatak::hash::online_mac_key]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.online_mac_key
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 111#u8,
        110#u8, 108#u8, 105#u8, 110#u8, 101#u8, 45#u8, 109#u8, 97#u8, 99#u8
        ]))
  let s1 ← hash.stream key sid s 0#u32
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  ok (to_slice_mut_back s3)

/-- [nunatak::hash::four_words]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.four_words_loop.body
  (b : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let w := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut w)
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) b
        { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let w1 := to_slice_mut_back s2
    let i4 ← lift (core.num.U64.from_le_bytes w1)
    let a1 ← Array.update a i i4
    ok (cont (iter1, a1))

/-- [nunatak::hash::four_words]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.four_words_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 32#usize)
  (a : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, a1) => hash.four_words_loop.body b iter1 a1)
    (iter, a)

/-- [nunatak::hash::four_words]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.four_words
  (stream : mldsa.keccak.Stream) :
  Result ((Array Std.U64 4#usize) × mldsa.keccak.Stream)
  := do
  let b := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
  let a := Array.repeat 4#usize 0#u64
  let b1 := to_slice_mut_back s1
  let a1 ← hash.four_words_loop { start := 0#usize, «end» := 4#usize } b1 a
  ok (a1, stream1)

/-- [nunatak::hash::coin_words]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.coin_words_loop.body
  (stream : mldsa.keccak.Stream) (a : Array Std.U64 4#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U64 4#usize)) ((Array
    Std.U64 4#usize) × mldsa.keccak.Stream))
  := do
  let i ← Array.index_usize a 1#usize
  let i1 ← Array.index_usize a 2#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize a 3#usize
  let i4 ← lift (i2 ||| i3)
  let i5 ← Array.index_usize a 0#usize
  let i6 ← 1#u64 <<< 16#i32
  let b ← ct.open core.core.marker.CopyBool ((i4 = 0#u64) && (i5 < i6))
  if b
  then let (a1, stream1) ← hash.four_words stream
       ok (cont (stream1, a1))
  else ok (done (a, stream))

/-- [nunatak::hash::coin_words]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.coin_words_loop
  (stream : mldsa.keccak.Stream) (a : Array Std.U64 4#usize) :
  Result ((Array Std.U64 4#usize) × mldsa.keccak.Stream)
  := do
  loop
    (fun (stream1, a1) => hash.coin_words_loop.body stream1 a1)
    (stream, a)

/-- [nunatak::hash::coin_words]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.coin_words
  (stream : mldsa.keccak.Stream) :
  Result ((Array Std.U64 4#usize) × mldsa.keccak.Stream)
  := do
  let (a, stream1) ← hash.four_words stream
  hash.coin_words_loop stream1 a

/-- [nunatak::hash::is_constant_node]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.is_constant_node_loop.body
  (c : Array Std.U32 11#usize) (iter : core.ops.range.Range Std.Usize)
  (high : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some i =>
    let i1 ← Array.index_usize c i
    let high1 ← lift (high ||| i1)
    ok (cont (iter1, high1))

/-- [nunatak::hash::is_constant_node]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.is_constant_node_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 11#usize)
  (high : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, high1) => hash.is_constant_node_loop.body c iter1 high1)
    (iter, high)

/-- [nunatak::hash::is_constant_node]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.is_constant_node (c : Array Std.U32 11#usize) : Result Bool := do
  let high ←
    hash.is_constant_node_loop { start := 1#usize, «end» := 11#usize } c 0#u32
  let i ← Array.index_usize c 0#usize
  let i1 ← 1#u32 <<< 16#i32
  ok ((high = 0#u32) && (i < i1))

/-- [nunatak::hash::eleven_residues]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.eleven_residues_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (c : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array Std.U32 11#usize)) ((Array Std.U32 11#usize) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, stream))
  | some i =>
    let (i1, stream1) ← hash.below_q stream
    let a ← Array.update c i i1
    ok (cont (iter1, stream1, a))

/-- [nunatak::hash::eleven_residues]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.eleven_residues_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (c : Array Std.U32 11#usize) :
  Result ((Array Std.U32 11#usize) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, stream1, c1) => hash.eleven_residues_loop.body iter1 stream1
      c1)
    (iter, stream, c)

/-- [nunatak::hash::eleven_residues]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.eleven_residues
  (stream : mldsa.keccak.Stream) :
  Result ((Array Std.U32 11#usize) × mldsa.keccak.Stream)
  := do
  let c := Array.repeat 11#usize 0#u32
  hash.eleven_residues_loop { start := 0#usize, «end» := 11#usize } stream c

/-- [nunatak::hash::coin_residues]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.coin_residues_loop.body
  (stream : mldsa.keccak.Stream) (c : Array Std.U32 11#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U32 11#usize)) ((Array
    Std.U32 11#usize) × mldsa.keccak.Stream))
  := do
  let b ← hash.is_constant_node c
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then let (c1, stream1) ← hash.eleven_residues stream
       ok (cont (stream1, c1))
  else ok (done (c, stream))

/-- [nunatak::hash::coin_residues]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.coin_residues_loop
  (stream : mldsa.keccak.Stream) (c : Array Std.U32 11#usize) :
  Result ((Array Std.U32 11#usize) × mldsa.keccak.Stream)
  := do
  loop
    (fun (stream1, c1) => hash.coin_residues_loop.body stream1 c1)
    (stream, c)

/-- [nunatak::hash::coin_residues]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.coin_residues
  (stream : mldsa.keccak.Stream) :
  Result ((Array Std.U32 11#usize) × mldsa.keccak.Stream)
  := do
  let (c, stream1) ← hash.eleven_residues stream
  hash.coin_residues_loop stream1 c

/-- [nunatak::hash::weight_words]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.weight_words_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (a, s1) ← hash.four_words s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, s1, out1))

/-- [nunatak::hash::weight_words]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.weight_words_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, s1, out1) => hash.weight_words_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [nunatak::hash::weight_words]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.weight_words
  (seed : Array Std.U8 32#usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let s ← hash.weights seed
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 4#usize) count
  hash.weight_words_loop { start := 0#usize, «end» := count } s out

/-- [nunatak::hash::oracle_words]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.oracle_words_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (a, s1) ← hash.four_words s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, s1, out1))

/-- [nunatak::hash::oracle_words]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.oracle_words_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, s1, out1) => hash.oracle_words_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [nunatak::hash::oracle_words]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.oracle_words
  (sid : Array Std.U8 64#usize) (first : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let s ← lift (Array.to_slice first)
  let s1 ← hash.coin sid s
  let out := alloc.vec.Vec.with_capacity (Array Std.U64 4#usize) count
  hash.oracle_words_loop { start := 0#usize, «end» := count } s1 out

/-- [nunatak::hash::weight_residues]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.weight_residues_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U32 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U32 11#usize))) (alloc.vec.Vec (Array Std.U32
    11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (a, s1) ← hash.eleven_residues s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, s1, out1))

/-- [nunatak::hash::weight_residues]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.weight_residues_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U32 11#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 11#usize))
  := do
  loop
    (fun (iter1, s1, out1) => hash.weight_residues_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [nunatak::hash::weight_residues]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.weight_residues
  (seed : Array Std.U8 32#usize) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 11#usize))
  := do
  let s ← hash.weights seed
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 11#usize) count
  hash.weight_residues_loop { start := 0#usize, «end» := count } s out

/-- [nunatak::hash::oracle_residues]: loop body 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop_body]
def _root_.nunatak_hash.hash.oracle_residues_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U32 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U32 11#usize))) (alloc.vec.Vec (Array Std.U32
    11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (a, s1) ← hash.eleven_residues s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, s1, out1))

/-- [nunatak::hash::oracle_residues]: loop 0:
    Source: 'nunatak/src/hash.rs' -/
@[rust_loop]
def _root_.nunatak_hash.hash.oracle_residues_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U32 11#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 11#usize))
  := do
  loop
    (fun (iter1, s1, out1) => hash.oracle_residues_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [nunatak::hash::oracle_residues]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.oracle_residues
  (sid : Array Std.U8 64#usize) (first : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 11#usize))
  := do
  let s ← lift (Array.to_slice first)
  let s1 ← hash.coin sid s
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 11#usize) count
  hash.oracle_residues_loop { start := 0#usize, «end» := count } s1 out

/-- [nunatak::hash::coin_head]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.coin_head
  (sid : Array Std.U8 64#usize) (first : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  let s ← hash.coin sid first
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [nunatak::hash::point_words]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.point_words
  (sid : Array Std.U8 64#usize) (input : Slice Std.U8) :
  Result (Array Std.U64 4#usize)
  := do
  let s ← hash.coin sid input
  let (a, _) ← hash.coin_words s
  ok a

/-- [nunatak::hash::point_residues]:
    Source: 'nunatak/src/hash.rs' -/
def _root_.nunatak_hash.hash.point_residues
  (sid : Array Std.U8 64#usize) (input : Slice Std.U8) :
  Result (Array Std.U32 11#usize)
  := do
  let s ← hash.coin sid input
  let (a, _) ← hash.coin_residues s
  ok a

end nunatak_hash
