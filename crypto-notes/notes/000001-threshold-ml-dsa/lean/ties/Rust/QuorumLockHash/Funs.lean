-- Written by code/translate.sh from the crate quorum-lock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.QuorumLockHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace quorum_lock_hash

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- [quorum_lock::field::ZERO]
    Source: 'quorum-lock/src/field.rs' -/
@[global_simps, irreducible]
def _root_.quorum_lock_hash.field.ZERO : Array Std.U32 9#usize := Array.repeat 9#usize 0#u32

/-- [quorum_lock::field::encode]:
    Source: 'quorum-lock/src/field.rs' -/
def _root_.quorum_lock_hash.field.encode
  (a : Array Std.U32 9#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← Array.index_usize a 1#usize
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< 23#i32
  let i5 ← i1 + i4
  let i6 ← Array.index_usize a 2#usize
  let i7 ← lift (UScalar.cast .U128 i6)
  let i8 ← i7 <<< 46#i32
  let i9 ← i5 + i8
  let i10 ← Array.index_usize a 3#usize
  let i11 ← lift (UScalar.cast .U128 i10)
  let i12 ← i11 <<< 69#i32
  let low ← i9 + i12
  let i13 ← Array.index_usize a 4#usize
  let i14 ← lift (UScalar.cast .U128 i13)
  let i15 ← i14 <<< 92#i32
  let i16 ← low + i15
  let i17 ← Array.index_usize a 5#usize
  let i18 ← i17 % 8192#u32
  let i19 ← lift (UScalar.cast .U128 i18)
  let i20 ← i19 <<< 115#i32
  let low1 ← i16 + i20
  let i21 ← Array.index_usize a 5#usize
  let i22 ← i21 / 8192#u32
  let i23 ← lift (UScalar.cast .U128 i22)
  let i24 ← Array.index_usize a 6#usize
  let i25 ← lift (UScalar.cast .U128 i24)
  let i26 ← i25 <<< 10#i32
  let i27 ← i23 + i26
  let i28 ← Array.index_usize a 7#usize
  let i29 ← lift (UScalar.cast .U128 i28)
  let i30 ← i29 <<< 33#i32
  let i31 ← i27 + i30
  let i32 ← Array.index_usize a 8#usize
  let i33 ← lift (UScalar.cast .U128 i32)
  let i34 ← i33 <<< 56#i32
  let high ← i31 + i34
  let a1 ← lift (core.num.U128.to_le_bytes low1)
  let s ← lift (Array.to_slice a1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let a2 ← lift (core.num.U128.to_le_bytes high)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a2
      { «end» := 10#usize }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [quorum_lock::hash::uniform]: loop body 0:
    Source: 'quorum-lock/src/hash.rs' -/
@[rust_loop_body]
def _root_.quorum_lock_hash.hash.uniform_loop.body
  (stream : mldsa.keccak.Stream) (a : Array Std.U32 9#usize) (k : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U32 9#usize) ×
    Std.Usize) ((Array Std.U32 9#usize) × mldsa.keccak.Stream))
  := do
  if k < 9#usize
  then
    let b := Array.repeat 3#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let b1 := to_slice_mut_back s1
    let i ← Array.index_usize b1 0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← Array.index_usize b1 1#usize
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← i3 <<< 8#i32
    let i5 ← i1 + i4
    let i6 ← Array.index_usize b1 2#usize
    let i7 ← i6 % 128#u8
    let i8 ← lift (UScalar.cast .U32 i7)
    let i9 ← i8 <<< 16#i32
    let i10 ← i5 + i9
    let a1 ← Array.update a k i10
    let i11 ← Array.index_usize a1 k
    let b2 ← ct.open core.core.marker.CopyBool (i11 < mldsa.ring.Q)
    if b2
    then let k1 ← k + 1#usize
         ok (cont (stream1, a1, k1))
    else ok (cont (stream1, a1, k))
  else ok (done (a, stream))

/-- [quorum_lock::hash::uniform]: loop 0:
    Source: 'quorum-lock/src/hash.rs' -/
@[rust_loop]
def _root_.quorum_lock_hash.hash.uniform_loop
  (stream : mldsa.keccak.Stream) (a : Array Std.U32 9#usize) (k : Std.Usize) :
  Result ((Array Std.U32 9#usize) × mldsa.keccak.Stream)
  := do
  loop
    (fun (stream1, a1, k1) => hash.uniform_loop.body stream1 a1 k1)
    (stream, a, k)

/-- [quorum_lock::hash::uniform]:
    Source: 'quorum-lock/src/hash.rs' -/
@[reducible]
def _root_.quorum_lock_hash.hash.uniform
  (stream : mldsa.keccak.Stream) :
  Result ((Array Std.U32 9#usize) × mldsa.keccak.Stream)
  := do
  hash.uniform_loop stream field.ZERO 0#usize

/-- [quorum_lock::hash::coefficients]: loop body 0:
    Source: 'quorum-lock/src/hash.rs' -/
@[rust_loop_body]
def _root_.quorum_lock_hash.hash.coefficients_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32
    9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (a, stream1) ← hash.uniform stream
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, stream1, out1))

/-- [quorum_lock::hash::coefficients]: loop 0:
    Source: 'quorum-lock/src/hash.rs' -/
@[rust_loop]
def _root_.quorum_lock_hash.hash.coefficients_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, stream1, out1) => hash.coefficients_loop.body iter1 stream1
      out1)
    (iter, stream, out)

/-- [quorum_lock::hash::coefficients]:
    Source: 'quorum-lock/src/hash.rs' -/
def _root_.quorum_lock_hash.hash.coefficients
  (seed : Array Std.U8 32#usize) («instance» : Array Std.U8 32#usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        113#u8, 117#u8, 111#u8, 114#u8, 117#u8, 109#u8, 45#u8, 108#u8, 111#u8,
        99#u8, 107#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice «instance»)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let stream ← mldsa.keccak.Xof.finish x2
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) count
  hash.coefficients_loop { start := 0#usize, «end» := count } stream out

/-- [quorum_lock::hash::digest]:
    Source: 'quorum-lock/src/hash.rs' -/
def _root_.quorum_lock_hash.hash.digest
  («instance» : Array Std.U8 32#usize) (message : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let out := Array.repeat 48#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        113#u8, 117#u8, 111#u8, 114#u8, 117#u8, 109#u8, 45#u8, 108#u8, 111#u8,
        99#u8, 107#u8, 47#u8, 100#u8, 105#u8, 103#u8, 101#u8, 115#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice «instance»)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 message
  let s2 ← mldsa.keccak.Xof.finish x2
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  ok (to_slice_mut_back s4)

/-- [quorum_lock::K]
    Source: 'quorum-lock/src/lib.rs' -/
@[global_simps, irreducible] def K : Std.Usize := 5#usize

/-- [quorum_lock::hash::multipliers]: loop body 0:
    Source: 'quorum-lock/src/hash.rs' -/
@[rust_loop_body]
def _root_.quorum_lock_hash.hash.multipliers_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : Array (Array Std.U32 9#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array (Array Std.U32 9#usize) 5#usize)) (Array (Array Std.U32 9#usize)
    5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (a, stream1) ← hash.uniform stream
    let a1 ← Array.update out k a
    ok (cont (iter1, stream1, a1))

/-- [quorum_lock::hash::multipliers]: loop 0:
    Source: 'quorum-lock/src/hash.rs' -/
@[rust_loop]
def _root_.quorum_lock_hash.hash.multipliers_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : Array (Array Std.U32 9#usize) 5#usize) :
  Result (Array (Array Std.U32 9#usize) 5#usize)
  := do
  loop
    (fun (iter1, stream1, out1) => hash.multipliers_loop.body iter1 stream1
      out1)
    (iter, stream, out)

/-- [quorum_lock::hash::multipliers]:
    Source: 'quorum-lock/src/hash.rs' -/
def _root_.quorum_lock_hash.hash.multipliers
  (digest : Array Std.U8 48#usize) :
  Result (Array (Array Std.U32 9#usize) 5#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        113#u8, 117#u8, 111#u8, 114#u8, 117#u8, 109#u8, 45#u8, 108#u8, 111#u8,
        99#u8, 107#u8, 47#u8, 109#u8, 117#u8, 108#u8, 116#u8, 105#u8, 112#u8,
        108#u8, 105#u8, 101#u8, 114#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice digest)
  let x1 ← mldsa.keccak.Xof.with x s1
  let stream ← mldsa.keccak.Xof.finish x1
  let out := Array.repeat 5#usize field.ZERO
  hash.multipliers_loop { start := 0#usize, «end» := K } stream out

/-- [quorum_lock::hash::salt]:
    Source: 'quorum-lock/src/hash.rs' -/
def _root_.quorum_lock_hash.hash.salt
  (seed : Array Std.U8 32#usize) (i : Std.U8) (digest : Array Std.U8 48#usize)
  (payload : Slice Std.U8) :
  Result (Array Std.U8 16#usize)
  := do
  let out := Array.repeat 16#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        113#u8, 117#u8, 111#u8, 114#u8, 117#u8, 109#u8, 45#u8, 108#u8, 111#u8,
        99#u8, 107#u8, 47#u8, 115#u8, 97#u8, 108#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice digest)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let x4 ← mldsa.keccak.Xof.with x3 payload
  let s4 ← mldsa.keccak.Xof.finish x4
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  ok (to_slice_mut_back s6)

/-- [quorum_lock::hash::on_value]:
    Source: 'quorum-lock/src/hash.rs' -/
def _root_.quorum_lock_hash.hash.on_value
  (label : Slice Std.U8) (digest : Array Std.U8 48#usize)
  (salt : Array Std.U8 16#usize) (parties : Slice Std.U8)
  (value : Array Std.U32 9#usize) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let bytes := alloc.vec.Vec.with_capacity Std.U8 26#usize
  let bytes1 ← field.encode value bytes
  let x ← mldsa.keccak.Xof.labelled label
  let s ← lift (Array.to_slice digest)
  let x1 ← mldsa.keccak.Xof.with x s
  let s1 ← lift (Array.to_slice salt)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let x3 ← mldsa.keccak.Xof.with x2 parties
  let s2 := alloc.vec.Vec.deref bytes1
  let x4 ← mldsa.keccak.Xof.with x3 s2
  let s3 ← mldsa.keccak.Xof.finish x4
  let (_, out1) ← mldsa.keccak.Stream.squeeze s3 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes1
  ok out1

/-- [quorum_lock::hash::tag]:
    Source: 'quorum-lock/src/hash.rs' -/
def _root_.quorum_lock_hash.hash.tag
  (digest : Array Std.U8 48#usize) (salt : Array Std.U8 16#usize) (i : Std.U8)
  (j : Std.U8) (value : Array Std.U32 9#usize) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        113#u8, 117#u8, 111#u8, 114#u8, 117#u8, 109#u8, 45#u8, 108#u8, 111#u8,
        99#u8, 107#u8, 47#u8, 116#u8, 97#u8, 103#u8
        ]))
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, j ]))
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s3 ← hash.on_value s digest salt s1 value s2
  ok (deref_mut_back s3)

/-- [quorum_lock::hash::check]:
    Source: 'quorum-lock/src/hash.rs' -/
def _root_.quorum_lock_hash.hash.check
  (digest : Array Std.U8 48#usize) (salt : Array Std.U8 16#usize) (i : Std.U8)
  (key : Array Std.U32 9#usize) :
  Result (Array Std.U8 24#usize)
  := do
  let out := Array.repeat 24#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        113#u8, 117#u8, 111#u8, 114#u8, 117#u8, 109#u8, 45#u8, 108#u8, 111#u8,
        99#u8, 107#u8, 47#u8, 99#u8, 104#u8, 101#u8, 99#u8, 107#u8
        ]))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s3 ← hash.on_value s digest salt s1 key s2
  ok (to_slice_mut_back s3)

/-- [quorum_lock::hash::pad]:
    Source: 'quorum-lock/src/hash.rs' -/
def _root_.quorum_lock_hash.hash.pad
  (digest : Array Std.U8 48#usize) (salt : Array Std.U8 16#usize) (i : Std.U8)
  (key : Array Std.U32 9#usize) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        113#u8, 117#u8, 111#u8, 114#u8, 117#u8, 109#u8, 45#u8, 108#u8, 111#u8,
        99#u8, 107#u8, 47#u8, 112#u8, 97#u8, 100#u8
        ]))
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s3 ← hash.on_value s digest salt s1 key s2
  ok (deref_mut_back s3)

end quorum_lock_hash
