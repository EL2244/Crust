-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLiveHash.Types
import Rust.AllLiveHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live_hash

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.all_live_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.all_live_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.all_live_hash.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.all_live_hash.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [all_live::wipe::{all_live::wipe::Wiped<T>}::new]:
    Source: 'all-live/src/wipe.rs' -/
def _root_.all_live_hash.wipe.Wiped.new
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (zero : T) :
  Result (wipe.Wiped T)
  := do
  ok zero

/-- [all_live::wipe::{impl core::ops::drop::Drop for all_live::wipe::Wiped<T>}::drop]:
    Source: 'all-live/src/wipe.rs' -/
def _root_.all_live_hash.wipe.Wiped.Insts.CoreOpsDropDrop.drop
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (self : wipe.Wiped T) :
  Result (wipe.Wiped T)
  := do
  let t ← zeroizeZeroizeInst.zeroize self
  ok t

/-- [all_live::hash::read]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.read
  (x : mldsa.keccak.Xof) (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ← mldsa.keccak.Xof.finish x
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let v1 := deref_mut_back s2
  ok v1

/-- [all_live::hash::read_blocks]: loop body 0:
    Source: 'all-live/src/hash.rs' -/
@[rust_loop_body]
def _root_.all_live_hash.hash.read_blocks_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (stream : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 136#usize))) × mldsa.keccak.Stream)
    (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 136#usize)) out m
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let a1 := to_slice_mut_back s1
    let v := index_mut_back a1
    ok (cont (iter1, v, stream1))

/-- [all_live::hash::read_blocks]: loop 0:
    Source: 'all-live/src/hash.rs' -/
@[rust_loop]
def _root_.all_live_hash.hash.read_blocks_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (stream : mldsa.keccak.Stream) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, out1, stream1) => hash.read_blocks_loop.body iter1 out1
      stream1)
    (iter, out, stream)

/-- [all_live::hash::read_blocks]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.read_blocks
  (x : mldsa.keccak.Xof) (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  let a := Array.repeat 136#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      count
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let stream ← mldsa.keccak.Xof.finish x
  hash.read_blocks_loop { start := 0#usize, «end» := count } out stream

/-- [all_live::hash::h]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.h
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (Array Std.U8 256#usize) := do
  let out := Array.repeat 256#usize 0#u8
  let x ← mldsa.keccak.Xof.shake256
  let x1 ← mldsa.keccak.Xof.with x a
  let x2 ← mldsa.keccak.Xof.with x1 b
  let s ← mldsa.keccak.Xof.finish x2
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (to_slice_mut_back s2)

/-- [all_live::hash::matrix]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.matrix (rho : Array Std.U8 32#usize) : Result mldsa.ring.Matrix := do
  mldsa.sample.expand_a mldsa.params.Set.MlDsa65 rho

/-- [all_live::hash::secret]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.secret
  (seed : Array Std.U8 64#usize) (one : Slice (Array Std.U32 256#usize))
  (two : Slice (Array Std.U32 256#usize)) :
  Result ((Slice (Array Std.U32 256#usize)) × (Slice (Array Std.U32
    256#usize)))
  := do
  let (_, one1, two1) ←
    mldsa.sample.expand_s mldsa.params.Set.MlDsa65 seed one two
  ok (one1, two1)

/-- [all_live::hash::dealing]: loop body 0:
    Source: 'all-live/src/hash.rs' -/
@[rust_loop_body]
def _root_.all_live_hash.hash.dealing_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let v ← Slice.index_usize keys j
    let s := alloc.vec.Vec.deref v
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [all_live::hash::dealing]: loop 0:
    Source: 'all-live/src/hash.rs' -/
@[rust_loop]
def _root_.all_live_hash.hash.dealing_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => hash.dealing_loop.body keys iter1 x1)
    (iter, x)

/-- [all_live::hash::dealing]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.dealing
  (seed : Array Std.U8 64#usize) (row : Array Std.U8 3#usize)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        100#u8, 101#u8, 97#u8, 108#u8, 105#u8, 110#u8, 103#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice row)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let i := Slice.len keys
  let x3 ← hash.dealing_loop { start := 0#usize, «end» := i } keys x2
  let a := Array.repeat 64#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s3 ← mldsa.keccak.Xof.finish x3
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  let a1 := index_mut_back s5
  ok a1

/-- [all_live::hash::deal]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.deal
  (seed : Array Std.U8 64#usize) (purpose : Std.U8) (party1 : Std.U16)
  (draw : Std.U16) (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        100#u8, 101#u8, 97#u8, 108#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ purpose ]))
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let a1 ← lift (core.num.U16.to_le_bytes draw)
  let s4 ← lift (Array.to_slice a1)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  hash.read x4 len

/-- [all_live::hash::parcel_pad]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.parcel_pad
  (shared : Array Std.U8 32#usize) (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        112#u8, 97#u8, 114#u8, 99#u8, 101#u8, 108#u8, 45#u8, 112#u8, 97#u8,
        100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice shared)
  let x1 ← mldsa.keccak.Xof.with x s1
  hash.read x1 len

/-- [all_live::hash::parcel_tag]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.parcel_tag
  (shared : Array Std.U8 32#usize) (party1 : Std.U16) (head : Slice Std.U8)
  (hidden : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        112#u8, 97#u8, 114#u8, 99#u8, 101#u8, 108#u8, 45#u8, 116#u8, 97#u8,
        103#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice shared)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 head
  let x4 ← mldsa.keccak.Xof.with x3 hidden
  mldsa.keccak.Xof.digest32 x4

/-- [all_live::hash::parcel_digest]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.parcel_digest
  (parcel : Slice Std.U8) : Result (Array Std.U8 32#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        112#u8, 97#u8, 114#u8, 99#u8, 101#u8, 108#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x parcel
  mldsa.keccak.Xof.digest32 x1

/-- [all_live::hash::group]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.group (record : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        103#u8, 114#u8, 111#u8, 117#u8, 112#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x record
  mldsa.keccak.Xof.digest64 x1

/-- [all_live::hash::token]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.token
  (gid : Array Std.U8 64#usize) (party1 : Std.U16)
  (key : Array Std.U8 32#usize) (fresh : Array Std.U8 48#usize) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        116#u8, 111#u8, 107#u8, 101#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice key)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let s4 ← lift (Array.to_slice fresh)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  let a1 := Array.repeat 64#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let s5 ← mldsa.keccak.Xof.finish x4
  let (s6, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
  let a2 := index_mut_back s7
  ok a2

/-- [all_live::hash::nonce]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.nonce
  (token : Array Std.U8 64#usize) (k : Std.U16) (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        110#u8, 111#u8, 110#u8, 99#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice token)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes k)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  hash.read_blocks x2 count

/-- [all_live::hash::seed]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.seed
  (token : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 48#usize))
  := do
  let a := Array.repeat 48#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 48#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        115#u8, 101#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice token)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← mldsa.keccak.Xof.finish x1
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a1 := index_mut_back s4
  ok a1

/-- [all_live::hash::commit]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.commit
  (gid : Array Std.U8 64#usize) (party1 : Std.U16) (seed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 seed
  mldsa.keccak.Xof.digest64 x3

/-- [all_live::hash::commit_pad]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.commit_pad
  (gid : Array Std.U8 64#usize) (party1 : Std.U16) (seed : Slice Std.U8)
  (k : Std.U16) (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 45#u8, 112#u8, 97#u8,
        100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 seed
  let a1 ← lift (core.num.U16.to_le_bytes k)
  let s3 ← lift (Array.to_slice a1)
  let x4 ← mldsa.keccak.Xof.with x3 s3
  hash.read x4 len

/-- [all_live::hash::session]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.session
  (gid : Array Std.U8 64#usize) (mu : Array Std.U8 64#usize)
  (digests : Slice Std.U8) (sum : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        115#u8, 101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice mu)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 digests
  let x4 ← mldsa.keccak.Xof.with x3 sum
  mldsa.keccak.Xof.digest64 x4

/-- [all_live::hash::label]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.label
  (session : Array Std.U8 64#usize) (hashes : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        108#u8, 97#u8, 98#u8, 101#u8, 108#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice session)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 hashes
  mldsa.keccak.Xof.digest64 x2

/-- [all_live::hash::pad]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.pad
  (token : Array Std.U8 64#usize) (label : Array Std.U8 64#usize)
  (draw : Std.U16) (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        115#u8, 99#u8, 111#u8, 114#u8, 101#u8, 45#u8, 112#u8, 97#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice token)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice label)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U16.to_le_bytes draw)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  hash.read_blocks x3 count

/-- [all_live::hash::coins]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.coins
  (token : Array Std.U8 64#usize) (label : Array Std.U8 64#usize)
  (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        99#u8, 111#u8, 105#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice token)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice label)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  hash.read x2 len

/-- [all_live::hash::mask]:
    Source: 'all-live/src/hash.rs' -/
def _root_.all_live_hash.hash.mask
  (pair : Slice Std.U8) (label : Array Std.U8 64#usize) (k : Std.U16)
  (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        97#u8, 108#u8, 108#u8, 45#u8, 108#u8, 105#u8, 118#u8, 101#u8, 47#u8,
        109#u8, 97#u8, 115#u8, 107#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x pair
  let s1 ← lift (Array.to_slice label)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let a ← lift (core.num.U16.to_le_bytes k)
  let s2 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s2
  hash.read x3 len

end all_live_hash
