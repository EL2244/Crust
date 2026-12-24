-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWiderHash.Types
import Rust.RimeWiderHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider_hash

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_wider_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_wider_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_wider_hash.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_wider_hash.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [rime_wider::wipe::{rime_wider::wipe::Wiped<T>}::new]:
    Source: 'rime-wider/src/wipe.rs' -/
def _root_.rime_wider_hash.wipe.Wiped.new
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (zero : T) :
  Result (wipe.Wiped T)
  := do
  ok zero

/-- [rime_wider::wipe::{impl core::ops::drop::Drop for rime_wider::wipe::Wiped<T>}::drop]:
    Source: 'rime-wider/src/wipe.rs' -/
def _root_.rime_wider_hash.wipe.Wiped.Insts.CoreOpsDropDrop.drop
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (self : wipe.Wiped T) :
  Result (wipe.Wiped T)
  := do
  let t ← zeroizeZeroizeInst.zeroize self
  ok t

/-- [rime_wider::keygen::IDENTITY]
    Source: 'rime-wider/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.rime_wider_hash.keygen.IDENTITY : Std.Usize := 2592#usize

/-- [rime_wider::ext::identity]:
    Source: 'rime-wider/src/ext.rs' -/
def _root_.rime_wider_hash.ext.identity
  (seed : Array Std.U8 32#usize) : Result (alloc.vec.Vec Std.U8) := do
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 keygen.IDENTITY
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 4896#usize
  let sk ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let (s1, _) ← lift (alloc.vec.Vec.deref_mut sk)
  let (b, s2, _) ← mldsa.sign.keygen mldsa.params.Set.MlDsa87 seed s s1
  if b
  then ok (deref_mut_back s2)
  else ok (alloc.vec.Vec.new Std.U8)

/-- [rime_wider::keygen::SIGNATURE]
    Source: 'rime-wider/src/keygen.rs' -/
@[global_simps, irreducible] def _root_.rime_wider_hash.keygen.SIGNATURE : Std.Usize := 4627#usize

/-- [rime_wider::ext::sign]:
    Source: 'rime-wider/src/ext.rs' -/
def _root_.rime_wider_hash.ext.sign
  (seed : Array Std.U8 32#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 keygen.IDENTITY
  let pk ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 4896#usize
  let sk ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let (s, _) ← lift (alloc.vec.Vec.deref_mut pk)
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sk)
  let (made, _, s2) ← mldsa.sign.keygen mldsa.params.Set.MlDsa87 seed s s1
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 keygen.SIGNATURE
  if made
  then
    let v2 := deref_mut_back s2
    let s3 := alloc.vec.Vec.deref v2
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sig)
    let (b, s5) ← mldsa.sign.sign mldsa.params.Set.MlDsa87 s3 ctx msg rnd s4
    if b
    then let sig1 := deref_mut_back1 s5
         ok (some sig1)
    else ok none
  else ok none

/-- [rime_wider::ext::verify]:
    Source: 'rime-wider/src/ext.rs' -/
def _root_.rime_wider_hash.ext.verify
  (vk : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let b ← mldsa.listed.filled mldsa.params.Set.MlDsa87 vk
  if b
  then mldsa.verify.verify mldsa.params.Set.MlDsa87 vk ctx msg sig
  else ok false

/-- [rime_wider::hash::read]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.read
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

/-- [rime_wider::hash::blocks]: loop body 0:
    Source: 'rime-wider/src/hash.rs' -/
@[rust_loop_body]
def _root_.rime_wider_hash.hash.blocks_loop.body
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

/-- [rime_wider::hash::blocks]: loop 0:
    Source: 'rime-wider/src/hash.rs' -/
@[rust_loop]
def _root_.rime_wider_hash.hash.blocks_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (stream : mldsa.keccak.Stream) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, out1, stream1) => hash.blocks_loop.body iter1 out1 stream1)
    (iter, out, stream)

/-- [rime_wider::hash::blocks]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.blocks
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
  hash.blocks_loop { start := 0#usize, «end» := count } out stream

/-- [rime_wider::hash::deal_key]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.deal_key
  (seed : Array Std.U8 64#usize) (row : Array Std.U8 64#usize)
  (origin : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8, 45#u8, 107#u8, 101#u8,
        121#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice row)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice origin)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let s4 ← mldsa.keccak.Xof.finish x3
  let (s5, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  let a1 := index_mut_back s6
  ok a1

/-- [rime_wider::hash::deal]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.deal
  (seed : Array Std.U8 64#usize) (purpose : Std.U8) (index : Std.U64)
  (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ purpose ]))
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U64.to_le_bytes index)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  hash.read x3 len

/-- [rime_wider::hash::parcel_pad]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.parcel_pad
  (shared : Array Std.U8 32#usize) (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 112#u8, 97#u8, 114#u8, 99#u8, 101#u8, 108#u8, 45#u8,
        112#u8, 97#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice shared)
  let x1 ← mldsa.keccak.Xof.with x s1
  hash.read x1 len

/-- [rime_wider::hash::parcel_digest]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.parcel_digest
  (parcel : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 112#u8, 97#u8, 114#u8, 99#u8, 101#u8, 108#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x parcel
  mldsa.keccak.Xof.digest64 x1

/-- [rime_wider::hash::seeds_tag]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.seeds_tag
  (head : Array Std.U8 64#usize) (party1 : Std.U16) (seeds : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 115#u8, 101#u8, 101#u8, 100#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice head)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 seeds
  mldsa.keccak.Xof.digest64 x3

/-- [rime_wider::hash::head]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.head (record : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 104#u8, 101#u8, 97#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x record
  mldsa.keccak.Xof.digest64 x1

/-- [rime_wider::hash::group]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.group (record : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 103#u8, 114#u8, 111#u8, 117#u8, 112#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x record
  mldsa.keccak.Xof.digest64 x1

/-- [rime_wider::hash::piece]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.piece
  (seed : Slice Std.U8) (salt : Array Std.U8 64#usize) (place : Std.Usize)
  (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 112#u8, 105#u8, 101#u8, 99#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x seed
  let s1 ← lift (Array.to_slice salt)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let i ← lift (UScalar.cast .U64 place)
  let a ← lift (core.num.U64.to_le_bytes i)
  let s2 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s2
  hash.blocks x3 count

/-- [rime_wider::hash::group_key]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.group_key
  (g : Std.U64) (seeds : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 103#u8, 114#u8, 111#u8, 117#u8, 112#u8, 45#u8, 107#u8,
        101#u8, 121#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let a ← lift (core.num.U64.to_le_bytes g)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 seeds
  let a1 := Array.repeat 32#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let s2 ← mldsa.keccak.Xof.finish x2
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a2 := index_mut_back s4
  ok a2

/-- [rime_wider::hash::noise]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.noise
  (key : Array Std.U8 32#usize) (salt : Array Std.U8 64#usize)
  (place : Std.U64) (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 110#u8, 111#u8, 105#u8, 115#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice key)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice salt)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U64.to_le_bytes place)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  hash.blocks x3 count

/-- [rime_wider::hash::token]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.token
  (gid : Array Std.U8 64#usize) (party1 : Std.U16)
  (key : Array Std.U8 32#usize) (fresh : Array Std.U8 48#usize) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 116#u8, 111#u8, 107#u8, 101#u8, 110#u8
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

/-- [rime_wider::hash::nonce]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.nonce
  (token : Array Std.U8 64#usize) (k : Std.U16) (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 110#u8, 111#u8, 110#u8, 99#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice token)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes k)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  hash.blocks x2 count

/-- [rime_wider::hash::seed]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.seed
  (token : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 48#usize))
  := do
  let a := Array.repeat 48#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 48#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 115#u8, 101#u8, 101#u8, 100#u8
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

/-- [rime_wider::hash::commit]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.commit
  (gid : Array Std.U8 64#usize) (party1 : Std.U16) (seed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 seed
  mldsa.keccak.Xof.digest64 x3

/-- [rime_wider::hash::commit_pad]: loop body 0:
    Source: 'rime-wider/src/hash.rs' -/
@[rust_loop_body]
def _root_.rime_wider_hash.hash.commit_pad_loop.body
  (first : Std.Usize) (len : Std.Usize) (head : mldsa.keccak.Xof)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec Std.U8))) (wipe.Wiped (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let x ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone head
    let i ← first + m
    let i1 ← lift (UScalar.cast .U16 i)
    let a ← lift (core.num.U16.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let x1 ← mldsa.keccak.Xof.with x s
    let s1 ← mldsa.keccak.Xof.finish x1
    let i2 ← m * len
    let i3 ← m + 1#usize
    let i4 ← i3 * len
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) out { start := i2, «end» := i4 }
    let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
    let v := index_mut_back s3
    ok (cont (iter1, v))

/-- [rime_wider::hash::commit_pad]: loop 0:
    Source: 'rime-wider/src/hash.rs' -/
@[rust_loop]
def _root_.rime_wider_hash.hash.commit_pad_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.Usize) (len : Std.Usize)
  (head : mldsa.keccak.Xof) (out : wipe.Wiped (alloc.vec.Vec Std.U8)) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => hash.commit_pad_loop.body first len head iter1 out1)
    (iter, out)

/-- [rime_wider::hash::commit_pad]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.commit_pad
  (gid : Array Std.U8 64#usize) (party1 : Std.U16) (seed : Slice Std.U8)
  (first : Std.Usize) (count : Std.Usize) (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 45#u8,
        112#u8, 97#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let head ← mldsa.keccak.Xof.with x2 seed
  let i ← count * len
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  hash.commit_pad_loop { start := 0#usize, «end» := count } first len head out

/-- [rime_wider::hash::session]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.session
  (gid : Array Std.U8 64#usize) (mu : Array Std.U8 64#usize)
  (signers : Std.U64) (digests : Slice Std.U8) (sum : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 115#u8, 101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice mu)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U64.to_le_bytes signers)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let x4 ← mldsa.keccak.Xof.with x3 digests
  let x5 ← mldsa.keccak.Xof.with x4 sum
  mldsa.keccak.Xof.digest64 x5

/-- [rime_wider::hash::label]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.label
  (session : Array Std.U8 64#usize) (hashes : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 108#u8, 97#u8, 98#u8, 101#u8, 108#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice session)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 hashes
  mldsa.keccak.Xof.digest64 x2

/-- [rime_wider::hash::pad]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.pad
  (token : Array Std.U8 64#usize) (label : Array Std.U8 64#usize)
  (draw : Std.U16) (count : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 20#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 115#u8, 99#u8, 111#u8, 114#u8, 101#u8, 45#u8, 112#u8,
        97#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice token)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice label)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U16.to_le_bytes draw)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  hash.blocks x3 count

/-- [rime_wider::hash::coins]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.coins
  (token : Array Std.U8 64#usize) (label : Array Std.U8 64#usize)
  (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 99#u8, 111#u8, 105#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice token)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice label)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  hash.read x2 len

/-- [rime_wider::hash::mask]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.mask
  (pair : Slice Std.U8) (label : Array Std.U8 64#usize) (k : Std.U16)
  (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 109#u8, 97#u8, 115#u8, 107#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x pair
  let s1 ← lift (Array.to_slice label)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let a ← lift (core.num.U16.to_le_bytes k)
  let s2 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s2
  hash.read x3 len

/-- [rime_wider::hash::own_key]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.own_key
  (party1 : Std.U16) (seeds : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 111#u8, 119#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s1 ← lift (Array.to_slice a)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 seeds
  let a1 := Array.repeat 32#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let s2 ← mldsa.keccak.Xof.finish x2
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a2 := index_mut_back s4
  ok a2

/-- [rime_wider::hash::sub_seed]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.sub_seed
  (seed : Array Std.U8 64#usize) (label : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 115#u8, 117#u8, 98#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 label
  let s2 ← mldsa.keccak.Xof.finish x2
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a1 := index_mut_back s4
  ok a1

/-- [rime_wider::hash::sub_seed64]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.sub_seed64
  (seed : Array Std.U8 64#usize) (label : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 115#u8, 117#u8, 98#u8, 45#u8, 115#u8, 101#u8, 101#u8,
        100#u8, 45#u8, 54#u8, 52#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 label
  let s2 ← mldsa.keccak.Xof.finish x2
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a1 := index_mut_back s4
  ok a1

/-- [rime_wider::hash::run]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.run
  (seed : Array Std.U8 64#usize) (did : Array Std.U8 64#usize)
  (fresh : Array Std.U8 32#usize) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 114#u8, 117#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice did)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice fresh)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let s4 ← mldsa.keccak.Xof.finish x3
  let (s5, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  let a1 := index_mut_back s6
  ok a1

/-- [rime_wider::hash::draw]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.draw
  (run : Array Std.U8 64#usize) («name» : Slice Std.U8) (x : Std.U64)
  (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let x1 ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice run)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let x3 ← mldsa.keccak.Xof.with x2 «name»
  let a ← lift (core.num.U64.to_le_bytes x)
  let s2 ← lift (Array.to_slice a)
  let x4 ← mldsa.keccak.Xof.with x3 s2
  hash.read x4 len

/-- [rime_wider::hash::coin_commitment]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.coin_commitment
  (did : Array Std.U8 64#usize) (party1 : Std.U16) (cts : Slice Std.U8)
  (coin : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 26#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 99#u8, 111#u8, 105#u8, 110#u8, 45#u8, 99#u8, 111#u8,
        109#u8, 109#u8, 105#u8, 116#u8, 109#u8, 101#u8, 110#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 cts
  let x4 ← mldsa.keccak.Xof.with x3 coin
  mldsa.keccak.Xof.digest64 x4

/-- [rime_wider::hash::contribution]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.contribution
  (did : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  (party1 : Std.U16) (opening : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 23#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 99#u8, 111#u8, 110#u8, 116#u8, 114#u8, 105#u8, 98#u8,
        117#u8, 116#u8, 105#u8, 111#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice view)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let x4 ← mldsa.keccak.Xof.with x3 opening
  mldsa.keccak.Xof.digest64 x4

/-- [rime_wider::hash::keygen_mask]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.keygen_mask
  (key : Array Std.U8 32#usize) (salt : Array Std.U8 64#usize)
  (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 45#u8,
        109#u8, 97#u8, 115#u8, 107#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice key)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice salt)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  hash.read x2 len

/-- [rime_wider::hash::seal]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_wider_hash.hash.seal
  (pair : Array Std.U8 32#usize) (place : Std.Usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 115#u8, 101#u8, 97#u8, 108#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice pair)
  let x1 ← mldsa.keccak.Xof.with x s1
  let i ← lift (UScalar.cast .U64 place)
  let a1 ← lift (core.num.U64.to_le_bytes i)
  let s2 ← lift (Array.to_slice a1)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← mldsa.keccak.Xof.finish x2
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  let a2 := index_mut_back s5
  ok a2

/-- [rime_wider::labels::h]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.h
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let x ← mldsa.keccak.Xof.shake256
  let x1 ← mldsa.keccak.Xof.with x a
  let x2 ← mldsa.keccak.Xof.with x1 b
  mldsa.keccak.Xof.digest64 x2

/-- [rime_wider::labels::matrix]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.matrix
  (rho : Array Std.U8 32#usize) : Result (mldsa.ring.Matrix × Bool) := do
  mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 rho

/-- [rime_wider::labels::sets]: loop body 1:
    Source: 'rime-wider/src/labels.rs' -/
@[rust_loop_body]
def _root_.rime_wider_hash.labels.sets_loop0_loop0.body
  (n : Std.U16) (g : Std.Usize) (top : Std.U32) (stream : mldsa.keccak.Stream)
  (held : Std.U64) (count : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × Std.U64 × Std.Usize)
    (mldsa.keccak.Stream × Std.U64))
  := do
  if count < g
  then
    let (i, stream1) ← mldsa.keccak.Stream.byte stream
    let b ← lift (core.convert.num.FromU32U8.from i)
    if b < top
    then
      let i1 ← lift (core.convert.num.FromU32U16.from n)
      let i2 ← b % i1
      let one ← 1#u64 <<< i2
      let i3 ← lift (held &&& one)
      if i3 = 0#u64
      then
        let held1 ← lift (held ||| one)
        let count1 ← count + 1#usize
        ok (cont (stream1, held1, count1))
      else ok (cont (stream1, held, count))
    else ok (cont (stream1, held, count))
  else ok (done (stream, held))

/-- [rime_wider::labels::sets]: loop 1:
    Source: 'rime-wider/src/labels.rs' -/
@[rust_loop]
def _root_.rime_wider_hash.labels.sets_loop0_loop0
  (n : Std.U16) (stream : mldsa.keccak.Stream) (g : Std.Usize) (top : Std.U32)
  (held : Std.U64) (count : Std.Usize) :
  Result (mldsa.keccak.Stream × Std.U64)
  := do
  loop
    (fun (stream1, held1, count1) => labels.sets_loop0_loop0.body n g top
      stream1 held1 count1)
    (stream, held, count)

/-- [rime_wider::labels::sets]: loop body 0:
    Source: 'rime-wider/src/labels.rs' -/
@[rust_loop_body]
def _root_.rime_wider_hash.labels.sets_loop0.body
  (n : Std.U16) (g : Std.Usize) (top : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (stream1, held) ← labels.sets_loop0_loop0 n stream g top 0#u64 0#usize
    let out1 ← alloc.vec.Vec.push out held
    ok (cont (iter1, stream1, out1))

/-- [rime_wider::labels::sets]: loop 0:
    Source: 'rime-wider/src/labels.rs' -/
@[rust_loop]
def _root_.rime_wider_hash.labels.sets_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.U16)
  (stream : mldsa.keccak.Stream) (g : Std.Usize) (top : Std.U32)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, stream1, out1) => labels.sets_loop0.body n g top iter1 stream1
      out1)
    (iter, stream, out)

/-- [rime_wider::labels::sets]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.sets
  (head : Slice Std.U8) (n : Std.U16) (g : Std.U16) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let x ← mldsa.keccak.Xof.shake256
  let x1 ← mldsa.keccak.Xof.with x head
  let stream ← mldsa.keccak.Xof.finish x1
  let g1 ← lift (core.convert.num.FromUsizeU16.from g)
  let i ← lift (core.convert.num.FromU32U16.from n)
  let i1 ← 256#u32 % i
  let top ← 256#u32 - i1
  let out := alloc.vec.Vec.with_capacity Std.U64 m
  labels.sets_loop0 { start := 0#usize, «end» := m } n stream g1 top out

/-- [rime_wider::labels::row]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.row (numbers : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 114#u8, 111#u8, 119#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x numbers
  mldsa.keccak.Xof.digest64 x1

/-- [rime_wider::labels::enrolments]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.enrolments
  (all : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 101#u8, 110#u8, 114#u8, 111#u8, 108#u8, 109#u8, 101#u8,
        110#u8, 116#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x all
  mldsa.keccak.Xof.digest64 x1

/-- [rime_wider::labels::record_tag]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.record_tag
  (shared : Array Std.U8 32#usize) (i : Std.U16) (gid : Array Std.U8 64#usize)
  :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 114#u8, 101#u8, 99#u8, 111#u8, 114#u8, 100#u8, 45#u8,
        116#u8, 97#u8, 103#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice shared)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes i)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice gid)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  mldsa.keccak.Xof.digest32 x3

/-- [rime_wider::labels::description]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.description
  (description : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 31#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 100#u8, 101#u8, 115#u8, 99#u8, 114#u8, 105#u8, 112#u8,
        116#u8, 105#u8, 111#u8, 110#u8, 45#u8, 102#u8, 111#u8, 114#u8, 45#u8,
        112#u8, 97#u8, 100#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x description
  mldsa.keccak.Xof.digest64 x1

/-- [rime_wider::labels::entry]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.entry
  (did : Array Std.U8 64#usize) («over» : Array Std.U8 64#usize) (r : Std.U8)
  (j : Std.U16) (body : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 101#u8, 110#u8, 116#u8, 114#u8, 121#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice «over»)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ r ]))
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let a ← lift (core.num.U16.to_le_bytes j)
  let s4 ← lift (Array.to_slice a)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  let x5 ← mldsa.keccak.Xof.with x4 body
  mldsa.keccak.Xof.digest64 x5

/-- [rime_wider::labels::view]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.view
  (view : Array Std.U8 64#usize) (r : Std.U8) (entries : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 118#u8, 105#u8, 101#u8, 119#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice view)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ r ]))
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 entries
  mldsa.keccak.Xof.digest64 x3

/-- [rime_wider::labels::pair]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.pair
  (did : Array Std.U8 64#usize) (first : Array Std.U8 64#usize) (i : Std.U16)
  (j : Std.U16) (by_i : Array Std.U8 32#usize) (by_j : Array Std.U8 32#usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 112#u8, 97#u8, 105#u8, 114#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice first)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U16.to_le_bytes i)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let a1 ← lift (core.num.U16.to_le_bytes j)
  let s4 ← lift (Array.to_slice a1)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  let s5 ← lift (Array.to_slice by_i)
  let x5 ← mldsa.keccak.Xof.with x4 s5
  let s6 ← lift (Array.to_slice by_j)
  let x6 ← mldsa.keccak.Xof.with x5 s6
  let a2 := Array.repeat 32#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a2
  let s7 ← mldsa.keccak.Xof.finish x6
  let (s8, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s9) ← mldsa.keccak.Stream.squeeze s7 s8
  let a3 := index_mut_back s9
  ok a3

/-- [rime_wider::labels::seed_digest]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.seed_digest
  (did : Array Std.U8 64#usize) (first : Array Std.U8 64#usize)
  (place : Std.Usize) (seed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 100#u8, 105#u8,
        103#u8, 101#u8, 115#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice first)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let i ← lift (UScalar.cast .U64 place)
  let a ← lift (core.num.U64.to_le_bytes i)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let x4 ← mldsa.keccak.Xof.with x3 seed
  mldsa.keccak.Xof.digest64 x4

/-- [rime_wider::labels::salt]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.salt
  (did : Array Std.U8 64#usize) (first : Array Std.U8 64#usize)
  (coins : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 115#u8, 97#u8, 108#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice first)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 coins
  let stream ← mldsa.keccak.Xof.finish x3
  let salt := Array.repeat 64#usize 0#u8
  let rho := Array.repeat 32#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut salt)
  let (stream1, s4) ← mldsa.keccak.Stream.squeeze stream s3
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut rho)
  let (_, s6) ← mldsa.keccak.Stream.squeeze stream1 s5
  let salt1 := to_slice_mut_back s4
  let rho1 := to_slice_mut_back1 s6
  ok (salt1, rho1)

/-- [rime_wider::labels::draw_on]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.draw_on
  (run : Array Std.U8 64#usize) («name» : Slice Std.U8)
  (on : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice run)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 «name»
  let s2 ← lift (Array.to_slice on)
  let x3 ← mldsa.keccak.Xof.with x2 s2
  let s3 ← mldsa.keccak.Xof.finish x3
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  let a1 := index_mut_back s5
  ok a1

/-- [rime_wider::labels::contribution_pad]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.contribution_pad
  (did : Array Std.U8 64#usize) (view : Array Std.U8 64#usize) (j : Std.U16)
  (sd : Slice Std.U8) (len : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 27#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 99#u8, 111#u8, 110#u8, 116#u8, 114#u8, 105#u8, 98#u8,
        117#u8, 116#u8, 105#u8, 111#u8, 110#u8, 45#u8, 112#u8, 97#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice view)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U16.to_le_bytes j)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let x4 ← mldsa.keccak.Xof.with x3 sd
  let s4 ← mldsa.keccak.Xof.finish x4
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  let v1 := deref_mut_back s6
  ok v1

/-- [rime_wider::labels::opening]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.opening
  (opening : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 111#u8, 112#u8, 101#u8, 110#u8, 105#u8, 110#u8, 103#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x opening
  mldsa.keccak.Xof.digest64 x1

/-- [rime_wider::labels::key_identifier]:
    Source: 'rime-wider/src/labels.rs' -/
def _root_.rime_wider_hash.labels.key_identifier
  (did : Array Std.U8 64#usize) (first : Array Std.U8 64#usize)
  (rho : Array Std.U8 32#usize) (gid : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 25#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 107#u8, 101#u8, 121#u8, 45#u8, 105#u8, 100#u8, 101#u8,
        110#u8, 116#u8, 105#u8, 102#u8, 105#u8, 101#u8, 114#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice did)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice first)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice rho)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let s4 ← lift (Array.to_slice gid)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  mldsa.keccak.Xof.digest64 x4

end rime_wider_hash
