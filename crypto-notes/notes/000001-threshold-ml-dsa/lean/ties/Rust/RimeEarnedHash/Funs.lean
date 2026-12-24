-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHash.Types
import Rust.RimeEarnedHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned_hash

variable [X : Ext]

/-- [rime::parts::shake256]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime_earned_hash.rime.parts.shake256
  (input : Slice Std.U8) (out : Slice Std.U8) : Result (Slice Std.U8) := do
  rime.hash.shake256 input out

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_earned_hash.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_earned_hash.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_earned_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_earned_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- [rime::parts::f]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime_earned_hash.rime.parts.f
  (key : Array Std.U8 32#usize) (purpose : Std.U8) (first : Std.U32)
  (label : Array Std.U8 64#usize) (out : Slice (Array Std.U8 136#usize)) :
  Result (Slice (Array Std.U8 136#usize))
  := do
  let i := Slice.len out
  let w ← rime.hash.f key purpose first i label
  let s := alloc.vec.Vec.deref w
  core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 136#usize
    core.marker.CopyU8) out s

/-- [rime::parts::identity]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime_earned_hash.rime.parts.identity
  (seed : Array Std.U8 32#usize) : Result (alloc.vec.Vec Std.U8) := do
  rime.ext.identity seed

/-- [rime::parts::sign]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime_earned_hash.rime.parts.sign
  (seed : Array Std.U8 32#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  rime.ext.sign seed ctx msg rnd

/-- [rime::parts::verify]:
    Source: 'rime/src/parts.rs' -/
def _root_.rime_earned_hash.rime.parts.verify
  (vk : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  rime.ext.verify vk ctx msg sig

/-- [rime_earned::capped::wipe::{rime_earned::capped::wipe::Wiped<T>}::new]:
    Source: 'rime-earned/src/capped/wipe.rs' -/
def _root_.rime_earned_hash.capped.wipe.Wiped.new
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (zero : T) :
  Result (capped.wipe.Wiped T)
  := do
  ok zero

/-- [rime_earned::capped::wipe::{impl core::ops::drop::Drop for rime_earned::capped::wipe::Wiped<T>}::drop]:
    Source: 'rime-earned/src/capped/wipe.rs' -/
def _root_.rime_earned_hash.capped.wipe.Wiped.Insts.CoreOpsDropDrop.drop
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T)
  (self : capped.wipe.Wiped T) :
  Result (capped.wipe.Wiped T)
  := do
  let t ← zeroizeZeroizeInst.zeroize self
  ok t

/-- [rime_earned::pieces::ramp::read]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.read
  (x : mldsa.keccak.Xof) (len : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 len
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s ← mldsa.keccak.Xof.finish x
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let v1 := deref_mut_back s2
  ok v1

/-- [rime_earned::pieces::ramp::blocks]: loop body 0:
    Source: 'rime-wider/src/hash.rs' -/
@[rust_loop_body]
def _root_.rime_earned_hash.pieces.ramp.blocks_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (stream : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 136#usize))) × mldsa.keccak.Stream)
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))))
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

/-- [rime_earned::pieces::ramp::blocks]: loop 0:
    Source: 'rime-wider/src/hash.rs' -/
@[rust_loop]
def _root_.rime_earned_hash.pieces.ramp.blocks_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (stream : mldsa.keccak.Stream) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, out1, stream1) => pieces.ramp.blocks_loop.body iter1 out1
      stream1)
    (iter, out, stream)

/-- [rime_earned::pieces::ramp::blocks]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.blocks
  (x : mldsa.keccak.Xof) (count : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  let a := Array.repeat 136#usize 0#u8
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      count
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let stream ← mldsa.keccak.Xof.finish x
  pieces.ramp.blocks_loop { start := 0#usize, «end» := count } out stream

/-- [rime_earned::pieces::ramp::group]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.group
  (record : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 103#u8, 114#u8, 111#u8, 117#u8, 112#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x record
  mldsa.keccak.Xof.digest64 x1

/-- [rime_earned::pieces::ramp::piece]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.piece
  (seed : Slice Std.U8) (salt : Array Std.U8 64#usize) (place : Std.Usize)
  (count : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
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
  pieces.ramp.blocks x3 count

/-- [rime_earned::pieces::ramp::group_key]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.group_key
  (g : Std.U64) (seeds : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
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
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let s2 ← mldsa.keccak.Xof.finish x2
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a2 := index_mut_back s4
  ok a2

/-- [rime_earned::pieces::ramp::noise]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.noise
  (key : Array Std.U8 32#usize) (salt : Array Std.U8 64#usize)
  (place : Std.U64) (count : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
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
  pieces.ramp.blocks x3 count

/-- [rime_earned::pieces::ramp::sub_seed]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.sub_seed
  (seed : Array Std.U8 64#usize) (label : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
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

/-- [rime_earned::pieces::ramp::sub_seed64]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.sub_seed64
  (seed : Array Std.U8 64#usize) (label : Slice Std.U8) :
  Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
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

/-- [rime_earned::pieces::ramp::run]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.run
  (seed : Array Std.U8 64#usize) (did : Array Std.U8 64#usize)
  (fresh : Array Std.U8 32#usize) :
  Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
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

/-- [rime_earned::pieces::ramp::draw]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.draw
  (run : Array Std.U8 64#usize) («name» : Slice Std.U8) (x : Std.U64)
  (len : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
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
  pieces.ramp.read x4 len

/-- [rime_earned::pieces::ramp::coin_commitment]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.coin_commitment
  (did : Array Std.U8 64#usize) (party : Std.U16) (cts : Slice Std.U8)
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
  let a ← lift (core.num.U16.to_le_bytes party)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 cts
  let x4 ← mldsa.keccak.Xof.with x3 coin
  mldsa.keccak.Xof.digest64 x4

/-- [rime_earned::pieces::ramp::contribution]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.contribution
  (did : Array Std.U8 64#usize) (view1 : Array Std.U8 64#usize)
  (party : Std.U16) (opening : Slice Std.U8) :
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
  let s2 ← lift (Array.to_slice view1)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U16.to_le_bytes party)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let x4 ← mldsa.keccak.Xof.with x3 opening
  mldsa.keccak.Xof.digest64 x4

/-- [rime_earned::pieces::ramp::keygen_mask]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.keygen_mask
  (key : Array Std.U8 32#usize) (salt : Array Std.U8 64#usize)
  (len : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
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
  pieces.ramp.read x2 len

/-- [rime_earned::pieces::ramp::seal]:
    Source: 'rime-wider/src/hash.rs' -/
def _root_.rime_earned_hash.pieces.ramp.seal
  (pair : Array Std.U8 32#usize) (place : Std.Usize) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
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

/-- [rime_earned::capped::ext::identity]:
    Source: 'rime-earned/src/capped/ext.rs' -/
def _root_.rime_earned_hash.capped.ext.identity
  (seed : Array Std.U8 32#usize) : Result (alloc.vec.Vec Std.U8) := do
  rime.parts.identity seed

/-- [rime_earned::capped::ext::sign]:
    Source: 'rime-earned/src/capped/ext.rs' -/
def _root_.rime_earned_hash.capped.ext.sign
  (seed : Array Std.U8 32#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  rime.parts.sign seed ctx msg rnd

/-- [rime_earned::capped::ext::verify]:
    Source: 'rime-earned/src/capped/ext.rs' -/
def _root_.rime_earned_hash.capped.ext.verify
  (vk : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  rime.parts.verify vk ctx msg sig

/-- [rime_earned::capped::hash::shake256]:
    Source: 'rime-earned/src/capped/hash.rs' -/
def _root_.rime_earned_hash.capped.hash.shake256
  (input : Slice Std.U8) (out : Slice Std.U8) : Result (Slice Std.U8) := do
  rime.parts.shake256 input out

/-- [rime_earned::capped::hash::labelled]:
    Source: 'rime-earned/src/capped/hash.rs' -/
def _root_.rime_earned_hash.capped.hash.labelled
  (label : Slice Std.U8) (input : Slice Std.U8) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let x1 ← mldsa.keccak.Xof.with x input
  let s ← mldsa.keccak.Xof.finish x1
  let (_, out1) ← mldsa.keccak.Stream.squeeze s out
  ok out1

/-- [rime_earned::capped::hash::f]:
    Source: 'rime-earned/src/capped/hash.rs' -/
def _root_.rime_earned_hash.capped.hash.f
  (key : Array Std.U8 32#usize) (purpose : Std.U8) (first : Std.U32)
  (label : Array Std.U8 64#usize) (out : Slice (Array Std.U8 136#usize)) :
  Result (Slice (Array Std.U8 136#usize))
  := do
  rime.parts.f key purpose first label out

/-- [rime_earned::pieces::labels::description]:
    Source: 'rime-earned/src/pieces/labels.rs' -/
def _root_.rime_earned_hash.pieces.labels.description
  (b : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 22#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 100#u8, 101#u8, 115#u8, 99#u8, 114#u8, 105#u8, 112#u8,
        116#u8, 105#u8, 111#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x b
  mldsa.keccak.Xof.digest64 x1

/-- [rime_earned::pieces::labels::entry]:
    Source: 'rime-earned/src/pieces/labels.rs' -/
def _root_.rime_earned_hash.pieces.labels.entry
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

/-- [rime_earned::pieces::labels::view]:
    Source: 'rime-earned/src/pieces/labels.rs' -/
def _root_.rime_earned_hash.pieces.labels.view
  (before : Array Std.U8 64#usize) (r : Std.U8) (entries : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 118#u8, 105#u8, 101#u8, 119#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice before)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ r ]))
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 entries
  mldsa.keccak.Xof.digest64 x3

/-- [rime_earned::pieces::labels::pair]:
    Source: 'rime-earned/src/pieces/labels.rs' -/
def _root_.rime_earned_hash.pieces.labels.pair
  (did : Array Std.U8 64#usize) (first : Array Std.U8 64#usize) (i : Std.U16)
  (j : Std.U16) (low : Array Std.U8 32#usize) (high : Array Std.U8 32#usize) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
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
  let a1 := Array.repeat 32#usize 0#u8
  let out ←
    capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let a2 ← lift (core.num.U16.to_le_bytes j)
  let s4 ← lift (Array.to_slice a2)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  let s5 ← lift (Array.to_slice low)
  let x5 ← mldsa.keccak.Xof.with x4 s5
  let s6 ← lift (Array.to_slice high)
  let x6 ← mldsa.keccak.Xof.with x5 s6
  let s7 ← mldsa.keccak.Xof.finish x6
  let (s8, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s9) ← mldsa.keccak.Stream.squeeze s7 s8
  let a3 := index_mut_back s9
  ok a3

/-- [rime_earned::pieces::labels::seed_digest]:
    Source: 'rime-earned/src/pieces/labels.rs' -/
def _root_.rime_earned_hash.pieces.labels.seed_digest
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

/-- [rime_earned::pieces::labels::salt]:
    Source: 'rime-earned/src/pieces/labels.rs' -/
def _root_.rime_earned_hash.pieces.labels.salt
  (did : Array Std.U8 64#usize) (first : Array Std.U8 64#usize)
  (coins : Slice Std.U8) :
  Result (Array Std.U8 96#usize)
  := do
  let out := Array.repeat 96#usize 0#u8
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
  let s3 ← mldsa.keccak.Xof.finish x3
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  ok (to_slice_mut_back s5)

/-- [rime_earned::pieces::labels::opening]:
    Source: 'rime-earned/src/pieces/labels.rs' -/
def _root_.rime_earned_hash.pieces.labels.opening
  (b : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 111#u8, 112#u8, 101#u8, 110#u8, 105#u8, 110#u8, 103#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let x1 ← mldsa.keccak.Xof.with x b
  mldsa.keccak.Xof.digest64 x1

/-- [rime_earned::pieces::labels::key_identifier]:
    Source: 'rime-earned/src/pieces/labels.rs' -/
def _root_.rime_earned_hash.pieces.labels.key_identifier
  (did : Array Std.U8 64#usize) (first : Array Std.U8 64#usize)
  (rho : Slice Std.U8) (gid : Array Std.U8 64#usize) :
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
  let x3 ← mldsa.keccak.Xof.with x2 rho
  let s3 ← lift (Array.to_slice gid)
  let x4 ← mldsa.keccak.Xof.with x3 s3
  mldsa.keccak.Xof.digest64 x4

end rime_earned_hash
