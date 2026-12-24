-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWiderBoundHash.Types
import Rust.RimeWiderBoundHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider_bound_hash

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_wider_bound_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_wider_bound_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_wider_bound_hash.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [rime_wider::labels::bound::HANDLE]
    Source: 'rime-wider/src/labels/bound.rs' -/
@[global_simps, irreducible] def _root_.rime_wider_bound_hash.labels.bound.HANDLE : Std.Usize := 48#usize

/-- [rime_wider::wipe::{rime_wider::wipe::Wiped<T>}::new]:
    Source: 'rime-wider/src/wipe.rs' -/
def _root_.rime_wider_bound_hash.wipe.Wiped.new
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (zero : T) :
  Result (wipe.Wiped T)
  := do
  ok zero

/-- [rime_wider::wipe::{impl core::ops::drop::Drop for rime_wider::wipe::Wiped<T>}::drop]:
    Source: 'rime-wider/src/wipe.rs' -/
def _root_.rime_wider_bound_hash.wipe.Wiped.Insts.CoreOpsDropDrop.drop
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (self : wipe.Wiped T) :
  Result (wipe.Wiped T)
  := do
  let t ← zeroizeZeroizeInst.zeroize self
  ok t

/-- [rime_wider::labels::bound::offer]:
    Source: 'rime-wider/src/labels/bound.rs' -/
def _root_.rime_wider_bound_hash.labels.bound.offer
  (gid : Array Std.U8 64#usize) (party1 : Std.U16)
  (key : Array Std.U8 32#usize) («name» : Array Std.U8 16#usize)
  (fresh : Array Std.U8 48#usize) :
  Result (wipe.Wiped (Array Std.U8 112#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 111#u8, 102#u8, 102#u8, 101#u8, 114#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice key)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let a1 := Array.repeat 112#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 112#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let s4 ← lift (Array.to_slice «name»)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  let s5 ← lift (Array.to_slice fresh)
  let x5 ← mldsa.keccak.Xof.with x4 s5
  let s6 ← mldsa.keccak.Xof.finish x5
  let (s7, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s8) ← mldsa.keccak.Stream.squeeze s6 s7
  let a2 := index_mut_back s8
  ok a2

/-- [rime_wider::labels::bound::token]:
    Source: 'rime-wider/src/labels/bound.rs' -/
def _root_.rime_wider_bound_hash.labels.bound.token
  (gid : Array Std.U8 64#usize) (party1 : Std.U16)
  (secret : Array Std.U8 64#usize) (s : Std.U64) (handles : Slice Std.U8)
  (fresh : Array Std.U8 48#usize) :
  Result (wipe.Wiped (Array Std.U8 64#usize))
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 22#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 98#u8, 111#u8, 117#u8, 110#u8, 100#u8, 45#u8, 116#u8,
        111#u8, 107#u8, 101#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s1
  let s2 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s2
  let a ← lift (core.num.U16.to_le_bytes party1)
  let s3 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s3
  let s4 ← lift (Array.to_slice secret)
  let x3 ← mldsa.keccak.Xof.with x2 s4
  let a1 := Array.repeat 64#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let a2 ← lift (core.num.U64.to_le_bytes s)
  let s5 ← lift (Array.to_slice a2)
  let x4 ← mldsa.keccak.Xof.with x3 s5
  let x5 ← mldsa.keccak.Xof.with x4 handles
  let s6 ← lift (Array.to_slice fresh)
  let x6 ← mldsa.keccak.Xof.with x5 s6
  let s7 ← mldsa.keccak.Xof.finish x6
  let (s8, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s9) ← mldsa.keccak.Stream.squeeze s7 s8
  let a3 := index_mut_back s9
  ok a3

/-- [rime_wider::labels::bound::session]:
    Source: 'rime-wider/src/labels/bound.rs' -/
def _root_.rime_wider_bound_hash.labels.bound.session
  (gid : Array Std.U8 64#usize) (mu : Array Std.U8 64#usize) (s : Std.U64)
  (digests : Slice Std.U8) (sum : Slice Std.U8) (handles : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 24#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 98#u8, 111#u8, 117#u8, 110#u8, 100#u8, 45#u8, 115#u8,
        101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s1
  let s2 ← lift (Array.to_slice gid)
  let x1 ← mldsa.keccak.Xof.with x s2
  let s3 ← lift (Array.to_slice mu)
  let x2 ← mldsa.keccak.Xof.with x1 s3
  let a ← lift (core.num.U64.to_le_bytes s)
  let s4 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s4
  let x4 ← mldsa.keccak.Xof.with x3 digests
  let x5 ← mldsa.keccak.Xof.with x4 sum
  let x6 ← mldsa.keccak.Xof.with x5 handles
  mldsa.keccak.Xof.digest64 x6

/-- [rime_wider::labels::bound::gate]:
    Source: 'rime-wider/src/labels/bound.rs' -/
def _root_.rime_wider_bound_hash.labels.bound.gate
  (pair : Array Std.U8 32#usize) (session : Array Std.U8 64#usize)
  («from» : Std.U16) («to» : Std.U16) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 103#u8, 97#u8, 116#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice pair)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice session)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a := Array.repeat 32#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ← lift (core.num.U16.to_le_bytes «from»)
  let s3 ← lift (Array.to_slice a1)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let a2 ← lift (core.num.U16.to_le_bytes «to»)
  let s4 ← lift (Array.to_slice a2)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  let s5 ← mldsa.keccak.Xof.finish x4
  let (s6, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s7) ← mldsa.keccak.Stream.squeeze s5 s6
  let a3 := index_mut_back s7
  ok a3

/-- [rime_wider::labels::bound::cover]:
    Source: 'rime-wider/src/labels/bound.rs' -/
def _root_.rime_wider_bound_hash.labels.bound.cover
  (session : Array Std.U8 64#usize) («from» : Std.U16) («to» : Std.U16)
  (gate : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 48#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
        114#u8, 47#u8, 99#u8, 111#u8, 118#u8, 101#u8, 114#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice session)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U16.to_le_bytes «from»)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a1 := Array.repeat 48#usize 0#u8
  let out ←
    wipe.Wiped.new (Array.Insts.ZeroizeZeroize 48#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let a2 ← lift (core.num.U16.to_le_bytes «to»)
  let s3 ← lift (Array.to_slice a2)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let x4 ← mldsa.keccak.Xof.with x3 gate
  let s4 ← mldsa.keccak.Xof.finish x4
  let (s5, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) out ()
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  let a3 := index_mut_back s6
  ok a3

end rime_wider_bound_hash
