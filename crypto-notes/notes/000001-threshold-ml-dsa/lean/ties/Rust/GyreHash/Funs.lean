-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_hash

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.gyre_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.gyre_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.gyre_hash.U32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  coredefaultDefaultInst := core.default.DefaultU32
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.gyre_hash.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [gyre::extension::ZERO]
    Source: 'gyre/src/extension.rs' -/
@[global_simps, irreducible]
def _root_.gyre_hash.extension.ZERO : Array Std.U32 16#usize := Array.repeat 16#usize 0#u32

/-- [gyre::extension::read]: loop body 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_hash.extension.read_loop.body
  (v : Slice Std.U32) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize v i1
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [gyre::extension::read]: loop 0:
    Source: 'gyre/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_hash.extension.read_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  («at» : Std.Usize) (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => extension.read_loop.body v «at» iter1 out1)
    (iter, out)

/-- [gyre::extension::read]:
    Source: 'gyre/src/extension.rs' -/
@[reducible]
def _root_.gyre_hash.extension.read
  (v : Slice Std.U32) («at» : Std.Usize) :
  Result (Array Std.U32 16#usize)
  := do
  extension.read_loop { start := 0#usize, «end» := 16#usize } v «at»
    extension.ZERO

/-- [gyre::field::{impl core::ops::drop::Drop for gyre::field::Shares}::drop]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre_hash.field.Shares.Insts.CoreOpsDropDrop.drop
  (self : field.Shares) : Result field.Shares := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self
  ok v

/-- [gyre::field::{gyre::field::Shares}::with_room]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre_hash.field.Shares.with_room (n : Std.Usize) : Result field.Shares := do
  let v := alloc.vec.Vec.with_capacity Std.U32 n
  ok v

/-- [gyre::hash::values]: loop body 1:
    Source: 'gyre/src/hash.rs' -/
@[rust_loop_body]
def _root_.gyre_hash.hash.values_loop0_loop0.body
  (n : Std.Usize) (block : Array Std.U8 408#usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Array.index_usize block i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 3#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Array.index_usize block i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← 256#u32 * i7
    let i9 ← i3 + i8
    let i10 ← 3#usize * i
    let i11 ← i10 + 2#usize
    let i12 ← Array.index_usize block i11
    let i13 ← i12 % 128#u8
    let i14 ← lift (UScalar.cast .U32 i13)
    let i15 ← 65536#u32 * i14
    let v1 ← i9 + i15
    let b ← ct.open core.core.marker.CopyBool (v1 < mldsa.ring.Q)
    if b
    then
      let i16 := alloc.vec.Vec.len v
      if i16 < n
      then let v2 ← alloc.vec.Vec.push v v1
           ok (cont (iter1, v2))
      else ok (cont (iter1, v))
    else ok (cont (iter1, v))

/-- [gyre::hash::values]: loop 1:
    Source: 'gyre/src/hash.rs' -/
@[rust_loop]
def _root_.gyre_hash.hash.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (block : Array Std.U8 408#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => hash.values_loop0_loop0.body n block iter1 v1)
    (iter, v)

/-- [gyre::hash::values]: loop body 0:
    Source: 'gyre/src/hash.rs' -/
@[rust_loop_body]
def _root_.gyre_hash.hash.values_loop0.body
  (n : Std.Usize) (stream : mldsa.keccak.Stream) (out : field.Shares)
  (block : Array Std.U8 408#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × field.Shares × (Array Std.U8
    408#usize)) ((alloc.vec.Vec Std.U32) × (Array Std.U8 408#usize)))
  := do
  let i := alloc.vec.Vec.len out
  if i < n
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut block)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let block1 := to_slice_mut_back s1
    let v ←
      hash.values_loop0_loop0 { start := 0#usize, «end» := 136#usize } n out
        block1
    ok (cont (stream1, v, block1))
  else ok (done (out, block))

/-- [gyre::hash::values]: loop 0:
    Source: 'gyre/src/hash.rs' -/
@[rust_loop]
def _root_.gyre_hash.hash.values_loop0
  (stream : mldsa.keccak.Stream) (n : Std.Usize) (out : field.Shares)
  (block : Array Std.U8 408#usize) :
  Result ((alloc.vec.Vec Std.U32) × (Array Std.U8 408#usize))
  := do
  loop
    (fun (stream1, out1, block1) => hash.values_loop0.body n stream1 out1
      block1)
    (stream, out, block)

/-- [gyre::hash::values]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.values
  (stream : mldsa.keccak.Stream) (n : Std.Usize) : Result field.Shares := do
  let out ← field.Shares.with_room n
  let block := Array.repeat 408#usize 0#u8
  let (v, block1) ← hash.values_loop0 stream n out block
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) block1
  ok v

/-- [gyre::hash::digest]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.digest
  (kind : Std.U8) (bytes : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 100#u8, 105#u8, 103#u8, 101#u8,
        115#u8, 116#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 bytes
  mldsa.keccak.Xof.digest64 x2

/-- [gyre::hash::view]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.view
  (last : Array Std.U8 64#usize) (kind : Std.U8) (bytes : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 118#u8, 105#u8, 101#u8, 119#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice last)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 bytes
  mldsa.keccak.Xof.digest64 x3

/-- [gyre::hash::challenge]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.challenge
  (input : Array Std.U8 64#usize) : Result (Array Std.U32 16#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 99#u8, 104#u8, 97#u8, 108#u8,
        108#u8, 101#u8, 110#u8, 103#u8, 101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice input)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← mldsa.keccak.Xof.finish x1
  let s3 ← hash.values s2 16#usize
  let s4 := alloc.vec.Vec.deref s3
  extension.read s4 0#usize

/-- [gyre::hash::link_seed]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.link_seed
  (seed : Array Std.U8 32#usize) (key : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 108#u8, 105#u8, 110#u8, 107#u8,
        45#u8, 115#u8, 101#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice key)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice purpose)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let s4 ← lift (Array.to_slice fresh)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  let a ← mldsa.keccak.Xof.digest64 x4
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [gyre::hash::link_kem_seed]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.link_kem_seed
  (link : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 108#u8, 105#u8, 110#u8, 107#u8,
        45#u8, 107#u8, 101#u8, 109#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice link)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← mldsa.keccak.Xof.digest64 x1
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [gyre::hash::link_coins]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.link_coins
  (link : Array Std.U8 64#usize) (key : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 108#u8, 105#u8, 110#u8, 107#u8,
        45#u8, 99#u8, 111#u8, 105#u8, 110#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice link)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice key)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  mldsa.keccak.Xof.digest32 x2

/-- [gyre::hash::batch_seed]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.batch_seed
  (link : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize)
  (task1 : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 98#u8, 97#u8, 116#u8, 99#u8,
        104#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice link)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice fresh)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice task1)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  mldsa.keccak.Xof.digest64 x3

/-- [gyre::hash::nonce]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.nonce
  (link : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize)
  (task1 : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 110#u8, 111#u8, 110#u8, 99#u8,
        101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice link)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice fresh)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice task1)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  mldsa.keccak.Xof.digest64 x3

/-- [gyre::hash::spare_seed]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.spare_seed
  (link : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize)
  (task1 : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 115#u8, 112#u8, 97#u8, 114#u8,
        101#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice link)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice fresh)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice task1)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  mldsa.keccak.Xof.digest64 x3

/-- [gyre::hash::hedge_seed]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.hedge_seed
  (link : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize)
  (task1 : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 104#u8, 101#u8, 100#u8, 103#u8,
        101#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice link)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice fresh)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice task1)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  mldsa.keccak.Xof.digest64 x3

/-- [gyre::hash::hedge]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.hedge
  (seed : Array Std.U8 64#usize) (count : Std.U64) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 104#u8, 101#u8, 100#u8, 103#u8,
        101#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U64.to_le_bytes count)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  mldsa.keccak.Xof.digest64 x2

/-- [gyre::hash::sign_coins]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.sign_coins
  (seed : Array Std.U8 32#usize) (key : Array Std.U8 64#usize)
  (hedge : Array Std.U8 64#usize) (signed : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 115#u8, 105#u8, 103#u8, 110#u8,
        45#u8, 99#u8, 111#u8, 105#u8, 110#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice key)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← lift (Array.to_slice hedge)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  let s4 ← lift (Array.to_slice signed)
  let x4 ← mldsa.keccak.Xof.with x3 s4
  mldsa.keccak.Xof.digest32 x4

/-- [gyre::hash::session_seed]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.session_seed
  (seed : Array Std.U8 64#usize) (session : Array Std.U8 64#usize)
  (party : Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 17#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 115#u8, 101#u8, 115#u8, 115#u8,
        105#u8, 111#u8, 110#u8, 45#u8, 115#u8, 101#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice seed)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice session)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let a ← lift (core.num.U32.to_le_bytes party)
  let s3 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s3
  mldsa.keccak.Xof.digest32 x3

/-- [gyre::hash::paired]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.paired
  (label : Slice Std.U8) (key : Array Std.U8 32#usize)
  (session : Array Std.U8 64#usize) («from» : Std.U32) («to» : Std.U32) :
  Result mldsa.keccak.Xof
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let s ← lift (Array.to_slice key)
  let x1 ← mldsa.keccak.Xof.with x s
  let s1 ← lift (Array.to_slice session)
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let a ← lift (core.num.U32.to_le_bytes «from»)
  let s2 ← lift (Array.to_slice a)
  let x3 ← mldsa.keccak.Xof.with x2 s2
  let a1 ← lift (core.num.U32.to_le_bytes «to»)
  let s3 ← lift (Array.to_slice a1)
  mldsa.keccak.Xof.with x3 s3

/-- [gyre::hash::dealt_key]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.dealt_key
  (seed : Array Std.U8 32#usize) (session : Array Std.U8 64#usize)
  («from» : Std.U32) («to» : Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8,
        116#u8, 45#u8, 107#u8, 101#u8, 121#u8
        ]))
  let x ← hash.paired s seed session «from» «to»
  mldsa.keccak.Xof.digest32 x

/-- [gyre::hash::key_name]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.key_name
  (key : Array Std.U8 32#usize) (session : Array Std.U8 64#usize)
  («from» : Std.U32) («to» : Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 45#u8,
        110#u8, 97#u8, 109#u8, 101#u8
        ]))
  let x ← hash.paired s key session «from» «to»
  mldsa.keccak.Xof.digest64 x

/-- [gyre::hash::key_mask]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.key_mask
  (secret : Array Std.U8 32#usize) (ciphertext : Slice Std.U8)
  (session : Array Std.U8 64#usize) («from» : Std.U32) («to» : Std.U32)
  («name» : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 45#u8,
        109#u8, 97#u8, 115#u8, 107#u8
        ]))
  let x ← hash.paired s secret session «from» «to»
  let s1 ← lift (Array.to_slice «name»)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 ciphertext
  mldsa.keccak.Xof.digest32 x2

/-- [gyre::hash::spare_mask]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.spare_mask
  (secret : Array Std.U8 32#usize) (ciphertext : Slice Std.U8)
  (session : Array Std.U8 64#usize) («from» : Std.U32) («to» : Std.U32)
  («name» : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 115#u8, 112#u8, 97#u8, 114#u8,
        101#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8
        ]))
  let x ← hash.paired s secret session «from» «to»
  let s1 ← lift (Array.to_slice «name»)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 ciphertext
  mldsa.keccak.Xof.digest32 x2

/-- [gyre::hash::spare_coins]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.spare_coins
  (seed : Array Std.U8 32#usize) (session : Array Std.U8 64#usize)
  («from» : Std.U32) («to» : Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 115#u8, 112#u8, 97#u8, 114#u8,
        101#u8, 45#u8, 99#u8, 111#u8, 105#u8, 110#u8, 115#u8
        ]))
  let x ← hash.paired s seed session «from» «to»
  mldsa.keccak.Xof.digest32 x

/-- [gyre::hash::points]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.points
  (key : Array Std.U8 32#usize) (session : Array Std.U8 64#usize)
  («from» : Std.U32) («to» : Std.U32) (n : Std.Usize) :
  Result field.Shares
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 112#u8, 111#u8, 105#u8, 110#u8,
        116#u8, 115#u8
        ]))
  let x ← hash.paired s key session «from» «to»
  let s1 ← mldsa.keccak.Xof.finish x
  hash.values s1 n

/-- [gyre::hash::pad_half]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.pad_half
  (key : Array Std.U8 32#usize) (session : Array Std.U8 64#usize)
  («from» : Std.U32) («to» : Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 112#u8, 97#u8, 100#u8, 45#u8,
        104#u8, 97#u8, 108#u8, 102#u8
        ]))
  let x ← hash.paired s key session «from» «to»
  mldsa.keccak.Xof.digest32 x

/-- [gyre::hash::tag_key]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.tag_key
  (key : Array Std.U8 32#usize) (session : Array Std.U8 64#usize)
  («from» : Std.U32) («to» : Std.U32) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 116#u8, 97#u8, 103#u8, 45#u8,
        107#u8, 101#u8, 121#u8
        ]))
  let x ← hash.paired s key session «from» «to»
  mldsa.keccak.Xof.digest32 x

/-- [gyre::hash::pads]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.pads
  (key : Array Std.U8 32#usize) (session : Array Std.U8 64#usize)
  (low : Std.U32) (high : Std.U32) («name» : Array Std.U8 64#usize)
  (block : Std.U32) (n : Std.Usize) :
  Result field.Shares
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 112#u8, 97#u8, 100#u8, 115#u8
        ]))
  let x ← hash.paired s key session low high
  let s1 ← lift (Array.to_slice «name»)
  let x1 ← mldsa.keccak.Xof.with x s1
  let a ← lift (core.num.U32.to_le_bytes block)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let s3 ← mldsa.keccak.Xof.finish x2
  hash.values s3 n

/-- [gyre::hash::tag]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.tag
  (key : Array Std.U8 32#usize) (session : Array Std.U8 64#usize)
  («from» : Std.U32) («to» : Std.U32) (statement : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 116#u8, 97#u8, 103#u8
        ]))
  let x ← hash.paired s key session «from» «to»
  let s1 ← lift (Array.to_slice statement)
  let x1 ← mldsa.keccak.Xof.with x s1
  mldsa.keccak.Xof.digest32 x1

/-- [gyre::hash::give_pad]:
    Source: 'gyre/src/hash.rs' -/
def _root_.gyre_hash.hash.give_pad
  (secret : Array Std.U8 32#usize) (ciphertext : Slice Std.U8)
  (session : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  («from» : Std.U32) («to» : Std.U32) :
  Result field.Shares
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 103#u8, 105#u8, 118#u8, 101#u8
        ]))
  let x ← hash.paired s secret session «from» «to»
  let s1 ← lift (Array.to_slice view)
  let x1 ← mldsa.keccak.Xof.with x s1
  let x2 ← mldsa.keccak.Xof.with x1 ciphertext
  let s2 ← mldsa.keccak.Xof.finish x2
  hash.values s2 1280#usize

end gyre_hash
