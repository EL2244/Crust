-- Written by code/translate.sh from the crate quorum-lock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.QuorumLockStored.Types
import Rust.Std.Extra.Zeroizing
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace quorum_lock

variable [X : quorum_lock.Ext]

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl core::clone::Clone for zeroize::Zeroizing<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.quorum_lock.zeroize.Zeroizing.Insts.CoreCloneClone {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) (corecloneCloneInst : core.clone.Clone Z) :
  core.clone.Clone (zeroize.Zeroizing Z) := {
  clone := zeroize.Zeroizing.Insts.CoreCloneClone.clone ZeroizeInst
    corecloneCloneInst
}

/-- [quorum_lock::stored::CHECK]
    Source: 'quorum-lock/src/stored.rs' -/
@[global_simps, irreducible] def _root_.quorum_lock.stored.CHECK : Std.Usize := 32#usize

/-- [quorum_lock::stored::check]:
    Source: 'quorum-lock/src/stored.rs' -/
def _root_.quorum_lock.stored.check
  (p : Params) («instance» : Array Std.U8 32#usize) (index : Std.Usize)
  (body : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← lift (UScalar.cast .U8 index)
  let i1 ← i + 1#u8
  let i2 ← Params.impl.n p
  let i3 ← lift (UScalar.cast .U8 i2)
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        113#u8, 117#u8, 111#u8, 114#u8, 117#u8, 109#u8, 45#u8, 108#u8, 111#u8,
        99#u8, 107#u8, 47#u8, 115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice «instance»)
  let x1 ← mldsa.keccak.Xof.with x s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i1, i3 ]))
  let x2 ← mldsa.keccak.Xof.with x1 s2
  let x3 ← mldsa.keccak.Xof.with x2 body
  mldsa.keccak.Xof.digest32 x3

/-- [quorum_lock::stored::whole]: loop body 0:
    Source: 'quorum-lock/src/stored.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.stored.whole_loop.body
  (p : Params) (bytes : Slice Std.U8) (due : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some k =>
    let i ← Array.index_usize due k
    let i1 ← Params.share_len p
    let i2 ← i1 + k
    let i3 ← Slice.index_usize bytes i2
    let i4 ← lift (i ^^^ i3)
    let differ1 ← lift (differ ||| i4)
    ok (cont (iter1, differ1))

/-- [quorum_lock::stored::whole]: loop 0:
    Source: 'quorum-lock/src/stored.rs' -/
@[rust_loop]
def _root_.quorum_lock.stored.whole_loop
  (iter : core.ops.range.Range Std.Usize) (p : Params) (bytes : Slice Std.U8)
  (due : Array Std.U8 32#usize) (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => stored.whole_loop.body p bytes due iter1 differ1)
    (iter, differ)

/-- [quorum_lock::stored::whole]:
    Source: 'quorum-lock/src/stored.rs' -/
def _root_.quorum_lock.stored.whole
  (p : Params) («instance» : Array Std.U8 32#usize) (index : Std.Usize)
  (bytes : Slice Std.U8) :
  Result Bool
  := do
  let i ← Params.share_len p
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) bytes { «end» := i }
  let due ← stored.check p «instance» index s
  let differ ←
    stored.whole_loop { start := 0#usize, «end» := stored.CHECK } p bytes due
      0#u8
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) due
  ct.open core.core.marker.CopyBool (differ = 0#u8)

/-- [quorum_lock::stored::{quorum_lock::Params}::stored_len]:
    Source: 'quorum-lock/src/stored.rs' -/
def _root_.quorum_lock.stored.Params.stored_len (self : Params) : Result Std.Usize := do
  let i ← Params.share_len self
  i + stored.CHECK

/-- [quorum_lock::stored::sealed]:
    Source: 'quorum-lock/src/stored.rs' -/
def _root_.quorum_lock.stored.sealed
  (p : Params) («instance» : Array Std.U8 32#usize) (index : Std.Usize)
  (share1 : share.Share) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let body ← share.Share.store share1
  let s := alloc.vec.Vec.deref body
  let last ← stored.check p «instance» index s
  let i ← stored.Params.stored_len p
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let s1 := alloc.vec.Vec.deref body
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 ← lift (Array.to_slice last)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) body
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) last
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out2

/-- [quorum_lock::stored::deal]: loop body 0:
    Source: 'quorum-lock/src/stored.rs' -/
@[rust_loop_body]
def _root_.quorum_lock.stored.deal_loop.body
  (p : Params) («instance» : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (shares : alloc.vec.Vec share.Share)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    share.Share) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Params.impl.n p
    let i1 ← i - 1#usize
    let index ← i1 - k
    let (o1, shares1) ← alloc.vec.Vec.pop Global shares
    match o1 with
    | none => ok (cont (iter1, shares1, out))
    | some share1 =>
      let z ← stored.sealed p «instance» index share1
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) out index
      let out1 := index_mut_back z
      ok (cont (iter1, shares1, out1))

/-- [quorum_lock::stored::deal]: loop 0:
    Source: 'quorum-lock/src/stored.rs' -/
@[rust_loop]
def _root_.quorum_lock.stored.deal_loop
  (iter : core.ops.range.Range Std.Usize) (p : Params)
  («instance» : Array Std.U8 32#usize) (shares : alloc.vec.Vec share.Share)
  (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, shares1, out1) => stored.deal_loop.body p «instance» iter1
      shares1 out1)
    (iter, shares, out)

/-- [quorum_lock::stored::deal]:
    Source: 'quorum-lock/src/stored.rs' -/
def _root_.quorum_lock.stored.deal
  (p : Params) («instance» : Array Std.U8 32#usize)
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) Abort)
  := do
  let b ← share.erased seed
  if b
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let shares ← share.deal p «instance» seed
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (alloc.vec.Vec.new Std.U8)
    let i ← Params.impl.n p
    let out ←
      alloc.vec.from_elem (zeroize.Zeroizing.Insts.CoreCloneClone
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) (core.clone.CloneallocvecVec
        core.clone.CloneU8)) z i
    let i1 ← Params.impl.n p
    let out1 ←
      stored.deal_loop { start := 0#usize, «end» := i1 } p «instance» shares
        out
    ok (core.result.Result.Ok out1)

/-- [quorum_lock::stored::load]:
    Source: 'quorum-lock/src/stored.rs' -/
def _root_.quorum_lock.stored.load
  (p : Params) («instance» : Array Std.U8 32#usize) (index : Std.Usize)
  (bytes : Slice Std.U8) :
  Result (core.result.Result share.Share Abort)
  := do
  let i ← Params.impl.n p
  if index >= i
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 := Slice.len bytes
    let i2 ← stored.Params.stored_len p
    if i1 != i2
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let b ← stored.whole p «instance» index bytes
      if b
      then
        let i3 ← Params.share_len p
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
            { «end» := i3 }
        share.Share.load p «instance» index s
      else ok (core.result.Result.Err Abort.Malformed)

end quorum_lock
