-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeHash.Types
import Rust.RimeHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_hash

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_hash.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime_hash.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [rime::wipe::{rime::wipe::Wiped<T>}::new]:
    Source: 'rime/src/wipe.rs' -/
def _root_.rime_hash.wipe.Wiped.new
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (zero : T) :
  Result (wipe.Wiped T)
  := do
  ok zero

/-- [rime::wipe::{impl core::ops::drop::Drop for rime::wipe::Wiped<T>}::drop]:
    Source: 'rime/src/wipe.rs' -/
def _root_.rime_hash.wipe.Wiped.Insts.CoreOpsDropDrop.drop
  {T : Type} (zeroizeZeroizeInst : zeroize.Zeroize T) (self : wipe.Wiped T) :
  Result (wipe.Wiped T)
  := do
  let t ← zeroizeZeroizeInst.zeroize self
  ok t

/-- [rime::params::IDENTITY]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_hash.params.IDENTITY : Std.Usize := 2592#usize

/-- [rime::ext::identity]:
    Source: 'rime/src/ext.rs' -/
def _root_.rime_hash.ext.identity
  (seed : Array Std.U8 32#usize) : Result (alloc.vec.Vec Std.U8) := do
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.IDENTITY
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

/-- [rime::params::SIGNATURE]
    Source: 'rime/src/params.rs' -/
@[global_simps, irreducible] def _root_.rime_hash.params.SIGNATURE : Std.Usize := 4627#usize

/-- [rime::ext::sign]:
    Source: 'rime/src/ext.rs' -/
def _root_.rime_hash.ext.sign
  (seed : Array Std.U8 32#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.IDENTITY
  let pk ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 4896#usize
  let sk ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sk)
  let (made, s2, s3) ← mldsa.sign.keygen mldsa.params.Set.MlDsa87 seed s s1
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.SIGNATURE
  if made
  then
    let v2 := deref_mut_back s2
    let s4 := alloc.vec.Vec.deref v2
    let b ← mldsa.listed.filled mldsa.params.Set.MlDsa87 s4
    if b
    then
      let v3 := deref_mut_back1 s3
      let s5 := alloc.vec.Vec.deref v3
      let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut sig)
      let (b1, s7) ← mldsa.sign.sign mldsa.params.Set.MlDsa87 s5 ctx msg rnd s6
      if b1
      then let sig1 := deref_mut_back2 s7
           ok (some sig1)
      else ok none
    else ok none
  else ok none

/-- [rime::ext::verify]:
    Source: 'rime/src/ext.rs' -/
def _root_.rime_hash.ext.verify
  (vk : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let b ← mldsa.listed.filled mldsa.params.Set.MlDsa87 vk
  if b
  then mldsa.verify.verify mldsa.params.Set.MlDsa87 vk ctx msg sig
  else ok false

/-- [rime::ext::verify_stock]:
    Source: 'rime/src/ext.rs' -/
def _root_.rime_hash.ext.verify_stock
  (set : mldsa.params.Set) (pk : Slice Std.U8) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  mldsa.verify.verify set pk ctx msg sig

/-- [rime::hash::shake256]:
    Source: 'rime/src/hash.rs' -/
def _root_.rime_hash.hash.shake256
  (input : Slice Std.U8) (out : Slice Std.U8) : Result (Slice Std.U8) := do
  let x ← mldsa.keccak.Xof.shake256
  let x1 ← mldsa.keccak.Xof.with x input
  let s ← mldsa.keccak.Xof.finish x1
  let (_, out1) ← mldsa.keccak.Stream.squeeze s out
  ok out1

/-- [rime::hash::shake128]:
    Source: 'rime/src/hash.rs' -/
def _root_.rime_hash.hash.shake128
  (input : Slice Std.U8) (out : Slice Std.U8) : Result (Slice Std.U8) := do
  let x ← mldsa.keccak.Xof.shake128
  let x1 ← mldsa.keccak.Xof.with x input
  let s ← mldsa.keccak.Xof.finish x1
  let (_, out1) ← mldsa.keccak.Stream.squeeze s out
  ok out1

/-- [rime::hash::f]: loop body 0:
    Source: 'rime/src/hash.rs' -/
@[rust_loop_body]
def _root_.rime_hash.hash.f_loop.body
  (first : Std.U32) (keyed : mldsa.keccak.Xof)
  (iter : core.ops.range.Range Std.Usize)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (input : Array Std.U8 69#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 136#usize))) × (Array Std.U8 69#usize))
    (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) input
        { start := 1#usize, «end» := 5#usize }
    let i ← lift (UScalar.cast .U32 m)
    let i1 ← first + i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let x ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone keyed
    let input1 := index_mut_back s2
    let s3 ← lift (Array.to_slice input1)
    let x1 ← mldsa.keccak.Xof.with x s3
    let s4 ← mldsa.keccak.Xof.finish_kmac_xof x1
    let (a1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 136#usize)) out m
    let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
    let a2 := to_slice_mut_back s6
    let v := index_mut_back1 a2
    ok (cont (iter1, v, input1))

/-- [rime::hash::f]: loop 0:
    Source: 'rime/src/hash.rs' -/
@[rust_loop]
def _root_.rime_hash.hash.f_loop
  (iter : core.ops.range.Range Std.Usize) (first : Std.U32)
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  (keyed : mldsa.keccak.Xof) (input : Array Std.U8 69#usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, out1, input1) => hash.f_loop.body first keyed iter1 out1
      input1)
    (iter, out, input)

/-- [rime::hash::f]:
    Source: 'rime/src/hash.rs' -/
def _root_.rime_hash.hash.f
  (key : Array Std.U8 32#usize) (purpose : Std.U8) (first : Std.U32)
  (count : Std.Usize) (label : Array Std.U8 64#usize) :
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
  let s ← lift (Array.to_slice key)
  let s1 ←
    lift (Array.to_slice
      (Array.make 4#usize [ 114#u8, 105#u8, 109#u8, 101#u8 ]))
  let keyed ← mldsa.keccak.Xof.kmac256 s s1
  let input := Array.repeat 69#usize purpose
  let (s2, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) input
      { start := 5#usize }
  let s3 ← lift (Array.to_slice label)
  let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
  let input1 := index_mut_back s4
  hash.f_loop { start := 0#usize, «end» := count } first out keyed input1

end rime_hash
