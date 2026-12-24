-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_hash

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_hash.U64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_hash.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [graupel::ext::signed_polys]: loop body 1:
    Source: 'graupel/core/src/ext.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.ext.signed_polys_loop0_loop0.body
  {M : Std.Usize} (x : Slice Std.I64) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) M)) (Array (Array Std.U32 256#usize) M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 256#usize * r
    let i1 ← i + j
    let i2 ← Slice.index_usize x i1
    let i3 ← lift (IScalar.cast .I32 i2)
    let i4 ← mldsa.ring.from_signed i3
    let (a, index_mut_back) ← Array.index_mut_usize out r
    let a1 ← Array.update a j i4
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [graupel::ext::signed_polys]: loop 1:
    Source: 'graupel/core/src/ext.rs' -/
@[rust_loop]
def _root_.graupel_hash.ext.signed_polys_loop0_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  (out : Array (Array Std.U32 256#usize) M) (r : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) M)
  := do
  loop
    (fun (iter1, out1) => ext.signed_polys_loop0_loop0.body x r iter1 out1)
    (iter, out)

/-- [graupel::ext::signed_polys]: loop body 0:
    Source: 'graupel/core/src/ext.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.ext.signed_polys_loop0.body
  {M : Std.Usize} (x : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) M) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) M)) (Array (Array Std.U32 256#usize) M))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let out1 ←
      ext.signed_polys_loop0_loop0 { start := 0#usize, «end» := 256#usize } x
        out r
    ok (cont (iter1, out1))

/-- [graupel::ext::signed_polys]: loop 0:
    Source: 'graupel/core/src/ext.rs' -/
@[rust_loop]
def _root_.graupel_hash.ext.signed_polys_loop0
  {M : Std.Usize} (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  (out : Array (Array Std.U32 256#usize) M) :
  Result (Array (Array Std.U32 256#usize) M)
  := do
  loop
    (fun (iter1, out1) => ext.signed_polys_loop0.body x iter1 out1)
    (iter, out)

/-- [graupel::ext::signed_polys]:
    Source: 'graupel/core/src/ext.rs' -/
def _root_.graupel_hash.ext.signed_polys
  (M : Std.Usize) (x : Slice Std.I64) (count : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) M)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat M a
  ext.signed_polys_loop0 { start := 0#usize, «end» := count } x out

/-- [graupel::fips::SIGNATURE_BYTES]
    Source: 'graupel/core/src/fips.rs' -/
@[global_simps, irreducible] def _root_.graupel_hash.fips.SIGNATURE_BYTES : Std.Usize := 3309#usize

/-- [graupel::fips::SET]
    Source: 'graupel/core/src/fips.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.fips.SET : mldsa.params.Set := mldsa.params.Set.MlDsa65

/-- [graupel::ext::signature]:
    Source: 'graupel/core/src/ext.rs' -/
def _root_.graupel_hash.ext.signature
  (key1 : Array Std.U8 1952#usize) (mu : Array Std.U8 64#usize)
  (c_tilde : Array Std.U8 48#usize) (z : Slice Std.I64) (w1 : Slice Std.I64) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let s ← lift (Array.to_slice key1)
  let o ← mldsa.verify.PublicKey.expand fips.SET s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let z1 ← ext.signed_polys 7#usize z 5#usize
    let w11 ← ext.signed_polys 8#usize w1 6#usize
    let signature ←
      alloc.vec.from_elem core.clone.CloneU8 0#u8 fips.SIGNATURE_BYTES
    let s1 ← lift (Array.to_slice c_tilde)
    let s2 ← lift (Array.to_slice z1)
    let s3 ← lift (Array.to_slice w11)
    let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut signature)
    let (assembled1, s5) ← mldsa.verify.PublicKey.assemble val s1 s2 s3 s4
    if assembled1
    then
      let signature1 := deref_mut_back s5
      let s6 := alloc.vec.Vec.deref signature1
      let b ← mldsa.verify.PublicKey.verify_mu val mu s6
      if b
      then ok (some signature1)
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

/-- [graupel::hash::label::KEY]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.KEY : Slice Std.U8 :=
  Array.to_slice
    (Array.make 11#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 107#u8,
      101#u8, 121#u8
      ])

/-- [graupel::hash::label::TASK]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.TASK : Slice Std.U8 :=
  Array.to_slice
    (Array.make 12#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 116#u8,
      97#u8, 115#u8, 107#u8
      ])

/-- [graupel::hash::label::SESSION]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.SESSION : Slice Std.U8 :=
  Array.to_slice
    (Array.make 15#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 115#u8,
      101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8
      ])

/-- [graupel::hash::label::BATCH]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.BATCH : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 98#u8,
      97#u8, 116#u8, 99#u8, 104#u8
      ])

/-- [graupel::hash::label::VIEW_BODIES]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.VIEW_BODIES : Slice Std.U8 :=
  Array.to_slice
    (Array.make 19#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 118#u8,
      105#u8, 101#u8, 119#u8, 45#u8, 98#u8, 111#u8, 100#u8, 105#u8, 101#u8,
      115#u8
      ])

/-- [graupel::hash::label::OPENING_VIEW]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.OPENING_VIEW : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 111#u8,
      112#u8, 101#u8, 110#u8, 105#u8, 110#u8, 103#u8, 45#u8, 118#u8, 105#u8,
      101#u8, 119#u8
      ])

/-- [graupel::hash::label::VIEW_OPENERS]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.VIEW_OPENERS : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 118#u8,
      105#u8, 101#u8, 119#u8, 45#u8, 111#u8, 112#u8, 101#u8, 110#u8, 101#u8,
      114#u8, 115#u8
      ])

/-- [graupel::hash::label::VIEW_VALUES]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.VIEW_VALUES : Slice Std.U8 :=
  Array.to_slice
    (Array.make 19#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 118#u8,
      105#u8, 101#u8, 119#u8, 45#u8, 118#u8, 97#u8, 108#u8, 117#u8, 101#u8,
      115#u8
      ])

/-- [graupel::hash::label::CIPHERTEXT]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.CIPHERTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 18#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 99#u8,
      105#u8, 112#u8, 104#u8, 101#u8, 114#u8, 116#u8, 101#u8, 120#u8, 116#u8
      ])

/-- [graupel::hash::label::CIPHERTEXT_HALF]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.CIPHERTEXT_HALF : Slice Std.U8 :=
  Array.to_slice
    (Array.make 23#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 99#u8,
      105#u8, 112#u8, 104#u8, 101#u8, 114#u8, 116#u8, 101#u8, 120#u8, 116#u8,
      45#u8, 104#u8, 97#u8, 108#u8, 102#u8
      ])

/-- [graupel::hash::label::LOCK_CIPHERTEXTS]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.LOCK_CIPHERTEXTS : Slice Std.U8 :=
  Array.to_slice
    (Array.make 24#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 108#u8,
      111#u8, 99#u8, 107#u8, 45#u8, 99#u8, 105#u8, 112#u8, 104#u8, 101#u8,
      114#u8, 116#u8, 101#u8, 120#u8, 116#u8, 115#u8
      ])

/-- [graupel::hash::label::REPORT]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.REPORT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 114#u8,
      101#u8, 112#u8, 111#u8, 114#u8, 116#u8
      ])

/-- [graupel::hash::label::COMMIT_COIN]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.COMMIT_COIN : Slice Std.U8 :=
  Array.to_slice
    (Array.make 19#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 99#u8,
      111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 45#u8, 99#u8, 111#u8, 105#u8,
      110#u8
      ])

/-- [graupel::hash::label::COIN_PIECE]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.COIN_PIECE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 18#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 99#u8,
      111#u8, 105#u8, 110#u8, 45#u8, 112#u8, 105#u8, 101#u8, 99#u8, 101#u8
      ])

/-- [graupel::hash::label::COMMIT_W]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.COMMIT_W : Slice Std.U8 :=
  Array.to_slice
    (Array.make 16#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 99#u8,
      111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 45#u8, 119#u8
      ])

/-- [graupel::hash::label::HIDE_W]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.HIDE_W : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 104#u8,
      105#u8, 100#u8, 101#u8, 45#u8, 119#u8
      ])

/-- [graupel::hash::label::COIN]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.COIN : Slice Std.U8 :=
  Array.to_slice
    (Array.make 12#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 99#u8,
      111#u8, 105#u8, 110#u8
      ])

/-- [graupel::hash::label::BLOCK]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.BLOCK : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 98#u8,
      108#u8, 111#u8, 99#u8, 107#u8
      ])

/-- [graupel::hash::label::LOCK]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.LOCK : Slice Std.U8 :=
  Array.to_slice
    (Array.make 12#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 108#u8,
      111#u8, 99#u8, 107#u8
      ])

/-- [graupel::hash::label::MASK_Z]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.MASK_Z : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 109#u8,
      97#u8, 115#u8, 107#u8, 45#u8, 122#u8
      ])

/-- [graupel::hash::label::VIEW_MASK]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.VIEW_MASK : Slice Std.U8 :=
  Array.to_slice
    (Array.make 17#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 118#u8,
      105#u8, 101#u8, 119#u8, 45#u8, 109#u8, 97#u8, 115#u8, 107#u8
      ])

/-- [graupel::hash::label::DRAW]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.DRAW : Slice Std.U8 :=
  Array.to_slice
    (Array.make 12#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 100#u8,
      114#u8, 97#u8, 119#u8
      ])

/-- [graupel::hash::label::VIEW_KEY]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.VIEW_KEY : Slice Std.U8 :=
  Array.to_slice
    (Array.make 16#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 118#u8,
      105#u8, 101#u8, 119#u8, 45#u8, 107#u8, 101#u8, 121#u8
      ])

/-- [graupel::hash::label::GENERATOR]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_hash.hash.label.GENERATOR : Slice Std.U8 :=
  Array.to_slice
    (Array.make 17#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 103#u8,
      101#u8, 110#u8, 101#u8, 114#u8, 97#u8, 116#u8, 111#u8, 114#u8
      ])

/-- [graupel::hash::width]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.width (modulus : Std.U64) : Result Std.U32 := do
  let i ← modulus - 1#u64
  let i1 ← lift (core.num.U64.leading_zeros i)
  core.num.U64.BITS - i1

/-- [graupel::hash::TRIES]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible] def _root_.graupel_hash.hash.TRIES : Std.Usize := 256#usize

/-- [graupel::hash::one_below]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.hash.one_below_loop.body
  (modulus : Std.U64) (bytes : Std.Usize) (mask : Std.U64)
  (stream : mldsa.keccak.Stream) (value : Std.U64) (kept : Bool)
  (tries : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × Std.U64 × Bool × Std.Usize)
    (Std.U64 × mldsa.keccak.Stream))
  := do
  if kept
  then ok (done (value, stream))
  else
    if tries < hash.TRIES
    then
      let word := Array.repeat 8#usize 0#u8
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) word
          { «end» := bytes }
      let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
      let word1 := index_mut_back s1
      let i ← lift (core.num.U64.from_le_bytes word1)
      let x ← lift (i &&& mask)
      let b ← ct.open core.core.marker.CopyBool (x < modulus)
      let value1 ← if b
                   then ok x
                   else ok value
      let tries1 ← tries + 1#usize
      ok (cont (stream1, value1, b, tries1))
    else ok (done (value, stream))

/-- [graupel::hash::one_below]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_hash.hash.one_below_loop
  (stream : mldsa.keccak.Stream) (modulus : Std.U64) (bytes : Std.Usize)
  (mask : Std.U64) (value : Std.U64) (kept : Bool) (tries : Std.Usize) :
  Result (Std.U64 × mldsa.keccak.Stream)
  := do
  loop
    (fun (stream1, value1, kept1, tries1) => hash.one_below_loop.body modulus
      bytes mask stream1 value1 kept1 tries1)
    (stream, value, kept, tries)

/-- [graupel::hash::one_below]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.one_below
  (stream : mldsa.keccak.Stream) (modulus : Std.U64) :
  Result (Std.U64 × mldsa.keccak.Stream)
  := do
  let bits ← hash.width modulus
  let i ← lift (UScalar.cast .Usize bits)
  let i1 ← i + 7#usize
  let bytes ← i1 / 8#usize
  let i2 ← 64#u32 - bits
  let mask ← core.num.U64.MAX >>> i2
  hash.one_below_loop stream modulus bytes mask 0#u64 false 0#usize

/-- [graupel::hash::below]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.hash.below_loop.body
  (modulus : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (stream : mldsa.keccak.Stream)
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some _ =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) values
    let (i, stream1) ← hash.one_below stream modulus
    let v1 ← alloc.vec.Vec.push v i
    let values1 := deref_mut_back v1
    ok (cont (iter1, stream1, values1))

/-- [graupel::hash::below]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_hash.hash.below_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (modulus : Std.U64) (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, stream1, values1) => hash.below_loop.body modulus iter1
      stream1 values1)
    (iter, stream, values)

/-- [graupel::hash::below]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.below
  (stream : mldsa.keccak.Stream) (count : Std.Usize) (modulus : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let v := alloc.vec.Vec.with_capacity Std.U64 count
  let values ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  hash.below_loop { start := 0#usize, «end» := count } stream modulus values

/-- [graupel::wire::{graupel::wire::Parts}::bytes]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_hash.wire.Parts.bytes (self : wire.Parts) : Result (Slice Std.U8) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self
  ok (alloc.vec.Vec.deref v)

/-- [graupel::hash::sha3]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.sha3
  (label : Slice Std.U8) (parts : wire.Parts) :
  Result (Array Std.U8 64#usize)
  := do
  let sponge ← mldsa.keccak.Xof.sha3_512
  let sponge1 ← mldsa.keccak.Xof.absorb_string sponge label
  let s ← wire.Parts.bytes parts
  let x ← mldsa.keccak.Xof.with sponge1 s
  mldsa.keccak.Xof.digest64 x

/-- [graupel::hash::cshake]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.cshake
  (label : Slice Std.U8) (parts : wire.Parts) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let s ← wire.Parts.bytes parts
  let x1 ← mldsa.keccak.Xof.with x s
  mldsa.keccak.Xof.finish x1

/-- [graupel::hash::kmac]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.kmac
  (key1 : Slice Std.U8) (label : Slice Std.U8) (parts : wire.Parts) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.kmac256 key1 label
  let s ← wire.Parts.bytes parts
  let x1 ← mldsa.keccak.Xof.with x s
  mldsa.keccak.Xof.finish_kmac_xof x1

/-- [graupel::hash::bytes]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.bytes
  (N : Std.Usize) (stream : mldsa.keccak.Stream) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← mldsa.keccak.Stream.squeeze stream s
  ok (to_slice_mut_back s1)

/-- [graupel::hash::number]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.number (x : Std.Usize) : Result (Array Std.U8 2#usize) := do
  let i ← lift (UScalar.cast .U16 x)
  ok (core.num.U16.to_le_bytes i)

/-- [graupel::hash::source]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.source
  (source : Option (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  match source with
  | none => ok (Array.repeat 64#usize 0#u8)
  | some digest => ok digest

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop body 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.wire.Parts.part_loop0.body
  (bits : Std.U64) (length : Std.U32) :
  Result (ControlFlow Std.U32 Std.U32)
  := do
  if length < 8#u32
  then
    let i ← 8#u32 * length
    let i1 ← bits >>> i
    if i1 != 0#u64
    then let length1 ← length + 1#u32
         ok (cont length1)
    else ok (done length)
  else ok (done length)

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop]
def _root_.graupel_hash.wire.Parts.part_loop0
  (bits : Std.U64) (length : Std.U32) : Result Std.U32 := do
  loop
    (fun length1 => wire.Parts.part_loop0.body bits length1)
    length

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop body 1:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.wire.Parts.part_loop1.body
  (bits : Std.U64) (length : Std.U32) (iter : core.ops.range.Range Std.U32)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done z)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← length - 1#u32
    let i2 ← i1 - i
    let i3 ← 8#u32 * i2
    let i4 ← bits >>> i3
    let i5 ← lift (UScalar.cast .U8 i4)
    let v1 ← alloc.vec.Vec.push v i5
    let z1 := deref_mut_back v1
    ok (cont (iter1, z1))

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop 1:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop]
def _root_.graupel_hash.wire.Parts.part_loop1
  (iter : core.ops.range.Range Std.U32)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (bits : Std.U64)
  (length : Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z1) => wire.Parts.part_loop1.body bits length iter1 z1)
    (iter, z)

/-- [graupel::wire::{graupel::wire::Parts}::part]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_hash.wire.Parts.part
  (self : wire.Parts) (bytes : Slice Std.U8) : Result wire.Parts := do
  let i := Slice.len bytes
  let i1 ← lift (UScalar.cast .U64 i)
  let bits ← 8#u64 * i1
  let length ← wire.Parts.part_loop0 bits 1#u32
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self
  let i2 ← lift (UScalar.cast .U8 length)
  let v1 ← alloc.vec.Vec.push v i2
  let z := deref_mut_back v1
  let z1 ←
    wire.Parts.part_loop1 { start := 0#u32, «end» := length } z bits length
  let (v2, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 bytes
  let z2 := deref_mut_back1 v3
  ok z2

/-- [graupel::wire::{graupel::wire::Parts}::with]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_hash.wire.Parts.with
  (self : wire.Parts) (bytes : Slice Std.U8) : Result wire.Parts := do
  wire.Parts.part self bytes

/-- [graupel::wire::{graupel::wire::Parts}::new]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_hash.wire.Parts.new : Result wire.Parts := do
  let v := alloc.vec.Vec.with_capacity Std.U8 512#usize
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  ok z

/-- [graupel::hash::key_id]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.key_id (encoded : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let p ← wire.Parts.new
  let p1 ← wire.Parts.with p encoded
  hash.sha3 hash.label.KEY p1

/-- [graupel::hash::task]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.task (bytes : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let p ← wire.Parts.new
  let p1 ← wire.Parts.with p bytes
  hash.sha3 hash.label.TASK p1

/-- [graupel::hash::session]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.session
  (task : Array Std.U8 64#usize) (signers : Slice Std.U8)
  (commitments : Slice Std.U8) (coin : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice task)
  let p1 ← wire.Parts.with p s
  let p2 ← wire.Parts.with p1 signers
  let p3 ← wire.Parts.with p2 commitments
  let s1 ← lift (Array.to_slice coin)
  let p4 ← wire.Parts.with p3 s1
  hash.sha3 hash.label.SESSION p4

/-- [graupel::hash::batch]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.hash.batch_loop.body
  (blocks : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (parts : wire.Parts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Parts)
    wire.Parts)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some j =>
    let a ← Slice.index_usize blocks j
    let s ← lift (Array.to_slice a)
    let parts1 ← wire.Parts.part parts s
    ok (cont (iter1, parts1))

/-- [graupel::hash::batch]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_hash.hash.batch_loop
  (iter : core.ops.range.Range Std.Usize)
  (blocks : Slice (Array Std.U8 64#usize)) (parts : wire.Parts) :
  Result wire.Parts
  := do
  loop
    (fun (iter1, parts1) => hash.batch_loop.body blocks iter1 parts1)
    (iter, parts)

/-- [graupel::hash::batch]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.batch
  (session1 : Array Std.U8 64#usize) (blocks : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let parts ← wire.Parts.new
  let s ← lift (Array.to_slice session1)
  let parts1 ← wire.Parts.part parts s
  let i := Slice.len blocks
  let parts2 ← hash.batch_loop { start := 0#usize, «end» := i } blocks parts1
  hash.sha3 hash.label.BATCH parts2

/-- [graupel::hash::view_bodies]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.view_bodies
  (batch : Array Std.U8 64#usize) (signers : Slice Std.U8)
  (reply : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice batch)
  let p1 ← wire.Parts.with p s
  let p2 ← wire.Parts.with p1 signers
  let p3 ← wire.Parts.with p2 reply
  hash.sha3 hash.label.VIEW_BODIES p3

/-- [graupel::hash::opening_view]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.opening_view
  (view : Array Std.U8 64#usize) (attempts : Slice Std.U8)
  (mu : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice view)
  let p1 ← wire.Parts.with p s
  let p2 ← wire.Parts.with p1 attempts
  let s1 ← lift (Array.to_slice mu)
  let p3 ← wire.Parts.with p2 s1
  hash.sha3 hash.label.OPENING_VIEW p3

/-- [graupel::hash::view_openers]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.view_openers
  (view : Array Std.U8 64#usize) (attempts : Slice Std.U8)
  (signers : Slice Std.U8) (openers : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice view)
  let p1 ← wire.Parts.with p s
  let p2 ← wire.Parts.with p1 attempts
  let p3 ← wire.Parts.with p2 signers
  let p4 ← wire.Parts.with p3 openers
  hash.sha3 hash.label.VIEW_OPENERS p4

/-- [graupel::hash::view_values]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.view_values
  (view : Array Std.U8 64#usize) (attempts : Slice Std.U8)
  (values : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice view)
  let p1 ← wire.Parts.with p s
  let p2 ← wire.Parts.with p1 attempts
  let p3 ← wire.Parts.with p2 values
  hash.sha3 hash.label.VIEW_VALUES p3

/-- [graupel::hash::report]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.report (report : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let p ← wire.Parts.new
  let p1 ← wire.Parts.with p report
  hash.sha3 hash.label.REPORT p1

/-- [graupel::hash::ciphertext_half]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.ciphertext_half
  (half : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let p ← wire.Parts.new
  let p1 ← wire.Parts.with p half
  hash.sha3 hash.label.CIPHERTEXT_HALF p1

/-- [graupel::hash::lock_ciphertexts]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.hash.lock_ciphertexts_loop.body
  (halves : Array (Array Std.U8 64#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (parts : wire.Parts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wire.Parts)
    wire.Parts)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some j =>
    let a ← Array.index_usize halves j
    let s ← lift (Array.to_slice a)
    let parts1 ← wire.Parts.with parts s
    ok (cont (iter1, parts1))

/-- [graupel::hash::lock_ciphertexts]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_hash.hash.lock_ciphertexts_loop
  (iter : core.ops.range.Range Std.Usize)
  (halves : Array (Array Std.U8 64#usize) 5#usize) (parts : wire.Parts) :
  Result wire.Parts
  := do
  loop
    (fun (iter1, parts1) => hash.lock_ciphertexts_loop.body halves iter1
      parts1)
    (iter, parts)

/-- [graupel::hash::lock_ciphertexts]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.lock_ciphertexts
  (statistic : Array Std.U8 64#usize)
  (halves : Array (Array Std.U8 64#usize) 5#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice statistic)
  let parts ← wire.Parts.with p s
  let parts1 ←
    hash.lock_ciphertexts_loop { start := 0#usize, «end» := 5#usize } halves
      parts
  hash.sha3 hash.label.LOCK_CIPHERTEXTS parts1

/-- [graupel::hash::ciphertext]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.ciphertext
  (c0 : Slice Std.U8) (c1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let p1 ← wire.Parts.with p c0
  let p2 ← wire.Parts.with p1 c1
  hash.sha3 hash.label.CIPHERTEXT p2

/-- [graupel::hash::h]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.h (input : Slice Std.U8) : Result (Array Std.U8 256#usize) := do
  let x ← mldsa.keccak.Xof.shake256
  let x1 ← mldsa.keccak.Xof.with x input
  let s ← mldsa.keccak.Xof.finish x1
  hash.bytes 256#usize s

/-- [graupel::hash::matrix]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.matrix (rho : Array Std.U8 32#usize) : Result mldsa.ring.Matrix := do
  mldsa.sample.expand_a mldsa.params.Set.MlDsa65 rho

/-- [graupel::hash::commit_coin]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.commit_coin
  (task : Array Std.U8 64#usize) (party1 : Std.U8) (opener : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice task)
  let p1 ← wire.Parts.with p s
  let i ← lift (UScalar.cast .Usize party1)
  let a ← hash.number i
  let s1 ← lift (Array.to_slice a)
  let p2 ← wire.Parts.with p1 s1
  let p3 ← wire.Parts.with p2 opener
  let s2 ← hash.cshake hash.label.COMMIT_COIN p3
  hash.bytes 64#usize s2

/-- [graupel::hash::coin_piece]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.coin_piece
  (task : Array Std.U8 64#usize) (party1 : Std.U8) (opener : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice task)
  let p1 ← wire.Parts.with p s
  let i ← lift (UScalar.cast .Usize party1)
  let a ← hash.number i
  let s1 ← lift (Array.to_slice a)
  let p2 ← wire.Parts.with p1 s1
  let p3 ← wire.Parts.with p2 opener
  let s2 ← hash.cshake hash.label.COIN_PIECE p3
  hash.bytes 64#usize s2

/-- [graupel::hash::coin]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.coin
  (task : Array Std.U8 64#usize) (signers : Slice Std.U8)
  (commitments : Slice Std.U8) (pieces : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice task)
  let p1 ← wire.Parts.with p s
  let p2 ← wire.Parts.with p1 signers
  let p3 ← wire.Parts.with p2 commitments
  let p4 ← wire.Parts.with p3 pieces
  let s1 ← hash.cshake hash.label.COIN p4
  hash.bytes 64#usize s1

/-- [graupel::hash::block_id]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.block_id
  (coin : Array Std.U8 64#usize) (j : Std.Usize) :
  Result (Array Std.U8 48#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice coin)
  let p1 ← wire.Parts.with p s
  let a ← hash.number j
  let s1 ← lift (Array.to_slice a)
  let p2 ← wire.Parts.with p1 s1
  let s2 ← hash.cshake hash.label.BLOCK p2
  hash.bytes 48#usize s2

/-- [graupel::hash::commit_w]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.commit_w
  (batch : Array Std.U8 64#usize) (attempt : Std.Usize) (party1 : Std.U8)
  (opener : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U64)))
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice batch)
  let p1 ← wire.Parts.with p s
  let a ← hash.number attempt
  let s1 ← lift (Array.to_slice a)
  let p2 ← wire.Parts.with p1 s1
  let i ← lift (UScalar.cast .Usize party1)
  let a1 ← hash.number i
  let s2 ← lift (Array.to_slice a1)
  let p3 ← wire.Parts.with p2 s2
  let input ← wire.Parts.with p3 opener
  let s3 ← hash.cshake hash.label.COMMIT_W input
  let a2 ← hash.bytes 64#usize s3
  let s4 ← hash.cshake hash.label.HIDE_W input
  let i1 ← 1#u64 <<< 14#i32
  let z ← hash.below s4 1536#usize i1
  ok (a2, z)

/-- [graupel::wire::{graupel::wire::Parts}::number]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_hash.wire.Parts.number
  (self : wire.Parts) (x : Std.Usize) : Result wire.Parts := do
  let i ← lift (UScalar.cast .U16 x)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  wire.Parts.part self s

/-- [graupel::hash::lock_matrix]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.lock_matrix
  (batch : Array Std.U8 64#usize) (attempt : Std.Usize)
  (c_tilde : Slice Std.U8) (k : Std.Usize) (digit : Option Std.Usize)
  (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice batch)
  let p1 ← wire.Parts.with p s
  let a ← hash.number attempt
  let s1 ← lift (Array.to_slice a)
  let p2 ← wire.Parts.with p1 s1
  let p3 ← wire.Parts.with p2 c_tilde
  let a1 ← hash.number k
  let s2 ← lift (Array.to_slice a1)
  let input ← wire.Parts.with p3 s2
  let input1 ←
    match digit with
    | none => ok input
    | some digit1 => wire.Parts.number input digit1
  let s3 ← hash.cshake hash.label.LOCK input1
  hash.below s3 count 769#u64

/-- [graupel::hash::mask_z]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.mask_z
  (batch : Array Std.U8 64#usize) (attempt : Std.Usize) (party1 : Std.U8)
  (unlock_key : Slice Std.U8) (modulus : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice batch)
  let p1 ← wire.Parts.with p s
  let a ← hash.number attempt
  let s1 ← lift (Array.to_slice a)
  let p2 ← wire.Parts.with p1 s1
  let i ← lift (UScalar.cast .Usize party1)
  let a1 ← hash.number i
  let s2 ← lift (Array.to_slice a1)
  let p3 ← wire.Parts.with p2 s2
  let input ← wire.Parts.with p3 unlock_key
  let s3 ← hash.cshake hash.label.MASK_Z input
  hash.below s3 1280#usize modulus

/-- [graupel::hash::view_mask]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.view_mask
  (view : Array Std.U8 64#usize) (party1 : Std.U8) (key1 : Slice Std.U8)
  (attempt : Std.Usize) :
  Result (Array Std.U8 48#usize)
  := do
  let p ← wire.Parts.new
  let s ← lift (Array.to_slice view)
  let p1 ← wire.Parts.with p s
  let i ← lift (UScalar.cast .Usize party1)
  let a ← hash.number i
  let s1 ← lift (Array.to_slice a)
  let p2 ← wire.Parts.with p1 s1
  let p3 ← wire.Parts.with p2 key1
  let a1 ← hash.number attempt
  let s2 ← lift (Array.to_slice a1)
  let p4 ← wire.Parts.with p3 s2
  let s3 ← hash.cshake hash.label.VIEW_MASK p4
  hash.bytes 48#usize s3

/-- [graupel::hash::residue]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.hash.residue_loop.body
  (stream : mldsa.keccak.Stream) (value : Std.U16) (kept : Bool)
  (tries : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × Std.U16 × Bool × Std.Usize)
    (Std.U16 × mldsa.keccak.Stream))
  := do
  if kept
  then ok (done (value, stream))
  else
    if tries < hash.TRIES
    then
      let (i, stream1) ← mldsa.keccak.Stream.byte stream
      let i1 ← lift (UScalar.cast .U16 i)
      let (i2, stream2) ← mldsa.keccak.Stream.byte stream1
      let i3 ← lift (UScalar.cast .U16 i2)
      let i4 ← i3 <<< 8#i32
      let word ← lift (i1 ||| i4)
      let i5 ← 85#u16 * 769#u16
      let (value1, kept1) ←
        if word < i5
        then do
             let value2 ← word % 769#u16
             ok (value2, true)
        else ok (value, false)
      let tries1 ← tries + 1#usize
      ok (cont (stream2, value1, kept1, tries1))
    else ok (done (value, stream))

/-- [graupel::hash::residue]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_hash.hash.residue_loop
  (stream : mldsa.keccak.Stream) (value : Std.U16) (kept : Bool)
  (tries : Std.Usize) :
  Result (Std.U16 × mldsa.keccak.Stream)
  := do
  loop
    (fun (stream1, value1, kept1, tries1) => hash.residue_loop.body stream1
      value1 kept1 tries1)
    (stream, value, kept, tries)

/-- [graupel::hash::residue]:
    Source: 'graupel/core/src/hash.rs' -/
@[reducible]
def _root_.graupel_hash.hash.residue
  (stream : mldsa.keccak.Stream) : Result (Std.U16 × mldsa.keccak.Stream) := do
  hash.residue_loop stream 0#u16 false 0#usize

/-- [graupel::hash::read_residues]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.hash.read_residues_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (i, stream1) ← hash.residue stream
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, stream1, out1))

/-- [graupel::hash::read_residues]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_hash.hash.read_residues_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, stream1, out1) => hash.read_residues_loop.body iter1 stream1
      out1)
    (iter, stream, out)

/-- [graupel::hash::read_residues]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.read_residues
  (stream : mldsa.keccak.Stream) : Result (alloc.vec.Vec Std.U16) := do
  let out := alloc.vec.Vec.with_capacity Std.U16 512#usize
  hash.read_residues_loop { start := 0#usize, «end» := 512#usize } stream out

/-- [graupel::hash::residues]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.residues
  (id : Array Std.U8 48#usize) (place : Array Std.U8 3#usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let x ← mldsa.keccak.Xof.shake128
  let x1 ← mldsa.keccak.Xof.with x hash.label.GENERATOR
  let s ← lift (Array.to_slice id)
  let x2 ← mldsa.keccak.Xof.with x1 s
  let s1 ← lift (Array.to_slice place)
  let x3 ← mldsa.keccak.Xof.with x2 s1
  let s2 ← mldsa.keccak.Xof.finish x3
  hash.read_residues s2

/-- [graupel::hash::streams]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_hash.hash.streams_loop.body
  (id : Array Std.U8 48#usize) (steps : Std.Usize) (rows : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← steps * rows
    let i1 ← k / i
    let i2 ← lift (UScalar.cast .U8 i1)
    let i3 ← k / rows
    let i4 ← i3 % steps
    let i5 ← lift (UScalar.cast .U8 i4)
    let i6 ← k % rows
    let i7 ← lift (UScalar.cast .U8 i6)
    let v ← hash.residues id (Array.make 3#usize [ i2, i5, i7 ])
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU16 out s
    ok (cont (iter1, out1))

/-- [graupel::hash::streams]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_hash.hash.streams_loop
  (iter : core.ops.range.Range Std.Usize) (id : Array Std.U8 48#usize)
  (steps : Std.Usize) (rows : Std.Usize) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => hash.streams_loop.body id steps rows iter1 out1)
    (iter, out)

/-- [graupel::hash::streams]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.streams
  (id : Array Std.U8 48#usize) (outputs : Std.Usize) (steps : Std.Usize)
  (rows : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let i ← outputs * steps
  let i1 ← i * rows
  let i2 ← i1 * 512#usize
  let out := alloc.vec.Vec.with_capacity Std.U16 i2
  let i3 ← outputs * steps
  let i4 ← i3 * rows
  hash.streams_loop { start := 0#usize, «end» := i4 } id steps rows out

/-- [graupel::hash::draw]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.draw
  (coin_key : Slice Std.U8) (party1 : Std.U8) (fresh : Slice Std.U8)
  (purpose : Slice Std.U8) (attempt : Std.Usize) (view : Array Std.U8 64#usize)
  (ciphertexts : Option (Array Std.U8 64#usize)) (length : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let p ← wire.Parts.new
  let i ← lift (UScalar.cast .Usize party1)
  let a ← hash.number i
  let s ← lift (Array.to_slice a)
  let p1 ← wire.Parts.with p s
  let p2 ← wire.Parts.with p1 fresh
  let p3 ← wire.Parts.with p2 purpose
  let a1 ← hash.number attempt
  let s1 ← lift (Array.to_slice a1)
  let p4 ← wire.Parts.with p3 s1
  let s2 ← lift (Array.to_slice view)
  let p5 ← wire.Parts.with p4 s2
  let a2 ← hash.source ciphertexts
  let s3 ← lift (Array.to_slice a2)
  let input ← wire.Parts.with p5 s3
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 length
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s4 ← hash.kmac coin_key hash.label.DRAW input
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
  let v2 := deref_mut_back1 s6
  ok (deref_mut_back v2)

/-- [graupel::hash::pad]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.pad
  (pair_key : Slice Std.U8) (step : Slice Std.U8) (low : Std.U8)
  (high : Std.U8) (view : Array Std.U8 64#usize) (attempt : Std.Usize)
  (ciphertexts : Option (Array Std.U8 64#usize)) (count : Std.Usize)
  (modulus : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let p ← wire.Parts.new
  let i ← lift (UScalar.cast .Usize low)
  let a ← hash.number i
  let s ← lift (Array.to_slice a)
  let p1 ← wire.Parts.with p s
  let i1 ← lift (UScalar.cast .Usize high)
  let a1 ← hash.number i1
  let s1 ← lift (Array.to_slice a1)
  let p2 ← wire.Parts.with p1 s1
  let s2 ← lift (Array.to_slice view)
  let p3 ← wire.Parts.with p2 s2
  let a2 ← hash.number attempt
  let s3 ← lift (Array.to_slice a2)
  let p4 ← wire.Parts.with p3 s3
  let a3 ← hash.source ciphertexts
  let s4 ← lift (Array.to_slice a3)
  let input ← wire.Parts.with p4 s4
  let s5 ← hash.kmac pair_key step input
  hash.below s5 count modulus

/-- [graupel::hash::view_key]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_hash.hash.view_key
  (pair_key : Slice Std.U8) (low : Std.U8) (high : Std.U8)
  (view : Array Std.U8 64#usize) («to» : Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let p ← wire.Parts.new
  let i ← lift (UScalar.cast .Usize low)
  let a ← hash.number i
  let s ← lift (Array.to_slice a)
  let p1 ← wire.Parts.with p s
  let i1 ← lift (UScalar.cast .Usize high)
  let a1 ← hash.number i1
  let s1 ← lift (Array.to_slice a1)
  let p2 ← wire.Parts.with p1 s1
  let s2 ← lift (Array.to_slice view)
  let p3 ← wire.Parts.with p2 s2
  let i2 ← lift (UScalar.cast .Usize «to»)
  let a2 ← hash.number i2
  let s3 ← lift (Array.to_slice a2)
  let input ← wire.Parts.with p3 s3
  let s4 ← hash.kmac pair_key hash.label.VIEW_KEY input
  hash.bytes 32#usize s4

end graupel_hash
