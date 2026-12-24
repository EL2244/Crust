-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesRelation.Types
import Rust.GlazeSamplesRelation.Funs.RelationWeigh
import Rust.GlazeSamplesRelation.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::relation::MASKS]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.MASKS : Std.Usize := 20#usize

/-- [glaze_lasting_samples::relation::SLICES]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.SLICES : Result Std.Usize := relation.values.at.LIMBS + 85#usize

/-- [glaze_lasting_samples::relation::SHORT]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.SHORT : Std.Usize := 48#usize

/-- [glaze_lasting_samples::relation::SALT]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.SALT : Std.Usize := 32#usize

/-- [glaze_lasting_samples::relation::Z_BYTES]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.Z_BYTES : Result Std.Usize := do
  let t ← relation.signed.TEST
  let i ← lift (UScalar.cast .Usize t.z_bits)
  let i1 ← relation.values.ROWS * i
  core.num.Usize.div_ceil i1 8#usize

/-- [glaze_lasting_samples::relation::FRONT]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.FRONT : Result Std.Usize := do
  let i ←
    wide.Modulus.BITS.default
      moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← relation.MASKS * i1
  let i3 ← core.num.Usize.div_ceil i2 8#usize
  let i4 ← relation.MASKS * 44#usize
  let i5 ← core.num.Usize.div_ceil i4 8#usize
  i3 + i5

/-- [glaze_lasting_samples::relation::WIPE]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.WIPE : Result Std.Usize := 1#usize <<< 16#i32

/-- [glaze_lasting_samples::relation::{impl core::clone::Clone for glaze_lasting_samples::relation::Numbers}::clone]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Numbers.Insts.CoreCloneClone.clone
  (self : relation.Numbers) : Result relation.Numbers := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::clone::Clone for glaze_lasting_samples::relation::Numbers}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Numbers.Insts.CoreCloneClone : core.clone.Clone relation.Numbers
  := {
  clone := relation.Numbers.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::marker::Copy for glaze_lasting_samples::relation::Numbers}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Numbers.Insts.CoreMarkerCopy : core.marker.Copy relation.Numbers
  := {
  cloneInst := relation.Numbers.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::marker::StructuralPartialEq for glaze_lasting_samples::relation::Numbers}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Numbers.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq relation.Numbers := {
}

/-- [glaze_lasting_samples::relation::{impl core::cmp::PartialEq<glaze_lasting_samples::relation::Numbers> for glaze_lasting_samples::relation::Numbers}::eq]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Numbers.Insts.CoreCmpPartialEqNumbers.eq
  (self : relation.Numbers) (other : relation.Numbers) : Result Bool := do
  if self.m0 = other.m0
  then
    if self.m1 = other.m1
    then
      if self.b = other.b
      then
        if self.constant = other.constant
        then
          if self.slack = other.slack
          then ok (self.tau = other.tau)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::cmp::PartialEq<glaze_lasting_samples::relation::Numbers> for glaze_lasting_samples::relation::Numbers}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
impl_def relation.Numbers.Insts.CoreCmpPartialEqNumbers : core.cmp.PartialEq
  relation.Numbers relation.Numbers := {
  eq := relation.Numbers.Insts.CoreCmpPartialEqNumbers.eq
  ne := core.cmp.PartialEq.ne.trait_default
    relation.Numbers.Insts.CoreCmpPartialEqNumbers
}

/-- [glaze_lasting_samples::relation::{impl core::cmp::Eq for glaze_lasting_samples::relation::Numbers}::assert_fields_are_eq]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Numbers.Insts.CoreCmpEq.assert_fields_are_eq
  (self : relation.Numbers) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::cmp::Eq for glaze_lasting_samples::relation::Numbers}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Numbers.Insts.CoreCmpEq : core.cmp.Eq relation.Numbers := {
  partialEqInst := relation.Numbers.Insts.CoreCmpPartialEqNumbers
  assert_fields_are_eq := relation.Numbers.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting_samples::relation::{impl core::ops::drop::Drop for glaze_lasting_samples::relation::Block}::drop]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Block.Insts.CoreOpsDropDrop.drop
  (self : relation.Block) : Result relation.Block := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.kappa
  ok { self with seed := a, kappa := a1 }

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::ops::drop::Drop for glaze_lasting_samples::relation::Block}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Block.Insts.CoreOpsDropDrop : core.ops.drop.Drop relation.Block
  := {
  drop := relation.Block.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_lasting_samples::relation::{impl core::clone::Clone for glaze_lasting_samples::relation::Fail}::clone]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Fail.Insts.CoreCloneClone.clone
  (self : relation.Fail) : Result relation.Fail := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::clone::Clone for glaze_lasting_samples::relation::Fail}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Fail.Insts.CoreCloneClone : core.clone.Clone relation.Fail := {
  clone := relation.Fail.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::marker::Copy for glaze_lasting_samples::relation::Fail}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Fail.Insts.CoreMarkerCopy : core.marker.Copy relation.Fail := {
  cloneInst := relation.Fail.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::marker::StructuralPartialEq for glaze_lasting_samples::relation::Fail}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Fail.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq relation.Fail := {
}

/-- [glaze_lasting_samples::relation::{impl core::cmp::PartialEq<glaze_lasting_samples::relation::Fail> for glaze_lasting_samples::relation::Fail}::eq]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Fail.Insts.CoreCmpPartialEqFail.eq
  (self : relation.Fail) (other : relation.Fail) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::cmp::PartialEq<glaze_lasting_samples::relation::Fail> for glaze_lasting_samples::relation::Fail}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
impl_def relation.Fail.Insts.CoreCmpPartialEqFail : core.cmp.PartialEq
  relation.Fail relation.Fail := {
  eq := relation.Fail.Insts.CoreCmpPartialEqFail.eq
  ne := core.cmp.PartialEq.ne.trait_default
    relation.Fail.Insts.CoreCmpPartialEqFail
}

/-- [glaze_lasting_samples::relation::{impl core::cmp::Eq for glaze_lasting_samples::relation::Fail}::assert_fields_are_eq]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Fail.Insts.CoreCmpEq.assert_fields_are_eq
  (self : relation.Fail) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::cmp::Eq for glaze_lasting_samples::relation::Fail}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Fail.Insts.CoreCmpEq : core.cmp.Eq relation.Fail := {
  partialEqInst := relation.Fail.Insts.CoreCmpPartialEqFail
  assert_fields_are_eq := relation.Fail.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting_samples::relation::{impl core::clone::Clone for glaze_lasting_samples::relation::Places}::clone]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Places.Insts.CoreCloneClone.clone
  (self : relation.Places) : Result relation.Places := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.setup
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.run
  let i ← lift (core.clone.impls.CloneUsize.clone self.prover)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.block)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.rank)
  ok { setup := a, run := a1, prover := i, block := i1, rank := i2 }

/-- Trait implementation: [glaze_lasting_samples::relation::{impl core::clone::Clone for glaze_lasting_samples::relation::Places}]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.Places.Insts.CoreCloneClone : core.clone.Clone relation.Places
  := {
  clone := relation.Places.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting_samples::relation::{glaze_lasting_samples::relation::Places}::vectors]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Places.vectors
  (self : relation.Places) («end» : Std.Usize) : Result inner.Vectors := do
  inner.Vectors.new
    {
      setup := self.setup,
      prover := self.prover,
      run := self.run,
      «using» := (inner.Use.Block self.block)
    } self.rank 0#usize «end»

/-- [glaze_lasting_samples::relation::split]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.split_loop.body
  (v : alloc.vec.Vec Std.I16) (coins : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (alloc.vec.Vec Std.I16) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.I16) 2#usize)) (Array (alloc.vec.Vec Std.I16) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I16) v x
    let i1 ← lift (IScalar.cast .I32 i)
    let i2 ← x / 2#usize
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) coins
        i2
    let i4 ← x % 2#usize
    let i5 ← 4#usize * i4
    let i6 ← i3 >>> i5
    let i7 ← lift (i6 &&& 15#u8)
    let i8 ← lift (UScalar.hcast .I32 i7)
    let i9 ← i1 + i8
    let high ← i9 >>> 4#i32
    let (v1, index_mut_back) ← Array.index_mut_usize out 0#usize
    let i10 ← lift (IScalar.cast .I16 high)
    let v2 ← alloc.vec.Vec.push v1 i10
    let out1 := index_mut_back v2
    let (v3, index_mut_back1) ← Array.index_mut_usize out1 1#usize
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I16) v x
    let i12 ← lift (IScalar.cast .I32 i11)
    let i13 ← 16#i32 * high
    let i14 ← i12 - i13
    let i15 ← lift (IScalar.cast .I16 i14)
    let v4 ← alloc.vec.Vec.push v3 i15
    let a := index_mut_back1 v4
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::relation::split]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.split_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I16)
  (coins : alloc.vec.Vec Std.U8) (out : Array (alloc.vec.Vec Std.I16) 2#usize)
  :
  Result (Array (alloc.vec.Vec Std.I16) 2#usize)
  := do
  loop
    (fun (iter1, out1) => relation.split_loop.body v coins iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::split]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.split
  (st : relation.Statement) :
  Result (Array (alloc.vec.Vec Std.I16) 2#usize)
  := do
  let i ← relation.values.DIM * relation.values.DIM
  let i1 ← core.num.Usize.div_ceil i 2#usize
  let coins ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let s ← lift (Array.to_slice st.toss)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) st.context
      { start := 64#usize }
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-samples/split") s2
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut coins)
  let (_, s4) ← glaze.draw.Draw.fill d s3
  let i2 ← relation.values.DIM * relation.values.DIM
  let v := alloc.vec.Vec.with_capacity Std.I16 i2
  let i3 ← relation.values.DIM * relation.values.DIM
  let v1 := alloc.vec.Vec.with_capacity Std.I16 i3
  let i4 ← relation.values.DIM * relation.values.DIM
  let coins1 := deref_mut_back s4
  relation.split_loop { start := 0#usize, «end» := i4 } st.rotation coins1
    (Array.make 2#usize [ v, v1 ])

/-- [glaze_lasting_samples::relation::draws]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.draws
  (label : Str) (context : Array Std.U8 70#usize) (seed : Slice Std.U8)
  (run : Array Std.U8 64#usize) :
  Result glaze_lasting.draws.Draws
  := do
  let s ← lift (Array.to_slice context)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, seed ]))
  let a ← glaze_joined.wire.digest label s1
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  glaze_lasting.draws.Draws.new a1 run

/-- [glaze_lasting_samples::relation::packed]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.packed
  (samples1 : Slice moulin_mpc.ring.int192.I192) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len samples1
  let i1 ←
    samples.bytes moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus i
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ←
    samples.pack moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      samples1 v1
  ok (deref_mut_back v2)

/-- [glaze_lasting_samples::relation::leaf_digest]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.leaf_digest
  (context : Array Std.U8 70#usize) (attempt : Std.U64) (salt : Slice Std.U8)
  (samples1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 18#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 108#u8, 101#u8, 97#u8, 102#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let out := Array.repeat 64#usize 0#u8
  let s1 ← lift (Array.to_slice context)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let a ← lift (core.num.U64.to_le_bytes attempt)
  let s2 ← lift (Array.to_slice a)
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let x3 ← mldsa.keccak.Xof.absorb_string x2 salt
  let x4 ← mldsa.keccak.Xof.absorb_string x3 samples1
  let s3 ← mldsa.keccak.Xof.finish x4
  let (s4, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := relation.SHORT }
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  ok (index_mut_back s5)

/-- [glaze_lasting_samples::relation::leaf]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.leaf
  (d : glaze_lasting.draws.Draws) (own : Slice moulin_mpc.ring.int192.I192)
  (values : Slice moulin_core.field.Fp) (attempt : Std.U64) :
  Result (samples.Sent × (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let a := Array.repeat 32#usize 0#u8
  let salt ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← lift (UScalar.cast .Usize attempt)
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) salt
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let s1 ← glaze_lasting.draws.Draws.bytes d (Rust.toStr "salt") i s
  let i1 ← lift (UScalar.cast .Usize attempt)
  let c ← params.ERROR
  let s2 ←
    glaze_lasting.draws.Draws.chain d (Rust.toStr "leaf") i1 c relation.values.at.Y
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v
  let s4 ←
    samples.commit moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      own values s3
  let a2 := index_mut_back s1
  let salt1 := deref_mut_back a2
  ok (s4, salt1)

/-- [glaze_lasting_samples::relation::leaves]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.leaves_loop.body
  (a : Array Std.U8 70#usize) (a1 : Array Std.I32 128#usize) (first : Std.U64)
  (pre : Slice glaze_lasting.relation.Pre)
  (held : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (d : glaze_lasting.draws.Draws)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize))
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let p ← Slice.index_usize pre k
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← relation.values.leaf a1 p s
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) held
    let s2 := alloc.vec.Vec.deref v1
    let v2 := deref_mut_back1 s1
    let values1 := deref_mut_back v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
    let s3 := alloc.vec.Vec.deref v3
    let i ← lift (UScalar.cast .U64 k)
    let i1 ← first + i
    let (sent, salt) ← relation.leaf d s2 s3 i1
    let i2 ← lift (UScalar.cast .U64 k)
    let i3 ← first + i2
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) salt
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) sent.samples
    let s5 := alloc.vec.Vec.deref v4
    let z ← relation.packed s5
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s6 := alloc.vec.Vec.deref v5
    let a3 ← relation.leaf_digest a i3 s4 s6
    let out1 ← alloc.vec.Vec.push out a3
    ok (cont (iter1, out1, values1))

/-- [glaze_lasting_samples::relation::leaves]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 70#usize)
  (a1 : Array Std.I32 128#usize) (first : Std.U64)
  (pre : Slice glaze_lasting.relation.Pre)
  (held : moulin_core.secret.Secret (alloc.vec.Vec
  moulin_mpc.ring.int192.I192)) (d : glaze_lasting.draws.Draws)
  (out : alloc.vec.Vec (Array Std.U8 64#usize))
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1, values1) => relation.leaves_loop.body a a1 first pre
      held d iter1 out1 values1)
    (iter, out, values)

/-- [glaze_lasting_samples::relation::leaves]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.leaves
  (places : relation.Places) (own : Slice Std.I32) (block : relation.Block)
  (first : Std.U64) (pre : Slice glaze_lasting.relation.Pre) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let «public» ← relation.Places.vectors places relation.values.at.Y
  let p ← inner.Vectors.impl.all «public»
  let s ← lift (Array.to_slice (Array.make 1#usize [ p ]))
  let held ← inner.inner «public» s own
  let s1 ← lift (Array.to_slice block.seed)
  let d ←
    relation.draws (Rust.toStr "glaze-samples/block-draws") block.context s1
      places.run
  let i := Slice.len pre
  let out := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO relation.values.at.Y
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len pre
  relation.leaves_loop { start := 0#usize, «end» := i1 } block.context
    block.kappa first pre held d out values

/-- [glaze_lasting_samples::relation::opening]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.opening
  (label : Slice Std.U8) (st : relation.Statement) (leaf : Slice Std.U8) :
  Result mldsa.keccak.Xof
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let s ← lift (Array.to_slice st.binding)
  let x1 ← mldsa.keccak.Xof.absorb_string x s
  mldsa.keccak.Xof.absorb_string x1 leaf

/-- [glaze_lasting_samples::relation::matrix_stream]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.matrix_stream
  (opened : mldsa.keccak.Xof) (first : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone opened
  let x1 ← mldsa.keccak.Xof.absorb_string x first
  mldsa.keccak.Xof.finish x1

/-- [glaze_lasting_samples::relation::weights]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.weights
  (st : relation.Statement) (stages : Array (Slice Std.U8) 3#usize)
  (z : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec field.K))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 119#u8, 101#u8, 105#u8, 103#u8,
        104#u8, 116#u8, 115#u8
        ]))
  let s1 ← Array.index_usize stages 0#usize
  let _ ← Array.index_usize stages 0#usize
  let x ← relation.opening s st s1
  let s2 ← Array.index_usize stages 1#usize
  let _ ← Array.index_usize stages 1#usize
  let x1 ← mldsa.keccak.Xof.absorb_string x s2
  let x2 ← mldsa.keccak.Xof.absorb_string x1 z
  let s3 ← Array.index_usize stages 2#usize
  let _ ← Array.index_usize stages 2#usize
  let x3 ← mldsa.keccak.Xof.absorb_string x2 s3
  let s4 ← mldsa.keccak.Xof.finish x3
  let pd := Array.repeat 64#usize 0#u8
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut pd)
  let (s6, s7) ← mldsa.keccak.Stream.squeeze s4 s5
  let pd1 := to_slice_mut_back s7
  let i ← relation.values.count st.numbers
  let (v, _) ← relation.weigh.draw s6 i
  ok (pd1, v)

/-- [glaze_lasting_samples::relation::lanes]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.lanes_loop0_loop0.body
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))) (mldsa.keccak.Stream
    × (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some v =>
    let (f, s1) ← glaze_lasting.pairs.draw_p s
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.field.Fp)) out l
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 v
    let v2 := index_mut_back1 f
    let out1 := index_mut_back v2
    ok (cont (iter1, s1, out1))

/-- [glaze_lasting_samples::relation::lanes]: loop 1:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.lanes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) (l : Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, s1, out1) => relation.lanes_loop0_loop0.body l iter1 s1 out1)
    (iter, s, out)

/-- [glaze_lasting_samples::relation::lanes]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.lanes_loop0.body
  (places : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))) (alloc.vec.Vec
    (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← places - params.HASHED
    let (s1, out1) ←
      relation.lanes_loop0_loop0 { start := 0#usize, «end» := i } s out l
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec moulin_core.field.Fp)) out1 l
    let i1 ← places - params.HASHED
    let i2 ← i1 + l
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i2
    let v1 := index_mut_back1 moulin_core.field.Fp.ONE
    let out2 := index_mut_back v1
    ok (cont (iter1, s1, out2))

/-- [glaze_lasting_samples::relation::lanes]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.lanes_loop0
  (iter : core.ops.range.Range Std.Usize) (places : Std.Usize)
  (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, s1, out1) => relation.lanes_loop0.body places iter1 s1 out1)
    (iter, s, out)

/-- [glaze_lasting_samples::relation::lanes]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.lanes
  (pd : Array Std.U8 64#usize) (parties : Array Std.Usize 2#usize)
  (masks : Slice Std.U8) (counters : Slice Std.U8) (places : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 21#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 99#u8, 111#u8, 108#u8, 117#u8,
        109#u8, 110#u8, 115#u8
        ]))
  let x ← mldsa.keccak.Xof.labelled s
  let s1 ← lift (Array.to_slice pd)
  let x1 ← mldsa.keccak.Xof.absorb_string x s1
  let i ← Array.index_usize parties 0#usize
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← Array.index_usize parties 1#usize
  let i3 ← lift (UScalar.cast .U8 i2)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ i1, i3 ]))
  let x2 ← mldsa.keccak.Xof.absorb_string x1 s2
  let x3 ← mldsa.keccak.Xof.absorb_string x2 masks
  let x4 ← mldsa.keccak.Xof.absorb_string x3 counters
  let s3 ← mldsa.keccak.Xof.finish x4
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO places
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      moulin_core.field.Fp.Insts.CoreCloneClone) v params.HASHED
  relation.lanes_loop0 { start := 0#usize, «end» := params.HASHED } places s3
    out

/-- [glaze_lasting_samples::relation::sums]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.sums
  (columns : Slice moulin_core.field.Fp) (u : field.K) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len columns
  let i1 ← i + 5#usize
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let all ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let all1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes all columns
  let s ← lift (Array.to_slice u)
  let all2 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes all1 s
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) all2
  let i2 := alloc.vec.Vec.len v1
  let i3 ← 6#usize * i2
  let v2 := alloc.vec.Vec.with_capacity Std.U8 i3
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) all2
  let s1 := alloc.vec.Vec.deref v3
  let (v4, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v5 ←
    moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack s1 v4
  ok (deref_mut_back v5)

/-- [glaze_lasting_samples::relation::listed_bytes]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.listed_bytes (numbers : relation.Numbers) : Result Std.Usize := do
  let i ← relation.values.count numbers
  let i1 ←
    samples.bytes moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus i
  let i2 ← relation.SALT + i1
  let i3 ← relation.Z_BYTES
  i2 + i3

/-- [glaze_lasting_samples::relation::well_formed]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.well_formed_loop.body
  (a : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) (weight : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.I64) (Bool
    × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (ok1, weight))
  | some i =>
    let i1 ← Array.index_usize a i
    let b : Bool ←
      if (-1)#i64 <= i1
      then do
           let i2 ← Array.index_usize a i
           ok (i2 <= 1#i64)
      else ok false
    let i2 ← Array.index_usize a i
    let i3 ← lift (IScalar.cast_fromBool .I64 (i2 != 0#i64))
    let weight1 ← weight + i3
    ok (cont (iter1, ok1 && b, weight1))

/-- [glaze_lasting_samples::relation::well_formed]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.well_formed_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (ok1 : Bool) (weight : Std.I64) :
  Result (Bool × Std.I64)
  := do
  loop
    (fun (iter1, ok2, weight1) => relation.well_formed_loop.body a iter1 ok2
      weight1)
    (iter, ok1, weight)

/-- [glaze_lasting_samples::relation::well_formed]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.well_formed (st : relation.Statement) : Result Bool := do
  let i := alloc.vec.Vec.len st.rotation
  let i1 ← relation.values.DIM * relation.values.DIM
  let ok1 : Bool ←
    if i = i1
    then
      do
      let i2 ← Array.index_usize st.shifts 0#usize
      if i2 < 32#u8
      then
        let i3 ← Array.index_usize st.shifts 1#usize
        if i3 < 32#u8
        then relation.takes st.numbers
        else ok false
      else ok false
    else ok false
  let (ok2, weight) ←
    relation.well_formed_loop { start := 0#usize, «end» := 256#usize } 
      st.c ok1 0#i64
  if ok2
  then
    if weight = st.numbers.tau
    then
      let i2 ← relation.values.count st.numbers
      let i3 ← relation.SLICES
      ok (i2 <= i3)
    else ok false
  else ok false

/-- [glaze_lasting_samples::relation::trial]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.trial_loop0.body
  (z : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (w : relation.values.Witness) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    relation.values.Witness) relation.values.Witness)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let i ← Slice.index_usize z j
    let f ← relation.values.residue i
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w.values
    let i1 ← relation.values.at.Y + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i1
    let v1 := index_mut_back f
    let s := deref_mut_back v1
    ok (cont (iter1, { w with values := s }))

/-- [glaze_lasting_samples::relation::trial]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.trial_loop0
  (iter : core.ops.range.Range Std.Usize) (w : relation.values.Witness)
  (z : Slice Std.I64) :
  Result relation.values.Witness
  := do
  loop
    (fun (iter1, w1) => relation.trial_loop0.body z iter1 w1)
    (iter, w)

/-- [glaze_lasting_samples::relation::trial]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.trial_loop1.body
  (v : Slice Std.I64) (sign : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (z : Slice Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I64))
    (Slice Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let i ← Slice.index_usize z j
    let i1 ← Slice.index_usize v j
    let i2 ← lift (core.num.I64.wrapping_mul sign i1)
    let i3 ← lift (core.num.I64.wrapping_add i i2)
    let s ← Slice.update z j i3
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::trial]: loop 1:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.trial_loop1
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I64)
  (v : Slice Std.I64) (sign : Std.I64) :
  Result (Slice Std.I64)
  := do
  loop
    (fun (iter1, z1) => relation.trial_loop1.body v sign iter1 z1)
    (iter, z)

/-- [glaze_lasting_samples::relation::trial]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.trial
  (b : relation.Begun) (w : relation.values.Witness)
  (rounder : glaze.normal.Rounder) (trial : Std.Usize) (g : Slice Std.I16)
  (z : Slice Std.I64) (v : Slice Std.I64) :
  Result ((samples.Sent × Bool) × relation.Begun × relation.values.Witness ×
    (Slice Std.I16) × (Slice Std.I64) × (Slice Std.I64))
  := do
  let t ← relation.signed.TEST
  let (d, z1) ← glaze_joined.short.mask t b.d rounder z
  let (i, d1) ← glaze.draw.Draw.u64 d
  let i1 ← lift (i &&& 1#u64)
  let i2 ← i1 <<< 1#i32
  let i3 ← lift (UScalar.hcast .I64 i2)
  let sign ← lift (core.num.I64.wrapping_sub 1#i64 i3)
  let w1 ←
    relation.trial_loop0 { start := 0#usize, «end» := relation.values.ROWS } w
      z1
  let f ← relation.values.residue sign
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w1.values
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v1 relation.values.at.SIGN
  let i4 ← relation.values.at.TOP - relation.values.at.Y
  let c ← params.ERROR
  let er ← glaze_lasting.draws.Draws.chain b.of_call (Rust.toStr "first") trial c i4
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) b.held
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_mpc.ring.int192.I192) v2
      { start := relation.values.at.Y, «end» := relation.values.at.TOP }
  let v3 := index_mut_back f
  let s1 := deref_mut_back v3
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_core.field.Fp) v4
      { start := relation.values.at.Y, «end» := relation.values.at.TOP }
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) er
  let s3 := alloc.vec.Vec.deref v5
  let sent ←
    samples.commit moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      s s2 s3
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) sent.samples
  let s4 := alloc.vec.Vec.deref v6
  let z2 ← relation.packed s4
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z2
  let s5 := alloc.vec.Vec.deref v7
  let s6 ← relation.matrix_stream b.opened s5
  let (_, g1) ← relation.signed.hidden_matrix s6 g
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) w1.x
  let s7 := alloc.vec.Vec.deref v8
  let v9 ← relation.signed.times g1 s7 v
  let z3 ←
    relation.trial_loop1 { start := 0#usize, «end» := relation.values.ROWS } z1
      v9 sign
  let (kept, d2) ← relation.signed.keep d1 z3 v9
  ok ((sent, kept), { b with d := d2 }, { w1 with values := s1 }, g1, z3, v9)

/-- [glaze_lasting_samples::relation::trials]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.trials_loop.body
  (rounder : glaze.normal.Rounder) (b : relation.Begun)
  (w : relation.values.Witness) (g : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (z : zeroize.Zeroizing (Array Std.I64 59#usize))
  (v : zeroize.Zeroizing (Array Std.I64 59#usize))
  (last : (samples.Sent × Bool)) (count : Std.Usize) :
  Result (ControlFlow (relation.Begun × relation.values.Witness ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I16)) × (zeroize.Zeroizing (Array
    Std.I64 59#usize)) × (zeroize.Zeroizing (Array Std.I64 59#usize)) ×
    (samples.Sent × Bool) × Std.Usize) (relation.Begun ×
    relation.values.Witness × (zeroize.Zeroizing (alloc.vec.Vec Std.I16)) ×
    (zeroize.Zeroizing (Array Std.I64 59#usize)) × samples.Sent × Bool))
  := do
  let (s, b1) := last
  if b1
  then ok (done (b, w, g, z, s, true))
  else
    let i ← glaze_joined.short.TRIALS
    if count < i
    then
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I16.Insts.ZeroizeDefaultIsZeroes)) g
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let (a, deref_mut_back2) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 59#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) z
      let (s2, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.I64)) a ()
      let (a1, deref_mut_back3) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 59#usize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) v
      let (s3, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.I64)) a1 ()
      let (last1, b2, w1, s4, s5, s6) ←
        relation.trial b w rounder count s1 s2 s3
      let count1 ← count + 1#usize
      let a2 := index_mut_back1 s6
      let v2 := deref_mut_back3 a2
      let a3 := index_mut_back s5
      let z1 := deref_mut_back2 a3
      let v3 := deref_mut_back1 s4
      let g1 := deref_mut_back v3
      ok (cont (b2, w1, g1, z1, v2, last1, count1))
    else ok (done (b, w, g, z, s, false))

/-- [glaze_lasting_samples::relation::trials]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.trials_loop
  (b : relation.Begun) (w : relation.values.Witness)
  (rounder : glaze.normal.Rounder)
  (g : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (z : zeroize.Zeroizing (Array Std.I64 59#usize))
  (v : zeroize.Zeroizing (Array Std.I64 59#usize))
  (last : (samples.Sent × Bool)) (count : Std.Usize) :
  Result (relation.Begun × relation.values.Witness × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I16)) × (zeroize.Zeroizing (Array Std.I64 59#usize)) ×
    samples.Sent × Bool)
  := do
  loop
    (fun (b1, w1, g1, z1, v1, last1, count1) => relation.trials_loop.body
      rounder b1 w1 g1 z1 v1 last1 count1)
    (b, w, g, z, v, last, count)

/-- [glaze_lasting_samples::relation::trials]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.trials
  (b : relation.Begun) (w : relation.values.Witness) :
  Result ((core.result.Result relation.Kept relation.Fail) × relation.Begun ×
    relation.values.Witness)
  := do
  let rounder ← glaze.normal.Rounder.new
  let i ← relation.values.TESTED
  let i1 ← relation.values.ROWS * i
  let v ← alloc.vec.from_elem core.clone.CloneI16 0#i16 i1
  let g ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes)) v
  let a := Array.repeat 59#usize 0#i64
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 59#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let a1 := Array.repeat 59#usize 0#i64
  let v1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 59#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I16.Insts.ZeroizeDefaultIsZeroes)) g
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (a2, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 59#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) z
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.I64)) a2 ()
  let (a3, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 59#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) v1
  let (s2, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.I64)) a3 ()
  let (last, b1, w1, s3, s4, s5) ← relation.trial b w rounder 0#usize s s1 s2
  let a4 := index_mut_back1 s5
  let v3 := deref_mut_back3 a4
  let a5 := index_mut_back s4
  let z1 := deref_mut_back2 a5
  let v4 := deref_mut_back1 s3
  let g1 := deref_mut_back v4
  let (b2, w2, g2, z2, s6, b3) ←
    relation.trials_loop b1 w1 rounder g1 z1 v3 last 1#usize
  if b3
  then
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) g2
    let s7 := alloc.vec.Vec.deref v5
    ct.open_slice core.marker.CopyI16 s7
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 59#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) z2
    let s8 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.I64)) a6 ()
    ct.open_slice core.marker.CopyI64 s8
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) g2
    let s9 := alloc.vec.Vec.deref v6
    let v7 ← alloc.slice.Slice.to_vec core.clone.CloneI16 s9
    let a7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 59#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) z2
    let s10 ← lift (Array.to_slice a7)
    let v8 ← alloc.slice.Slice.to_vec core.clone.CloneI64 s10
    ok (core.result.Result.Ok { sent := s6, g := v7, z := v8 }, b2, w2)
  else ok (core.result.Result.Err relation.Fail.Tries, b2, w2)

/-- [glaze_lasting_samples::relation::z_form]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.z_form : Result moulin_core.pack.Vector := do
  let t ← relation.signed.TEST
  moulin_core.pack.Vector.integers relation.values.ROWS t.z_bits

/-- [glaze_lasting_samples::relation::z_bytes]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.z_bytes_loop.body
  (z : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (moved : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done moved)
  | some j =>
    let i ← Slice.index_usize z j
    let t ← relation.signed.TEST
    let i1 ← t.z_bits - 1#u32
    let i2 ← 1#i64 <<< i1
    let i3 ← i + i2
    let i4 ← lift (IScalar.hcast .U64 i3)
    let moved1 ← alloc.vec.Vec.push moved i4
    ok (cont (iter1, moved1))

/-- [glaze_lasting_samples::relation::z_bytes]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.z_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I64)
  (moved : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, moved1) => relation.z_bytes_loop.body z iter1 moved1)
    (iter, moved)

/-- [glaze_lasting_samples::relation::z_bytes]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.z_bytes (z : Slice Std.I64) : Result (alloc.vec.Vec Std.U8) := do
  let moved := alloc.vec.Vec.with_capacity Std.U64 relation.values.ROWS
  let i ← relation.Z_BYTES
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let moved1 ←
    relation.z_bytes_loop { start := 0#usize, «end» := relation.values.ROWS } z
      moved
  let v ← relation.z_form
  let s := alloc.vec.Vec.deref moved1
  moulin_core.pack.Vector.write_words v out s

/-- [glaze_lasting_samples::relation::at_places]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.at_places
  (vectors : inner.Vectors) (first : Std.Usize) (count : Std.Usize)
  (x : Slice Std.I32) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 1#usize [ ({ first, count } : inner.Part) ]))
  inner.inner vectors s x

/-- [glaze_lasting_samples::relation::begin]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.begin
  (st : relation.Statement) (places : relation.Places) (own : Slice Std.I32)
  (block : relation.Block) (values : Slice moulin_core.field.Fp)
  (seed : Slice Std.U8) (verifiers : Std.Usize) :
  Result relation.Begun
  := do
  let i ← relation.MASKS * verifiers
  let i1 ← relation.SLICES
  let i2 ← i1 + i
  let vectors ← relation.Places.vectors places i2
  let i3 := Slice.len values
  let held ← relation.at_places vectors 0#usize i3 own
  let s ← lift (Array.to_slice block.seed)
  let of_block ←
    relation.draws (Rust.toStr "glaze-samples/block-draws") block.context s
      places.run
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) held
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_mpc.ring.int192.I192) v { «end» := relation.values.at.Y }
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) values { «end» := relation.values.at.Y }
  let (first, salt) ← relation.leaf of_block s1 s2 st.attempt
  let of_call ←
    relation.draws (Rust.toStr "glaze-samples/call-draws") block.context seed
      places.run
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) first.samples
  let s3 := alloc.vec.Vec.deref v1
  let leaf ← relation.packed s3
  let s4 ← lift (Array.to_slice block.context)
  let s5 ← lift (Array.to_slice (Array.make 2#usize [ s4, seed ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-samples/trial") s5
  let s6 ←
    lift (Array.to_slice
      (Array.make 20#usize [
        103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8, 109#u8,
        112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 109#u8, 97#u8, 116#u8, 114#u8,
        105#u8, 120#u8
        ]))
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) leaf
  let s7 := alloc.vec.Vec.deref v2
  let opened ← relation.opening s6 st s7
  ok { vectors, held, first, salt, of_call, d, opened }

/-- [glaze_lasting_samples::relation::{glaze_lasting_samples::relation::Listed}::numbers]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Listed.numbers
  (self : relation.Listed) (long : Slice Std.I32) (i : Std.Usize)
  (h : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) self.w
  let n := alloc.vec.Vec.len v
  let i1 ← relation.MASKS * i
  let i2 ← relation.SLICES
  let i3 ← i2 + i1
  let s ←
    lift (Array.to_slice
      (Array.make 2#usize [
        ({ first := 0#usize, count := n } : inner.Part),
        ({ first := i3, count := relation.MASKS } : inner.Part)
        ]))
  samples.dithered long self.vectors s self.of_call (Rust.toStr "dither") h

/-- [glaze_lasting_samples::relation::{glaze_lasting_samples::relation::Listed}::opened]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.Listed.opened_loop0.body
  (self : relation.Listed) (lanes : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (opened : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opened)
  | some l =>
    let v ← Slice.index_usize lanes l
    let s := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.values
    let s1 := alloc.vec.Vec.deref v1
    let f ← moulin_core.field.Fp.dot s s1
    let opened1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes opened f
    ok (cont (iter1, opened1))

/-- [glaze_lasting_samples::relation::{glaze_lasting_samples::relation::Listed}::opened]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.Listed.opened_loop0
  (iter : core.ops.range.Range Std.Usize) (self : relation.Listed)
  (lanes : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (opened : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, opened1) => relation.Listed.opened_loop0.body self lanes iter1
      opened1)
    (iter, opened)

/-- [glaze_lasting_samples::relation::{glaze_lasting_samples::relation::Listed}::opened]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.Listed.opened_loop1.body
  (u : Array field.K 4#usize) (iter : core.ops.range.Range Std.Usize)
  (opened : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opened)
  | some e =>
    let k ← Array.index_usize u e
    let s ← lift (Array.to_slice k)
    let opened1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes opened s
    ok (cont (iter1, opened1))

/-- [glaze_lasting_samples::relation::{glaze_lasting_samples::relation::Listed}::opened]: loop 1:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.Listed.opened_loop1
  (iter : core.ops.range.Range Std.Usize) (u : Array field.K 4#usize)
  (opened : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, opened1) => relation.Listed.opened_loop1.body u iter1 opened1)
    (iter, opened)

/-- [glaze_lasting_samples::relation::{glaze_lasting_samples::relation::Listed}::opened]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Listed.opened
  (self : relation.Listed) (lanes : Slice (alloc.vec.Vec moulin_core.field.Fp))
  (u : Array field.K 4#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp relation.MASKS
  let opened ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let opened1 ←
    relation.Listed.opened_loop0 { start := 0#usize, «end» := params.HASHED }
      self lanes opened
  relation.Listed.opened_loop1 { start := 1#usize, «end» := 4#usize } u opened1

/-- [glaze_lasting_samples::relation::{glaze_lasting_samples::relation::Listed}::hand]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.Listed.hand
  (self : relation.Listed) (st : relation.Statement)
  (split : Array (alloc.vec.Vec Std.I16) 2#usize) (i : Std.Usize)
  (h : Std.Usize) (long : Slice Std.I32) :
  Result ((alloc.vec.Vec Std.U8) × relation.Listed)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) self.w
  let n := alloc.vec.Vec.len v
  let masks ←
    glaze_lasting.draws.Draws.uniform_p self.of_call (Rust.toStr "mask") i
      relation.MASKS
  let c ← params.ERROR
  let er ←
    glaze_lasting.draws.Draws.chain self.of_call (Rust.toStr "masks") i c
      relation.MASKS
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self.held
  let i1 ← relation.MASKS * i
  let i2 ← i + 1#usize
  let i3 ← relation.MASKS * i2
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_mpc.ring.int192.I192) v1 { start := i1, «end» := i3 }
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) masks
  let s1 := alloc.vec.Vec.deref v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) er
  let s2 := alloc.vec.Vec.deref v3
  let sent ←
    samples.commit moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      s s1 s2
  let (v4, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.values
  let (s3, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) v4 { start := n }
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) masks
  let s4 := alloc.vec.Vec.deref v5
  let s5 ←
    core.slice.Slice.copy_from_slice moulin_core.field.Fp.Insts.CoreMarkerCopy
      s3 s4
  let (v6, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self.rests
  let (s6, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_mpc.ring.int192.I192) v6 { start := n }
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) sent.rests
  let s7 := alloc.vec.Vec.deref v7
  let s8 ←
    core.slice.Slice.copy_from_slice
      moulin_mpc.ring.int192.I192.Insts.CoreMarkerCopy s6 s7
  let v8 := index_mut_back s5
  let s9 := deref_mut_back v8
  let v9 := index_mut_back1 s8
  let s10 := deref_mut_back1 v9
  let numbers ←
    relation.Listed.numbers { self with values := s9, rests := s10 } long i h
  let (v10, _) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) numbers
  let (s11, _) ← lift (alloc.vec.Vec.deref_mut v10)
  let v11 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s10
  let s12 := alloc.vec.Vec.deref v11
  let ((counters, tags), _) ←
    samples.rounded moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      s11 s12
  let v12 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) sent.samples
  let s13 := alloc.vec.Vec.deref v12
  let z ← relation.packed s13
  let v13 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s14 := alloc.vec.Vec.deref v13
  let message ← alloc.slice.Slice.to_vec core.clone.CloneU8 s14
  let s15 := alloc.vec.Vec.deref message
  ct.open_slice core.marker.CopyU8 s15
  let counted ← samples.Counters.write counters (alloc.vec.Vec.new Std.U8)
  let s16 := alloc.vec.Vec.deref message
  let s17 := alloc.vec.Vec.deref counted
  let i4 ← n + relation.MASKS
  let lanes ←
    relation.lanes self.pd (Array.make 2#usize [ self.prover, h ]) s16 s17 i4
  let joined ← samples.join_k tags
  let v14 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) joined
  let s18 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.K) v14 { start := n }
  let z1 ← relation.weigh.mask_keys s18
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      z1
  let v15 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) masks
  let s19 := alloc.vec.Vec.deref v15
  let z2 ← relation.weigh.mask_values s19
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      z2
  let both ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 2#usize
      (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes))) (Array.make 2#usize [ a, a1 ])
  let v16 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) self.w
  let s20 := alloc.vec.Vec.deref v16
  let v17 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) joined
  let s21 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.K)
      v17 { «end» := n }
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      2#usize (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes))) both
  let u ←
    relation.weigh.Weights.prove self.weights st split s20 self.images s21 a2
  let s22 := alloc.vec.Vec.deref lanes
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes)) u
  let s23 ←
    relation.Listed.opened { self with values := s9, rests := s10 } s22 a3
  let v18 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s23
  let s24 := alloc.vec.Vec.deref v18
  let message1 ←
    moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.pack s24
      message
  let s25 := alloc.vec.Vec.deref counted
  let message2 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s25
  let s26 ← lift (Array.to_slice self.context)
  let s27 := alloc.vec.Vec.deref message2
  let s28 := alloc.vec.Vec.deref lanes
  let s29 ←
    samples.Table.sums
      moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus tags s28
  let v19 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s29
  let s30 := alloc.vec.Vec.deref v19
  let a4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes)) u
  let k ← Array.index_usize a4 0#usize
  let z3 ← relation.sums s30 k
  let v20 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z3
  let s31 := alloc.vec.Vec.deref v20
  let hash1 ← samples.hash s26 self.prover h s27 s31
  let s32 ← lift (Array.to_slice hash1)
  let message3 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message2 s32
  let s33 := alloc.vec.Vec.deref message3
  ct.open_slice core.marker.CopyU8 s33
  ok (message3, { self with values := s9, rests := s10 })

/-- [glaze_lasting_samples::relation::row]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.row
  (first : Slice moulin_mpc.ring.int192.I192)
  (second : Slice moulin_mpc.ring.int192.I192)
  (third : Slice moulin_mpc.ring.int192.I192) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192))
  := do
  let i := Slice.len first
  let i1 := Slice.len second
  let i2 ← i + i1
  let i3 := Slice.len third
  let i4 ← i2 + i3
  let i5 ← i4 + relation.MASKS
  let v := alloc.vec.Vec.with_capacity moulin_mpc.ring.int192.I192 i5
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v
  let out1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes out first
  let out2 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes out1 second
  moulin_core.secret.SecretVec.extend_from_slice
    moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes out2 third

/-- [glaze_lasting_samples::relation::formed]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.formed
  (st : relation.Statement) (listed : Slice Std.U8) (path : Std.Usize)
  (all : Slice moulin_mpc.ring.int192.I192) (g : Slice Std.I16)
  (z : Slice Std.I64) :
  Result ((Array Std.U8 64#usize) × (Array Std.U8 64#usize) ×
    relation.weigh.Weights)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_mpc.ring.int192.I192) all { «end» := relation.values.at.Y }
  let z1 ← relation.packed s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      moulin_mpc.ring.int192.I192) all
      { start := relation.values.at.Y, «end» := relation.values.at.TOP }
  let z2 ← relation.packed s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_mpc.ring.int192.I192) all { start := relation.values.at.TOP }
  let z3 ← relation.packed s2
  let z4 ← Array.index_usize (Array.make 3#usize [ z1, z2, z3 ]) 0#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z4
  let s3 := alloc.vec.Vec.deref v
  let z5 ← Array.index_usize (Array.make 3#usize [ z1, z2, z3 ]) 1#usize
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z5
  let s4 := alloc.vec.Vec.deref v1
  let z6 ← Array.index_usize (Array.make 3#usize [ z1, z2, z3 ]) 2#usize
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z6
  let s5 := alloc.vec.Vec.deref v2
  let i := Slice.len listed
  let i1 ← relation.Z_BYTES
  let i2 ← i - i1
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) listed
      { start := i2 }
  let (pd, chi) ← relation.weights st (Array.make 3#usize [ s3, s4, s5 ]) s6
  let s7 ← lift (Array.to_slice pd)
  let i3 ← path + relation.SALT
  let s8 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) listed { «end» := i3 }
  let s9 ← lift (Array.to_slice (Array.make 2#usize [ s7, s8 ]))
  let context ←
    glaze_joined.wire.digest (Rust.toStr "glaze-samples/proof-string") s9
  let w ← relation.weigh.Weights.new st chi g z
  ok (pd, context, w)

/-- [glaze_lasting_samples::relation::list]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.list_loop.body
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (wide1 : moulin_core.secret.Secret (alloc.vec.Vec field.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
    (moulin_core.secret.Secret (alloc.vec.Vec field.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide1)
  | some v =>
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 v
    let k ← field.K.of f
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        field.K.Insts.ZeroizeDefaultIsZeroes) wide1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.K)
        v2 v
    let v3 := index_mut_back k
    let wide2 := deref_mut_back v3
    ok (cont (iter1, wide2))

/-- [glaze_lasting_samples::relation::list]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.list_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (wide1 : moulin_core.secret.Secret (alloc.vec.Vec field.K)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec field.K))
  := do
  loop
    (fun (iter1, wide2) => relation.list_loop.body values iter1 wide2)
    (iter, wide1)

/-- [glaze_lasting_samples::relation::list]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.list
  (st : relation.Statement) (split : Array (alloc.vec.Vec Std.I16) 2#usize)
  (prover : Std.Usize) (own : Slice Std.I32) (path : Slice Std.U8)
  (verifiers : Std.Usize) (b : relation.Begun) (w : relation.values.Witness)
  (kept : relation.Kept) :
  Result ((alloc.vec.Vec Std.U8) × relation.Listed)
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w.values
  let n := alloc.vec.Vec.len v
  let i ← n - relation.values.at.TOP
  let c ← params.ERROR
  let er ←
    glaze_lasting.draws.Draws.chain b.of_call (Rust.toStr "second") 0#usize c i
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) b.held
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_mpc.ring.int192.I192) v1 { start := relation.values.at.TOP }
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w.values
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      moulin_core.field.Fp) v2 { start := relation.values.at.TOP }
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) er
  let s2 := alloc.vec.Vec.deref v3
  let last ←
    samples.commit moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      s s1 s2
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) b.first.samples
  let s3 := alloc.vec.Vec.deref v4
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)
      kept.sent.samples
  let s4 := alloc.vec.Vec.deref v5
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) last.samples
  let s5 := alloc.vec.Vec.deref v6
  let all ← relation.row s3 s4 s5
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) b.first.rests
  let s6 := alloc.vec.Vec.deref v7
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) kept.sent.rests
  let s7 := alloc.vec.Vec.deref v8
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) last.rests
  let s8 := alloc.vec.Vec.deref v9
  let rests ← relation.row s6 s7 s8
  let i1 ← n + relation.MASKS
  let v10 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v10
  let v11 ← alloc.vec.from_elem field.K.Insts.CoreCloneClone field.K.ZERO n
  let wide1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) v11
  let v12 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w.values
  let s9 := alloc.vec.Vec.deref v12
  let values1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes values s9
  let (v13, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
  let i2 ← n + relation.MASKS
  let v14 ←
    alloc.vec.Vec.resize moulin_core.field.Fp.Insts.CoreCloneClone v13 i2
      moulin_core.field.Fp.ZERO
  let (v15, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) rests
  let i3 ← n + relation.MASKS
  let v16 ←
    alloc.vec.Vec.resize moulin_mpc.ring.int192.I192.Insts.CoreCloneClone v15
      i3 moulin_mpc.ring.int192.I192.ZERO
  let i4 := Slice.len path
  let i5 ← relation.listed_bytes st.numbers
  let i6 ← i4 + i5
  let listed := alloc.vec.Vec.with_capacity Std.U8 i6
  let listed1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 listed path
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      b.salt
  let s10 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let listed2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 listed1 s10
  let v17 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) all
  let s11 := alloc.vec.Vec.deref v17
  let listed3 ←
    samples.pack moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      s11 listed2
  let s12 := alloc.vec.Vec.deref kept.z
  let v18 ← relation.z_bytes s12
  let s13 := alloc.vec.Vec.deref v18
  let listed4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 listed3 s13
  let s14 := alloc.vec.Vec.deref listed4
  ct.open_slice core.marker.CopyU8 s14
  let v19 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) all
  let s15 := alloc.vec.Vec.deref v19
  ct.open_slice moulin_mpc.ring.int192.I192.Insts.CoreMarkerCopy s15
  let s16 := alloc.vec.Vec.deref listed4
  let i7 := Slice.len path
  let v20 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) all
  let s17 := alloc.vec.Vec.deref v20
  let s18 := alloc.vec.Vec.deref kept.g
  let s19 := alloc.vec.Vec.deref kept.z
  let (pd, context, weights) ← relation.formed st s16 i7 s17 s18 s19
  let i8 ← relation.MASKS * verifiers
  let i9 ← relation.SLICES
  let held ← relation.at_places b.vectors i9 i8 own
  let rests1 := deref_mut_back1 v16
  let values2 := deref_mut_back v14
  let wide2 ← relation.list_loop { start := 0#usize, «end» := n } values2 wide1
  let v21 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) wide2
  let s20 := alloc.vec.Vec.deref v21
  let images ← relation.weigh.Maps.new st split s20 1#usize
  ok (listed4,
    {
      prover,
      vectors := b.vectors,
      of_call := b.of_call,
      weights,
      pd,
      context,
      values := values2,
      rests := rests1,
      held,
      w := wide2,
      images
    })

/-- [glaze_lasting_samples::relation::finish]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.finish_loop.body
  (st : relation.Statement) (split : Array (alloc.vec.Vec Std.I16) 2#usize)
  («to» : Slice (Array Std.Usize 2#usize)) (towards : Slice samples.Toward)
  (iter : core.ops.range.Range Std.Usize) (after : relation.Listed)
  (handed : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × relation.Listed ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (relation.Listed × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (after, handed))
  | some i =>
    let a ← Slice.index_usize «to» i
    let i1 ← Array.index_usize a 0#usize
    let a1 ← Slice.index_usize «to» i
    let i2 ← Array.index_usize a1 1#usize
    let t ← Slice.index_usize towards i2
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) t.long
    let s := alloc.vec.Vec.deref v
    let (v1, after1) ← relation.Listed.hand after st split i i1 s
    let handed1 ← alloc.vec.Vec.push handed v1
    ok (cont (iter1, after1, handed1))

/-- [glaze_lasting_samples::relation::finish]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.finish_loop
  (iter : core.ops.range.Range Std.Usize) (st : relation.Statement)
  (split : Array (alloc.vec.Vec Std.I16) 2#usize) (after : relation.Listed)
  («to» : Slice (Array Std.Usize 2#usize)) (towards : Slice samples.Toward)
  (handed : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (relation.Listed × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, after1, handed1) => relation.finish_loop.body st split «to»
      towards iter1 after1 handed1)
    (iter, after, handed)

/-- [glaze_lasting_samples::relation::finish]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.finish
  (st : relation.Statement) (split : Array (alloc.vec.Vec Std.I16) 2#usize)
  (listed : alloc.vec.Vec Std.U8) (after : relation.Listed)
  («to» : Slice (Array Std.Usize 2#usize)) (towards : Slice samples.Toward) :
  Result relation.Proof
  := do
  let i := Slice.len «to»
  let (after1, handed) ←
    relation.finish_loop { start := 0#usize, «end» := i } st split after «to»
      towards (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  ok { listed, context := after1.context, handed }

/-- [glaze_lasting_samples::relation::prove]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.prove
  (st : relation.Statement) (places : relation.Places) (own : Slice Std.I32)
  (block : relation.Block) (pre : glaze_lasting.relation.Pre)
  (radius : Std.I64) (path : Slice Std.U8) (seed : Slice Std.U8)
  («to» : Slice (Array Std.Usize 2#usize)) (towards : Slice samples.Toward) :
  Result (core.result.Result relation.Proof relation.Fail)
  := do
  let b ← relation.well_formed st
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 st.context
        block.context
    if b1
    then ok (core.result.Result.Err relation.Fail.Form)
    else
      let split ← relation.split st
      let (w, off) ← relation.values.witness st split block.kappa pre radius
      let i ← core.hint.black_box off
      let b2 ← ct.open core.core.marker.CopyBool (i = 0#u64)
      if b2
      then
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w.values
        let s := alloc.vec.Vec.deref v
        let i1 := Slice.len «to»
        let begun ← relation.begin st places own block s seed i1
        let (r, begun1, w1) ← relation.trials begun w
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i2 := Slice.len «to»
          let (listed, after) ←
            relation.list st split places.prover own path i2 begun1 w1 val
          let p ← relation.finish st split listed after «to» towards
          ok (core.result.Result.Ok p)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            relation.Proof (core.convert.FromSame relation.Fail) residual
      else ok (core.result.Result.Err relation.Fail.Witness)
  else ok (core.result.Result.Err relation.Fail.Form)

/-- [glaze_lasting_samples::relation::fields]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.fields_loop.body
  (moved : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (z : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) moved
        j
    let i1 ← lift (UScalar.hcast .I64 i)
    let t ← relation.signed.TEST
    let i2 ← t.z_bits - 1#u32
    let i3 ← 1#i64 <<< i2
    let i4 ← i1 - i3
    let z1 ← alloc.vec.Vec.push z i4
    ok (cont (iter1, z1))

/-- [glaze_lasting_samples::relation::fields]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.fields_loop
  (iter : core.ops.range.Range Std.Usize) (moved : alloc.vec.Vec Std.U64)
  (z : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, z1) => relation.fields_loop.body moved iter1 z1)
    (iter, z)

/-- [glaze_lasting_samples::relation::fields]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.fields
  (n : Std.Usize) (listed : Slice Std.U8) (handed : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × (alloc.vec.Vec
    Std.I64) × samples.Counters × (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let i := Slice.len listed
  let i1 ← relation.Z_BYTES
  let «end» ← i - i1
  let cut ←
    samples.bytes moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      relation.MASKS
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) listed { «end» }
  let o ←
    samples.unpack moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      s n
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) handed
        { «end» := cut }
    let o1 ←
      samples.unpack
        moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus s1
        relation.MASKS
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s2 := alloc.vec.Vec.deref val1
      let val2 ←
        alloc.vec.Vec.extend_from_slice
          moulin_mpc.ring.int192.I192.Insts.CoreCloneClone val s2
      let i2 := Slice.len handed
      let i3 ← i2 - 64#usize
      let i4 ← relation.FRONT
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) handed
          { start := i4, «end» := i3 }
      let i5 ← n + relation.MASKS
      let o2 ← samples.Counters.read s3 i5
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let v ← relation.z_form
        let s4 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) listed
            { start := «end» }
        let b ← moulin_core.pack.fits s4 s5
        if b
        then
          let v1 ← moulin_core.pack.Vector.values relation.MASKS
          let s6 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
          let i6 ← relation.FRONT
          let s7 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) handed
              { start := cut, «end» := i6 }
          let b1 ← moulin_core.pack.fits s6 s7
          if b1
          then
            let v2 ← relation.z_form
            let s8 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) listed
                { start := «end» }
            let moved ← moulin_core.pack.Vector.read_words v2 s8
            let z := alloc.vec.Vec.with_capacity Std.I64 relation.values.ROWS
            let z1 ←
              relation.fields_loop
                { start := 0#usize, «end» := relation.values.ROWS } moved z
            let i7 ← relation.FRONT
            let s9 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) handed
                { start := cut, «end» := i7 }
            let opened ←
              moulin_core.pack.read_into
                moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s9
                (alloc.vec.Vec.new moulin_core.field.Fp)
            ok (some (val2, z1, val3, opened))
          else ok none
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × (alloc.vec.Vec
          Std.I64) × samples.Counters × (alloc.vec.Vec moulin_core.field.Fp))
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × (alloc.vec.Vec Std.I64)
        × samples.Counters × (alloc.vec.Vec moulin_core.field.Fp)) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec moulin_mpc.ring.int192.I192) × (alloc.vec.Vec Std.I64) ×
      samples.Counters × (alloc.vec.Vec moulin_core.field.Fp)) residual

/-- [glaze_lasting_samples::relation::read]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.read
  (st : relation.Statement) (places : relation.Places) (path : Std.Usize)
  (listed : Slice Std.U8) (handed : Slice Std.U8) :
  Result (Option relation.Read)
  := do
  let b ← relation.well_formed st
  if b
  then
    let i := Slice.len listed
    let i1 ← relation.listed_bytes st.numbers
    let i2 ← path + i1
    if i != i2
    then ok none
    else
      let i3 := Slice.len handed
      let i4 ← relation.FRONT
      let i5 ← i4 + 64#usize
      if i3 < i5
      then ok none
      else
        let n ← relation.values.count st.numbers
        let i6 ← path + relation.SALT
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) listed
            { start := i6 }
        let o ← relation.fields n s handed
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (samples1, z, counters, opened) := val
          let s1 := alloc.vec.Vec.deref z
          let b1 ← relation.signed.bounded s1
          if b1
          then
            let s2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                moulin_mpc.ring.int192.I192) samples1
                { «end» := relation.values.at.Y }
            let held ← relation.packed s2
            let s3 ←
              lift (Array.to_slice
                (Array.make 20#usize [
                  103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 45#u8, 115#u8, 97#u8,
                  109#u8, 112#u8, 108#u8, 101#u8, 115#u8, 47#u8, 109#u8, 97#u8,
                  116#u8, 114#u8, 105#u8, 120#u8
                  ]))
            let v ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) held
            let s4 := alloc.vec.Vec.deref v
            let opened_leaf ← relation.opening s3 st s4
            let s5 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                moulin_mpc.ring.int192.I192) samples1
                {
                  start := relation.values.at.Y,
                  «end» := relation.values.at.TOP
                }
            let z1 ← relation.packed s5
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) z1
            let s6 := alloc.vec.Vec.deref v1
            let s7 ← relation.matrix_stream opened_leaf s6
            let (g, _) ← relation.signed.matrix s7
            let s8 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
                moulin_mpc.ring.int192.I192) samples1 { «end» := n }
            let s9 := alloc.vec.Vec.deref g
            let s10 := alloc.vec.Vec.deref z
            let (pd, context, weights) ←
              relation.formed st listed path s8 s9 s10
            let i7 ← path + relation.SALT
            let s11 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) listed
                { start := path, «end» := i7 }
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) held
            let s12 := alloc.vec.Vec.deref v2
            let leaf ← relation.leaf_digest st.context st.attempt s11 s12
            let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 handed
            ok (some
              {
                leaf,
                context,
                st,
                places,
                pd,
                weights,
                samples := samples1,
                counters,
                opened,
                handed := v3
              })
          else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            relation.Read residual
  else ok none

/-- [glaze_lasting_samples::relation::test]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.test_loop.body
  (v : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize) (u : Array field.K 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array field.K
    3#usize)) (Array field.K 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some x =>
    let i ← params.HASHED + x
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v i
    let i1 ← x / 5#usize
    let i2 ← x % 5#usize
    let (k, index_mut_back) ← Array.index_mut_usize u i1
    let a ← Array.update k i2 f
    let a1 := index_mut_back a
    ok (cont (iter1, a1))

/-- [glaze_lasting_samples::relation::test]: loop 0:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.test_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) (u : Array field.K 3#usize) :
  Result (Array field.K 3#usize)
  := do
  loop
    (fun (iter1, u1) => relation.test_loop.body v iter1 u1)
    (iter, u)

/-- [glaze_lasting_samples::relation::test]:
    Source: 'glaze/lasting-samples/src/relation.rs' -/
def _root_.glaze_lasting_samples.relation.test
  (read : relation.Read) (verifier : Std.Usize) (slice : Std.Usize)
  (on : samples.On) :
  Result Std.U64
  := do
  let i := alloc.vec.Vec.len read.samples
  let n ← i - relation.MASKS
  let i1 := alloc.vec.Vec.len read.handed
  let «end» ← i1 - 64#usize
  let i2 ← slice + 1#usize
  let i3 ← relation.MASKS * i2
  let i4 ← relation.SLICES
  let i5 ← i4 + i3
  let vectors ← relation.Places.vectors read.places i5
  let i6 ← relation.MASKS * slice
  let i7 ← relation.SLICES
  let i8 ← i7 + i6
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) on.digits
  let s := alloc.vec.Vec.deref v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) on.long
  let s1 := alloc.vec.Vec.deref v1
  let s2 ←
    lift (Array.to_slice
      (Array.make 2#usize [
        ({ first := 0#usize, count := n } : inner.Part),
        ({ first := i8, count := relation.MASKS } : inner.Part)
        ]))
  let s3 := alloc.vec.Vec.deref read.samples
  let keys ←
    samples.keys moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus s
      s1 vectors s2 s3 read.counters
  let i9 ←
    samples.bytes moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
      relation.MASKS
  let sent ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      read.handed { «end» := i9 }
  let i10 ← relation.FRONT
  let counted ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      read.handed { start := i10, «end» }
  let i11 ← n + relation.MASKS
  let lanes ←
    relation.lanes read.pd
      (Array.make 2#usize [ read.places.prover, verifier ]) sent counted i11
  let joined ← samples.join_k keys
  let u := Array.repeat 3#usize field.K.ZERO
  let u1 ←
    relation.test_loop { start := 0#usize, «end» := 15#usize } read.opened u
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) on.digits
  let s4 := alloc.vec.Vec.deref v2
  let k ← samples.digit_k s4
  let digit ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes) k
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) joined
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      field.K) v3 { start := n }
  let masked ← relation.weigh.mask_keys s5
  let a ← relation.split read.st
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      field.K.Insts.ZeroizeDefaultIsZeroes) joined
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.K)
      v4 { «end» := n }
  let k1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes) digit
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket field.K.Insts.ZeroizeDefaultIsZeroes))
      masked
  let s7 ← lift (Array.to_slice u1)
  let k2 ← relation.weigh.Weights.solve read.weights read.st a s6 k1 a1 s7
  let solved ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes) k2
  let s8 := alloc.vec.Vec.deref lanes
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) on.digits
  let s9 := alloc.vec.Vec.deref v5
  let s10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      moulin_core.field.Fp) read.opened { «end» := params.HASHED }
  let s11 ←
    samples.Table.expected
      moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus keys s8 s9
      s10
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s11
  let s12 := alloc.vec.Vec.deref v6
  let k3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (zeroize.Zeroize.Blanket
      field.K.Insts.ZeroizeDefaultIsZeroes) solved
  let due ← relation.sums s12 k3
  let s13 ← lift (Array.to_slice read.context)
  let s14 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      read.handed { «end» }
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) due
  let s15 := alloc.vec.Vec.deref v7
  let hash1 ← samples.hash s13 read.places.prover verifier s14 s15
  let s16 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      read.handed { start := «end» }
  samples.differ hash1 s16

end glaze_lasting_samples
