-- Written by code/translate.sh from the crate graupel-reshare. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelReshareHash.Types
import Rust.GraupelReshareHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_reshare_hash

variable [X : Ext]

/-- [graupel::hash::label::COMMITTEE]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.graupel.hash.label.COMMITTEE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 17#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 99#u8,
      111#u8, 109#u8, 109#u8, 105#u8, 116#u8, 116#u8, 101#u8, 101#u8
      ])

/-- [graupel::hash::TRIES]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.graupel.hash.TRIES : Std.Usize := 256#usize

/-- [graupel::hash::one_below]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare_hash.graupel.hash.one_below_loop.body
  (modulus : Std.U64) (bytes : Std.Usize) (mask : Std.U64)
  (stream : mldsa.keccak.Stream) (value : Std.U64) (kept : Bool)
  (tries : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × Std.U64 × Bool × Std.Usize)
    (Std.U64 × mldsa.keccak.Stream))
  := do
  if kept
  then ok (done (value, stream))
  else
    if tries < graupel.hash.TRIES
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
def _root_.graupel_reshare_hash.graupel.hash.one_below_loop
  (stream : mldsa.keccak.Stream) (modulus : Std.U64) (bytes : Std.Usize)
  (mask : Std.U64) (value : Std.U64) (kept : Bool) (tries : Std.Usize) :
  Result (Std.U64 × mldsa.keccak.Stream)
  := do
  loop
    (fun (stream1, value1, kept1, tries1) => graupel.hash.one_below_loop.body
      modulus bytes mask stream1 value1 kept1 tries1)
    (stream, value, kept, tries)

/-- [graupel::hash::one_below]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_reshare_hash.graupel.hash.one_below
  (stream : mldsa.keccak.Stream) (modulus : Std.U64) :
  Result (Std.U64 × mldsa.keccak.Stream)
  := do
  let bits ← graupel.hash.width modulus
  let i ← lift (UScalar.cast .Usize bits)
  let i1 ← i + 7#usize
  let bytes ← i1 / 8#usize
  let i2 ← 64#u32 - bits
  let mask ← core.num.U64.MAX >>> i2
  graupel.hash.one_below_loop stream modulus bytes mask 0#u64 false 0#usize

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_reshare_hash.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_reshare_hash.U64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_reshare_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- [graupel::hash::below]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare_hash.graupel.hash.below_loop.body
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
    let (i, stream1) ← graupel.hash.one_below stream modulus
    let v1 ← alloc.vec.Vec.push v i
    let values1 := deref_mut_back v1
    ok (cont (iter1, stream1, values1))

/-- [graupel::hash::below]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_reshare_hash.graupel.hash.below_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (modulus : Std.U64) (values : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, stream1, values1) => graupel.hash.below_loop.body modulus
      iter1 stream1 values1)
    (iter, stream, values)

/-- [graupel::hash::below]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_reshare_hash.graupel.hash.below
  (stream : mldsa.keccak.Stream) (count : Std.Usize) (modulus : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let v := alloc.vec.Vec.with_capacity Std.U64 count
  let values ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  graupel.hash.below_loop { start := 0#usize, «end» := count } stream modulus
    values

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_reshare_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- [graupel::wire::{graupel::wire::Parts}::bytes]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_reshare_hash.graupel.wire.Parts.bytes
  (self : graupel.wire.Parts) : Result (Slice Std.U8) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self
  ok (alloc.vec.Vec.deref v)

/-- [graupel::hash::sha3]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_reshare_hash.graupel.hash.sha3
  (label : Slice Std.U8) (parts : graupel.wire.Parts) :
  Result (Array Std.U8 64#usize)
  := do
  let sponge ← mldsa.keccak.Xof.sha3_512
  let sponge1 ← mldsa.keccak.Xof.absorb_string sponge label
  let s ← graupel.wire.Parts.bytes parts
  let x ← mldsa.keccak.Xof.with sponge1 s
  mldsa.keccak.Xof.digest64 x

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop body 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare_hash.graupel.wire.Parts.part_loop0.body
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
def _root_.graupel_reshare_hash.graupel.wire.Parts.part_loop0
  (bits : Std.U64) (length : Std.U32) : Result Std.U32 := do
  loop
    (fun length1 => graupel.wire.Parts.part_loop0.body bits length1)
    length

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop body 1:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare_hash.graupel.wire.Parts.part_loop1.body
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
def _root_.graupel_reshare_hash.graupel.wire.Parts.part_loop1
  (iter : core.ops.range.Range Std.U32)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) (bits : Std.U64)
  (length : Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z1) => graupel.wire.Parts.part_loop1.body bits length iter1
      z1)
    (iter, z)

/-- [graupel::wire::{graupel::wire::Parts}::part]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_reshare_hash.graupel.wire.Parts.part
  (self : graupel.wire.Parts) (bytes : Slice Std.U8) :
  Result graupel.wire.Parts
  := do
  let i := Slice.len bytes
  let i1 ← lift (UScalar.cast .U64 i)
  let bits ← 8#u64 * i1
  let length ← graupel.wire.Parts.part_loop0 bits 1#u32
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self
  let i2 ← lift (UScalar.cast .U8 length)
  let v1 ← alloc.vec.Vec.push v i2
  let z := deref_mut_back v1
  let z1 ←
    graupel.wire.Parts.part_loop1 { start := 0#u32, «end» := length } z bits
      length
  let (v2, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 bytes
  let z2 := deref_mut_back1 v3
  ok z2

/-- [graupel::wire::{graupel::wire::Parts}::number]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_reshare_hash.graupel.wire.Parts.number
  (self : graupel.wire.Parts) (x : Std.Usize) : Result graupel.wire.Parts := do
  let i ← lift (UScalar.cast .U16 x)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  graupel.wire.Parts.part self s

/-- [graupel::wire::{graupel::wire::Parts}::new]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_reshare_hash.graupel.wire.Parts.new : Result graupel.wire.Parts := do
  let v := alloc.vec.Vec.with_capacity Std.U8 512#usize
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  ok z

/-- [graupel::hash::committee]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_reshare_hash.graupel.hash.committee_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (input : graupel.wire.Parts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × graupel.wire.Parts)
    graupel.wire.Parts)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some k =>
    let v ← Slice.index_usize keys k
    let s := alloc.vec.Vec.deref v
    let input1 ← graupel.wire.Parts.part input s
    ok (cont (iter1, input1))

/-- [graupel::hash::committee]: loop 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_reshare_hash.graupel.hash.committee_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (input : graupel.wire.Parts) :
  Result graupel.wire.Parts
  := do
  loop
    (fun (iter1, input1) => graupel.hash.committee_loop.body keys iter1 input1)
    (iter, input)

/-- [graupel::hash::committee]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_reshare_hash.graupel.hash.committee
  (threshold : Std.U8) (order : Std.U64) (keys : Slice (alloc.vec.Vec Std.U8))
  :
  Result (Array Std.U8 64#usize)
  := do
  let input ← graupel.wire.Parts.new
  let i ← lift (UScalar.cast .Usize threshold)
  let input1 ← graupel.wire.Parts.number input i
  let i1 := Slice.len keys
  let input2 ← graupel.wire.Parts.number input1 i1
  let a ← lift (core.num.U64.to_le_bytes order)
  let s ← lift (Array.to_slice a)
  let input3 ← graupel.wire.Parts.part input2 s
  let i2 := Slice.len keys
  let input4 ←
    graupel.hash.committee_loop { start := 0#usize, «end» := i2 } keys input3
  graupel.hash.sha3 graupel.hash.label.COMMITTEE input4

/-- [graupel::wire::{graupel::wire::Parts}::with]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_reshare_hash.graupel.wire.Parts.with
  (self : graupel.wire.Parts) (bytes : Slice Std.U8) :
  Result graupel.wire.Parts
  := do
  graupel.wire.Parts.part self bytes

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_reshare_hash.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [graupel_reshare::hash::label::RESHARE_TASK]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.RESHARE_TASK : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 114#u8,
      101#u8, 115#u8, 104#u8, 97#u8, 114#u8, 101#u8, 45#u8, 116#u8, 97#u8,
      115#u8, 107#u8
      ])

/-- [graupel_reshare::hash::label::RESHARE_ID]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.RESHARE_ID : Slice Std.U8 :=
  Array.to_slice
    (Array.make 18#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 114#u8,
      101#u8, 115#u8, 104#u8, 97#u8, 114#u8, 101#u8, 45#u8, 105#u8, 100#u8
      ])

/-- [graupel_reshare::hash::label::RESHARE_VIEW]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.RESHARE_VIEW : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 114#u8,
      101#u8, 115#u8, 104#u8, 97#u8, 114#u8, 101#u8, 45#u8, 118#u8, 105#u8,
      101#u8, 119#u8
      ])

/-- [graupel_reshare::hash::label::RESHARE_HANDLE]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.RESHARE_HANDLE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 114#u8,
      101#u8, 115#u8, 104#u8, 97#u8, 114#u8, 101#u8, 45#u8, 104#u8, 97#u8,
      110#u8, 100#u8, 108#u8, 101#u8
      ])

/-- [graupel_reshare::hash::label::RESHARE_WEIGHTS]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.RESHARE_WEIGHTS : Slice Std.U8 :=
  Array.to_slice
    (Array.make 23#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 114#u8,
      101#u8, 115#u8, 104#u8, 97#u8, 114#u8, 101#u8, 45#u8, 119#u8, 101#u8,
      105#u8, 103#u8, 104#u8, 116#u8, 115#u8
      ])

/-- [graupel_reshare::hash::label::RESHARE_COIN_KEY]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.RESHARE_COIN_KEY : Slice Std.U8 :=
  Array.to_slice
    (Array.make 16#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 99#u8,
      111#u8, 105#u8, 110#u8, 45#u8, 107#u8, 101#u8, 121#u8
      ])

/-- [graupel_reshare::hash::label::RECORD]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.RECORD : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 114#u8,
      101#u8, 99#u8, 111#u8, 114#u8, 100#u8
      ])

/-- [graupel_reshare::hash::label::STORED]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.STORED : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 115#u8,
      116#u8, 111#u8, 114#u8, 101#u8, 100#u8
      ])

/-- [graupel_reshare::hash::label::RESHARE_DRAW]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.RESHARE_DRAW : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 114#u8,
      101#u8, 115#u8, 104#u8, 97#u8, 114#u8, 101#u8, 45#u8, 100#u8, 114#u8,
      97#u8, 119#u8
      ])

/-- [graupel_reshare::hash::label::PAIR]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.PAIR : Slice Std.U8 :=
  Array.to_slice
    (Array.make 12#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 112#u8,
      97#u8, 105#u8, 114#u8
      ])

/-- [graupel_reshare::hash::label::ECHO]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.ECHO : Slice Std.U8 :=
  Array.to_slice
    (Array.make 12#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 101#u8,
      99#u8, 104#u8, 111#u8
      ])

/-- [graupel_reshare::hash::label::RESHARE_POINT]
    Source: 'graupel/reshare/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_reshare_hash.hash.label.RESHARE_POINT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 21#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 114#u8,
      101#u8, 115#u8, 104#u8, 97#u8, 114#u8, 101#u8, 45#u8, 112#u8, 111#u8,
      105#u8, 110#u8, 116#u8
      ])

/-- [graupel_reshare::hash::sha3]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.sha3
  (label : Slice Std.U8) (parts : graupel.wire.Parts) :
  Result (Array Std.U8 64#usize)
  := do
  let sponge ← mldsa.keccak.Xof.sha3_512
  let sponge1 ← mldsa.keccak.Xof.absorb_string sponge label
  let s ← graupel.wire.Parts.bytes parts
  let x ← mldsa.keccak.Xof.with sponge1 s
  mldsa.keccak.Xof.digest64 x

/-- [graupel_reshare::hash::cshake]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.cshake
  (label : Slice Std.U8) (parts : graupel.wire.Parts) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let s ← graupel.wire.Parts.bytes parts
  let x1 ← mldsa.keccak.Xof.with x s
  mldsa.keccak.Xof.finish x1

/-- [graupel_reshare::hash::kmac]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.kmac
  (key : Slice Std.U8) (label : Slice Std.U8) (parts : graupel.wire.Parts) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.kmac256 key label
  let s ← graupel.wire.Parts.bytes parts
  let x1 ← mldsa.keccak.Xof.with x s
  mldsa.keccak.Xof.finish_kmac_xof x1

/-- [graupel_reshare::hash::bytes]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.bytes
  (N : Std.Usize) (stream : mldsa.keccak.Stream) :
  Result (Array Std.U8 N)
  := do
  let out := Array.repeat N 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s1) ← mldsa.keccak.Stream.squeeze stream s
  ok (to_slice_mut_back s1)

/-- [graupel_reshare::hash::number]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.number (x : Std.Usize) : Result (Array Std.U8 2#usize) := do
  let i ← lift (UScalar.cast .U16 x)
  ok (core.num.U16.to_le_bytes i)

/-- [graupel_reshare::hash::committee]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.committee
  (threshold : Std.U8) (order : Std.U64) (keys : Slice (alloc.vec.Vec Std.U8))
  :
  Result (Array Std.U8 64#usize)
  := do
  graupel.hash.committee threshold order keys

/-- [graupel_reshare::hash::reshare_task]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.reshare_task
  (bytes : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let p ← graupel.wire.Parts.new
  let p1 ← graupel.wire.Parts.with p bytes
  hash.sha3 hash.label.RESHARE_TASK p1

/-- [graupel_reshare::hash::reshare_id]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.reshare_id
  (task : Array Std.U8 64#usize) (signers : Slice Std.U8)
  (nonces : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice task)
  let p1 ← graupel.wire.Parts.with p s
  let p2 ← graupel.wire.Parts.with p1 signers
  let p3 ← graupel.wire.Parts.with p2 nonces
  hash.sha3 hash.label.RESHARE_ID p3

/-- [graupel_reshare::hash::reshare_view]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.reshare_view
  (id : Array Std.U8 64#usize) (fresh : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice id)
  let p1 ← graupel.wire.Parts.with p s
  let p2 ← graupel.wire.Parts.with p1 fresh
  hash.sha3 hash.label.RESHARE_VIEW p2

/-- [graupel_reshare::hash::reshare_handle]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.reshare_handle
  (view : Array Std.U8 64#usize) (lists : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice view)
  let p1 ← graupel.wire.Parts.with p s
  let p2 ← graupel.wire.Parts.with p1 lists
  hash.sha3 hash.label.RESHARE_HANDLE p2

/-- [graupel_reshare::hash::reshare_weights]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.reshare_weights
  (id : Array Std.U8 64#usize) (fresh : Slice Std.U8) (length : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 length
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice id)
  let p1 ← graupel.wire.Parts.with p s
  let p2 ← graupel.wire.Parts.with p1 fresh
  let s1 ← hash.cshake hash.label.RESHARE_WEIGHTS p2
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (_, s3) ← mldsa.keccak.Stream.squeeze s1 s2
  ok (deref_mut_back s3)

/-- [graupel_reshare::hash::stored_pair_key]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.stored_pair_key
  (run_key : Slice Std.U8) (id : Array Std.U8 64#usize) (low : Std.Usize)
  (high : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice id)
  let p1 ← graupel.wire.Parts.with p s
  let a ← hash.number low
  let s1 ← lift (Array.to_slice a)
  let p2 ← graupel.wire.Parts.with p1 s1
  let a1 ← hash.number high
  let s2 ← lift (Array.to_slice a1)
  let p3 ← graupel.wire.Parts.with p2 s2
  let s3 ← hash.kmac run_key hash.label.STORED p3
  hash.bytes 32#usize s3

/-- [graupel_reshare::hash::record]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.record
  (share : Slice Std.U8) (pair_keys : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let sponge ← mldsa.keccak.Xof.sha3_512
  let sponge1 ← mldsa.keccak.Xof.absorb_string sponge hash.label.RECORD
  let sponge2 ← mldsa.keccak.Xof.absorb_string sponge1 share
  let sponge3 ← mldsa.keccak.Xof.absorb_string sponge2 pair_keys
  mldsa.keccak.Xof.digest64 sponge3

/-- [graupel_reshare::hash::reshare_coin_key]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.reshare_coin_key
  (lasting : Slice Std.U8) (handle : Array Std.U8 64#usize)
  (record : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let a := Array.repeat 32#usize 0#u8
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice handle)
  let p1 ← graupel.wire.Parts.with p s
  let s1 ← lift (Array.to_slice record)
  let p2 ← graupel.wire.Parts.with p1 s1
  let s2 ← hash.kmac lasting hash.label.RESHARE_COIN_KEY p2
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (_, s4) ← mldsa.keccak.Stream.squeeze s2 s3
  let a2 := index_mut_back s4
  ok (deref_mut_back a2)

/-- [graupel_reshare::hash::reshare_draw]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.reshare_draw
  (lasting : Slice Std.U8) (number_in_run : Std.Usize) (fresh : Slice Std.U8)
  (purpose : Slice Std.U8) (n : Std.Usize) (view : Array Std.U8 64#usize)
  (length : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let p ← graupel.wire.Parts.new
  let a ← hash.number number_in_run
  let s ← lift (Array.to_slice a)
  let p1 ← graupel.wire.Parts.with p s
  let p2 ← graupel.wire.Parts.with p1 fresh
  let p3 ← graupel.wire.Parts.with p2 purpose
  let a1 ← hash.number n
  let s1 ← lift (Array.to_slice a1)
  let p4 ← graupel.wire.Parts.with p3 s1
  let s2 ← lift (Array.to_slice view)
  let input ← graupel.wire.Parts.with p4 s2
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 length
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let s3 ← hash.kmac lasting hash.label.RESHARE_DRAW input
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (_, s5) ← mldsa.keccak.Stream.squeeze s3 s4
  let v2 := deref_mut_back1 s5
  ok (deref_mut_back v2)

/-- [graupel_reshare::hash::pair_key_part]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.pair_key_part
  (secret : Slice Std.U8) (a : Std.Usize) (b : Std.Usize)
  (task : Array Std.U8 64#usize) (low : Slice Std.U8) (high : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let p ← graupel.wire.Parts.new
  let a1 ← hash.number a
  let s ← lift (Array.to_slice a1)
  let p1 ← graupel.wire.Parts.with p s
  let a2 ← hash.number b
  let s1 ← lift (Array.to_slice a2)
  let p2 ← graupel.wire.Parts.with p1 s1
  let s2 ← lift (Array.to_slice task)
  let p3 ← graupel.wire.Parts.with p2 s2
  let p4 ← graupel.wire.Parts.with p3 low
  let p5 ← graupel.wire.Parts.with p4 high
  let s3 ← hash.kmac secret hash.label.PAIR p5
  hash.bytes 32#usize s3

/-- [graupel_reshare::hash::echo]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.echo
  (pair_key : Slice Std.U8) (id : Array Std.U8 64#usize) (low : Std.Usize)
  (high : Std.Usize) («name» : Slice Std.U8) («from» : Std.Usize)
  (view : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice id)
  let p1 ← graupel.wire.Parts.with p s
  let a ← hash.number low
  let s1 ← lift (Array.to_slice a)
  let p2 ← graupel.wire.Parts.with p1 s1
  let a1 ← hash.number high
  let s2 ← lift (Array.to_slice a1)
  let p3 ← graupel.wire.Parts.with p2 s2
  let p4 ← graupel.wire.Parts.with p3 «name»
  let a2 ← hash.number «from»
  let s3 ← lift (Array.to_slice a2)
  let p5 ← graupel.wire.Parts.with p4 s3
  let s4 ← lift (Array.to_slice view)
  let p6 ← graupel.wire.Parts.with p5 s4
  let s5 ← hash.kmac pair_key hash.label.ECHO p6
  hash.bytes 32#usize s5

/-- [graupel_reshare::hash::reshare_point]:
    Source: 'graupel/reshare/src/hash.rs' -/
def _root_.graupel_reshare_hash.hash.reshare_point
  (pair_key : Slice Std.U8) (id : Array Std.U8 64#usize) (low : Std.Usize)
  (high : Std.Usize) («name» : Slice Std.U8) (prime_index : Std.Usize)
  (count : Std.Usize) (prime : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice id)
  let p1 ← graupel.wire.Parts.with p s
  let a ← hash.number low
  let s1 ← lift (Array.to_slice a)
  let p2 ← graupel.wire.Parts.with p1 s1
  let a1 ← hash.number high
  let s2 ← lift (Array.to_slice a1)
  let p3 ← graupel.wire.Parts.with p2 s2
  let p4 ← graupel.wire.Parts.with p3 «name»
  let a2 ← hash.number prime_index
  let s3 ← lift (Array.to_slice a2)
  let input ← graupel.wire.Parts.with p4 s3
  let s4 ← hash.kmac pair_key hash.label.RESHARE_POINT input
  graupel.hash.below s4 count prime

end graupel_reshare_hash
