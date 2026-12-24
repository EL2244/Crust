-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygenHash.Types
import Rust.GraupelKeygenHash.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen_hash

variable [X : Ext]

/-- [graupel::hash::label::UNIFORM_HALF]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen_hash.graupel.hash.label.UNIFORM_HALF : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 117#u8,
      110#u8, 105#u8, 102#u8, 111#u8, 114#u8, 109#u8, 45#u8, 104#u8, 97#u8,
      108#u8, 102#u8
      ])

/-- [graupel::hash::TRIES]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen_hash.graupel.hash.TRIES : Std.Usize := 256#usize

/-- [graupel::hash::one_below]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen_hash.graupel.hash.one_below_loop.body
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
def _root_.graupel_keygen_hash.graupel.hash.one_below_loop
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
def _root_.graupel_keygen_hash.graupel.hash.one_below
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
def _root_.graupel_keygen_hash.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_keygen_hash.U64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_keygen_hash.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- [graupel::hash::below]: loop body 0:
    Source: 'graupel/core/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen_hash.graupel.hash.below_loop.body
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
def _root_.graupel_keygen_hash.graupel.hash.below_loop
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
def _root_.graupel_keygen_hash.graupel.hash.below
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
def _root_.graupel_keygen_hash.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- [graupel::wire::{graupel::wire::Parts}::bytes]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_keygen_hash.graupel.wire.Parts.bytes
  (self : graupel.wire.Parts) : Result (Slice Std.U8) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self
  ok (alloc.vec.Vec.deref v)

/-- [graupel::hash::cshake]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_keygen_hash.graupel.hash.cshake
  (label : Slice Std.U8) (parts : graupel.wire.Parts) :
  Result mldsa.keccak.Stream
  := do
  let x ← mldsa.keccak.Xof.labelled label
  let s ← graupel.wire.Parts.bytes parts
  let x1 ← mldsa.keccak.Xof.with x s
  mldsa.keccak.Xof.finish x1

/-- [graupel::hash::number]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_keygen_hash.graupel.hash.number (x : Std.Usize) : Result (Array Std.U8 2#usize) := do
  let i ← lift (UScalar.cast .U16 x)
  ok (core.num.U16.to_le_bytes i)

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop body 0:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen_hash.graupel.wire.Parts.part_loop0.body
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
def _root_.graupel_keygen_hash.graupel.wire.Parts.part_loop0
  (bits : Std.U64) (length : Std.U32) : Result Std.U32 := do
  loop
    (fun length1 => graupel.wire.Parts.part_loop0.body bits length1)
    length

/-- [graupel::wire::{graupel::wire::Parts}::part]: loop body 1:
    Source: 'graupel/core/src/wire.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen_hash.graupel.wire.Parts.part_loop1.body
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
def _root_.graupel_keygen_hash.graupel.wire.Parts.part_loop1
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
def _root_.graupel_keygen_hash.graupel.wire.Parts.part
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

/-- [graupel::wire::{graupel::wire::Parts}::with]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_keygen_hash.graupel.wire.Parts.with
  (self : graupel.wire.Parts) (bytes : Slice Std.U8) :
  Result graupel.wire.Parts
  := do
  graupel.wire.Parts.part self bytes

/-- [graupel::wire::{graupel::wire::Parts}::new]:
    Source: 'graupel/core/src/wire.rs' -/
def _root_.graupel_keygen_hash.graupel.wire.Parts.new : Result graupel.wire.Parts := do
  let v := alloc.vec.Vec.with_capacity Std.U8 512#usize
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  ok z

/-- [graupel::hash::uniform_half]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel_keygen_hash.graupel.hash.uniform_half
  (seed : Slice Std.U8) (kind : Slice Std.U8) (number_of_row : Std.Usize)
  (prime : Std.U64) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let p ← graupel.wire.Parts.new
  let p1 ← graupel.wire.Parts.with p seed
  let p2 ← graupel.wire.Parts.with p1 kind
  let a ← graupel.hash.number number_of_row
  let s ← lift (Array.to_slice a)
  let p3 ← graupel.wire.Parts.with p2 s
  let i ← lift (UScalar.cast .U32 prime)
  let a1 ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a1)
  let input ← graupel.wire.Parts.with p3 s1
  let s2 ← graupel.hash.cshake graupel.hash.label.UNIFORM_HALF input
  graupel.hash.below s2 count prime

/-- [graupel::sharing::draw_limb]: loop body 1:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0.body
  (p : Std.U64) (stream : mldsa.keccak.Stream) (x : Std.U64) :
  Result (ControlFlow (mldsa.keccak.Stream × Std.U64) (mldsa.keccak.Stream ×
    Std.U64))
  := do
  let b ← ct.open core.core.marker.CopyBool (x >= p)
  if b
  then
    let word := Array.repeat 4#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let word1 := to_slice_mut_back s1
    let i ← lift (core.num.U32.from_le_bytes word1)
    let i1 ← lift (i &&& 268435455#u32)
    let x1 ← lift (UScalar.cast .U64 i1)
    ok (cont (stream1, x1))
  else ok (done (stream, x))

/-- [graupel::sharing::draw_limb]: loop 1:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel_keygen_hash.graupel.sharing.draw_limb_loop0_loop0
  (p : Std.U64) (stream : mldsa.keccak.Stream) (x : Std.U64) :
  Result (mldsa.keccak.Stream × Std.U64)
  := do
  loop
    (fun (stream1, x1) => graupel.sharing.draw_limb_loop0_loop0.body p stream1
      x1)
    (stream, x)

/-- [graupel::sharing::draw_limb]: loop body 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen_hash.graupel.sharing.draw_limb_loop0.body
  (p : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (stream : mldsa.keccak.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × mldsa.keccak.Stream) ((alloc.vec.Vec Std.U32) ×
    mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, stream))
  | some _ =>
    let (stream1, x) ← graupel.sharing.draw_limb_loop0_loop0 p stream p
    let i ← lift (UScalar.cast .U32 x)
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1, stream1))

/-- [graupel::sharing::draw_limb]: loop 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel_keygen_hash.graupel.sharing.draw_limb_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (p : Std.U64) (stream : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.U32) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, out1, stream1) => graupel.sharing.draw_limb_loop0.body p iter1
      out1 stream1)
    (iter, out, stream)

/-- [graupel::sharing::draw_limb]:
    Source: 'graupel/core/src/sharing.rs' -/
@[reducible]
def _root_.graupel_keygen_hash.graupel.sharing.draw_limb
  (out : alloc.vec.Vec Std.U32) (count : Std.Usize) (p : Std.U64)
  (stream : mldsa.keccak.Stream) :
  Result ((alloc.vec.Vec Std.U32) × mldsa.keccak.Stream)
  := do
  graupel.sharing.draw_limb_loop0 { start := 0#usize, «end» := count } out p
    stream

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_keygen_hash.U32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  coredefaultDefaultInst := core.default.DefaultU32
}

/-- [graupel::sharing::draw]: loop body 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen_hash.graupel.sharing.draw_loop.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stream : mldsa.keccak.Stream)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × mldsa.keccak.Stream))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, stream))
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← Array.index_usize graupel_fhe.opening.PRIMES i
    let (v1, stream1) ← graupel.sharing.draw_limb v count i1 stream
    let out1 := deref_mut_back v1
    ok (cont (iter1, stream1, out1))

/-- [graupel::sharing::draw]: loop 0:
    Source: 'graupel/core/src/sharing.rs' -/
@[rust_loop]
def _root_.graupel_keygen_hash.graupel.sharing.draw_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (stream : mldsa.keccak.Stream)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × mldsa.keccak.Stream)
  := do
  loop
    (fun (iter1, stream1, out1) => graupel.sharing.draw_loop.body count iter1
      stream1 out1)
    (iter, stream, out)

/-- [graupel::sharing::draw]:
    Source: 'graupel/core/src/sharing.rs' -/
def _root_.graupel_keygen_hash.graupel.sharing.draw
  (count : Std.Usize) (stream : mldsa.keccak.Stream) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × mldsa.keccak.Stream)
  := do
  let i ← graupel_fhe.opening.LIMBS * count
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  graupel.sharing.draw_loop
    { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } count stream out

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_keygen_hash.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [graupel_keygen::hash::label::PROJECTION]
    Source: 'graupel/keygen/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen_hash.hash.label.PROJECTION : Slice Std.U8 :=
  Array.to_slice
    (Array.make 25#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 107#u8,
      101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 47#u8, 112#u8, 114#u8, 111#u8,
      106#u8, 101#u8, 99#u8, 116#u8, 105#u8, 111#u8, 110#u8
      ])

/-- [graupel_keygen::hash::label::CLAIM]
    Source: 'graupel/keygen/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen_hash.hash.label.CLAIM : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 107#u8,
      101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 47#u8, 99#u8, 108#u8, 97#u8,
      105#u8, 109#u8
      ])

/-- [graupel_keygen::hash::label::FORMS]
    Source: 'graupel/keygen/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen_hash.hash.label.FORMS : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 107#u8,
      101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 47#u8, 102#u8, 111#u8, 114#u8,
      109#u8, 115#u8
      ])

/-- [graupel_keygen::hash::label::PAIR]
    Source: 'graupel/keygen/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen_hash.hash.label.PAIR : Slice Std.U8 :=
  Array.to_slice
    (Array.make 19#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 107#u8,
      101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 47#u8, 112#u8, 97#u8, 105#u8,
      114#u8
      ])

/-- [graupel_keygen::hash::number]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.number (x : Std.Usize) : Result (Array Std.U8 2#usize) := do
  let i ← lift (UScalar.cast .U16 x)
  ok (core.num.U16.to_le_bytes i)

/-- [graupel_keygen::hash::coin_stream]: loop body 0:
    Source: 'graupel/keygen/src/hash.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen_hash.hash.coin_stream_loop.body
  (coin : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some k =>
    let f ← Slice.index_usize coin k
    let i ← moulin_core.field.Fp.value f
    let a ← lift (core.num.U64.to_le_bytes i)
    let s ← lift (Array.to_slice a)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [graupel_keygen::hash::coin_stream]: loop 0:
    Source: 'graupel/keygen/src/hash.rs' -/
@[rust_loop]
def _root_.graupel_keygen_hash.hash.coin_stream_loop
  (iter : core.ops.range.Range Std.Usize) (coin : Slice moulin_core.field.Fp)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => hash.coin_stream_loop.body coin iter1 bytes1)
    (iter, bytes)

/-- [graupel_keygen::hash::coin_stream]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.coin_stream
  (label : Slice Std.U8) (sid : Array Std.U8 64#usize)
  (coin : Slice moulin_core.field.Fp) (n : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  let i := Slice.len coin
  let i1 ← 8#usize * i
  let bytes := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len coin
  let bytes1 ←
    hash.coin_stream_loop { start := 0#usize, «end» := i2 } coin bytes
  let x ← mldsa.keccak.Xof.labelled label
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice sid)
  let p1 ← graupel.wire.Parts.with p s
  let s1 := alloc.vec.Vec.deref bytes1
  let p2 ← graupel.wire.Parts.with p1 s1
  let a ← hash.number n
  let s2 ← lift (Array.to_slice a)
  let p3 ← graupel.wire.Parts.with p2 s2
  let s3 ← graupel.wire.Parts.bytes p3
  let x1 ← mldsa.keccak.Xof.with x s3
  mldsa.keccak.Xof.finish x1

/-- [graupel_keygen::hash::pair_key_part]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.pair_key_part
  (secret : Slice Std.U8) (a : Std.Usize) (b : Std.Usize)
  (committee : Array Std.U8 64#usize) (low : Slice Std.U8)
  (high : Slice Std.U8) :
  Result mldsa.keccak.Stream
  := do
  let p ← graupel.wire.Parts.new
  let a1 ← hash.number a
  let s ← lift (Array.to_slice a1)
  let p1 ← graupel.wire.Parts.with p s
  let a2 ← hash.number b
  let s1 ← lift (Array.to_slice a2)
  let p2 ← graupel.wire.Parts.with p1 s1
  let s2 ← lift (Array.to_slice committee)
  let p3 ← graupel.wire.Parts.with p2 s2
  let p4 ← graupel.wire.Parts.with p3 low
  let parts ← graupel.wire.Parts.with p4 high
  let x ← mldsa.keccak.Xof.kmac256 secret hash.label.PAIR
  let s3 ← graupel.wire.Parts.bytes parts
  let x1 ← mldsa.keccak.Xof.with x s3
  mldsa.keccak.Xof.finish_kmac_xof x1

/-- [graupel_keygen::hash::dealt]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.dealt
  (label : Slice Std.U8) (key : Slice Std.U8) (sid : Array Std.U8 64#usize)
  («from» : Std.Usize) («to» : Std.Usize) (digest : Array Std.U8 64#usize) :
  Result mldsa.keccak.Stream
  := do
  let p ← graupel.wire.Parts.new
  let s ← lift (Array.to_slice sid)
  let p1 ← graupel.wire.Parts.with p s
  let a ← hash.number «from»
  let s1 ← lift (Array.to_slice a)
  let p2 ← graupel.wire.Parts.with p1 s1
  let a1 ← hash.number «to»
  let s2 ← lift (Array.to_slice a1)
  let p3 ← graupel.wire.Parts.with p2 s2
  let s3 ← lift (Array.to_slice digest)
  let parts ← graupel.wire.Parts.with p3 s3
  let x ← mldsa.keccak.Xof.kmac256 key label
  let s4 ← graupel.wire.Parts.bytes parts
  let x1 ← mldsa.keccak.Xof.with x s4
  mldsa.keccak.Xof.finish_kmac_xof x1

/-- [graupel_keygen::hash::projection_row]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.projection_row
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp)
  (k : Std.Usize) (bytes : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let row ← alloc.vec.from_elem core.clone.CloneU8 0#u8 bytes
  let s ← hash.coin_stream hash.label.PROJECTION sid coin k
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  ok (deref_mut_back s2)

/-- [graupel_keygen::hash::claim_weights]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.claim_weights
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp)
  (c : Std.Usize) (count : Std.Usize) (p : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let s ← hash.coin_stream hash.label.CLAIM sid coin c
  graupel.hash.below s count p

/-- [graupel_keygen::hash::form_weights]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.form_weights
  (sid : Array Std.U8 64#usize) (coin : Slice moulin_core.field.Fp)
  (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let s ← hash.coin_stream hash.label.FORMS sid coin 0#usize
  let i ← moulin_core.field.P
  graupel.hash.below s count i

/-- [graupel_keygen::hash::pair_key_half]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.pair_key_half
  (secret : Slice Std.U8) (a : Std.Usize) (b : Std.Usize)
  (committee : Array Std.U8 64#usize) (low : Slice Std.U8)
  (high : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  let a1 := Array.repeat 32#usize 0#u8
  let half ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let s ← hash.pair_key_part secret a b committee low high
  let (a2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) half
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
  let a3 := index_mut_back s2
  ok (deref_mut_back a3)

/-- [graupel_keygen::hash::point]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.point
  (label : Slice Std.U8) (key : Slice Std.U8) (sid : Array Std.U8 64#usize)
  («from» : Std.Usize) («to» : Std.Usize) (digest : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let s ← hash.dealt label key sid «from» «to» digest
  let (z, _) ← graupel.sharing.draw count s
  ok z

/-- [graupel_keygen::hash::half]:
    Source: 'graupel/keygen/src/hash.rs' -/
def _root_.graupel_keygen_hash.hash.half
  (seed : Slice Std.U8) (kind : Slice Std.U8) (number : Std.Usize)
  (p : Std.U64) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  graupel.hash.uniform_half seed kind number p count

end graupel_keygen_hash
