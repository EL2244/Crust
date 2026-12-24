-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.Std.Extra.TrailingZeros
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::k::{impl core::clone::Clone for seed_engine::k::K}::clone]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.Insts.CoreCloneClone.clone (self : k.K) : Result k.K := do
  ok self

/-- Trait implementation: [seed_engine::k::{impl core::clone::Clone for seed_engine::k::K}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.CoreCloneClone : core.clone.Clone k.K := {
  clone := k.K.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::k::{impl core::marker::Copy for seed_engine::k::K}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.CoreMarkerCopy : core.marker.Copy k.K := {
  cloneInst := k.K.Insts.CoreCloneClone
}

/-- [seed_engine::k::{impl core::default::Default for seed_engine::k::K}::default]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.Insts.CoreDefaultDefault.default : Result k.K := do
  let a ← core.default.DefaultArray.default 4#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [seed_engine::k::{impl core::default::Default for seed_engine::k::K}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.CoreDefaultDefault : core.default.Default k.K := {
  default := k.K.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::k::{impl core::marker::StructuralPartialEq for seed_engine::k::K}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  k.K := {
}

/-- [seed_engine::k::{impl core::cmp::PartialEq<seed_engine::k::K> for seed_engine::k::K}::eq]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.Insts.CoreCmpPartialEqK.eq
  (self : k.K) (other : k.K) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- Trait implementation: [seed_engine::k::{impl core::cmp::PartialEq<seed_engine::k::K> for seed_engine::k::K}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
impl_def k.K.Insts.CoreCmpPartialEqK : core.cmp.PartialEq k.K k.K := {
  eq := k.K.Insts.CoreCmpPartialEqK.eq
  ne := core.cmp.PartialEq.ne.trait_default k.K.Insts.CoreCmpPartialEqK
}

/-- [seed_engine::k::{impl core::cmp::Eq for seed_engine::k::K}::assert_fields_are_eq]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.Insts.CoreCmpEq.assert_fields_are_eq (self : k.K) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::k::{impl core::cmp::Eq for seed_engine::k::K}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.CoreCmpEq : core.cmp.Eq k.K := {
  partialEqInst := k.K.Insts.CoreCmpPartialEqK
  assert_fields_are_eq := k.K.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::k::{impl core::clone::Clone for seed_engine::k::Wide}::clone]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.Wide.Insts.CoreCloneClone.clone (self : k.Wide) : Result k.Wide := do
  ok self

/-- Trait implementation: [seed_engine::k::{impl core::clone::Clone for seed_engine::k::Wide}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.Wide.Insts.CoreCloneClone : core.clone.Clone k.Wide := {
  clone := k.Wide.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::k::{impl core::marker::Copy for seed_engine::k::Wide}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.Wide.Insts.CoreMarkerCopy : core.marker.Copy k.Wide := {
  cloneInst := k.Wide.Insts.CoreCloneClone
}

/-- [seed_engine::k::{impl core::default::Default for seed_engine::k::Wide}::default]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.Wide.Insts.CoreDefaultDefault.default : Result k.Wide := do
  let a ← core.default.DefaultArray.default 8#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [seed_engine::k::{impl core::default::Default for seed_engine::k::Wide}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.Wide.Insts.CoreDefaultDefault : core.default.Default k.Wide := {
  default := k.Wide.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::k::{impl zeroize::DefaultIsZeroes for seed_engine::k::K}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes k.K := {
  coremarkerCopyInst := k.K.Insts.CoreMarkerCopy
  coredefaultDefaultInst := k.K.Insts.CoreDefaultDefault
}

/-- Trait implementation: [seed_engine::k::{impl zeroize::DefaultIsZeroes for seed_engine::k::Wide}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.Wide.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes k.Wide := {
  coremarkerCopyInst := k.Wide.Insts.CoreMarkerCopy
  coredefaultDefaultInst := k.Wide.Insts.CoreDefaultDefault
}

/-- [seed_engine::k::{impl core::convert::AsRef<[u64; 4usize]> for seed_engine::k::K}::as_ref]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.Insts.CoreConvertAsRefArrayU644.as_ref
  (self : k.K) : Result (Array Std.U64 4#usize) := do
  ok self

/-- Trait implementation: [seed_engine::k::{impl core::convert::AsRef<[u64; 4usize]> for seed_engine::k::K}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.CoreConvertAsRefArrayU644 : core.convert.AsRef k.K (Array Std.U64
  4#usize) := {
  as_ref := k.K.Insts.CoreConvertAsRefArrayU644.as_ref
}

/-- [seed_engine::k::{impl core::convert::AsMut<[u64; 4usize]> for seed_engine::k::K}::as_mut]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.Insts.CoreConvertAsMutArrayU644.as_mut
  (self : k.K) :
  Result ((Array Std.U64 4#usize) × (Array Std.U64 4#usize → k.K))
  := do
  let back := fun a => a
  ok (self, back)

/-- Trait implementation: [seed_engine::k::{impl core::convert::AsMut<[u64; 4usize]> for seed_engine::k::K}]
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.Insts.CoreConvertAsMutArrayU644 : core.convert.AsMut k.K (Array Std.U64
  4#usize) := {
  as_mut := k.K.Insts.CoreConvertAsMutArrayU644.as_mut
}

/-- [seed_engine::k::times_into]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.times_into
  (out : Slice k.K) (a : Slice k.K) (b : Slice k.K) : Result (Slice k.K) := do
  clmul.times_into (clmul.Element.Blanket k.K.Insts.CoreConvertAsRefArrayU644
    k.K.Insts.CoreConvertAsMutArrayU644) out a b

/-- [seed_engine::k::times_each]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.times_each (out : Slice k.K) (b : Slice k.K) : Result (Slice k.K) := do
  clmul.times_each (clmul.Element.Blanket k.K.Insts.CoreConvertAsRefArrayU644
    k.K.Insts.CoreConvertAsMutArrayU644) out b

/-- [seed_engine::k::square_into]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.square_into (out : Slice k.K) (a : Slice k.K) : Result (Slice k.K) := do
  clmul.square_into (clmul.Element.Blanket k.K.Insts.CoreConvertAsRefArrayU644
    k.K.Insts.CoreConvertAsMutArrayU644) out a

/-- [seed_engine::k::scale_add]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.scale_add
  (out : Slice k.K) (d : Slice k.K) (s : k.K) : Result (Slice k.K) := do
  clmul.scale_add (clmul.Element.Blanket k.K.Insts.CoreConvertAsRefArrayU644
    k.K.Insts.CoreConvertAsMutArrayU644) out d s

/-- [seed_engine::k::ROOTS]
    Source: 'seed-engine/src/k.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.k.ROOTS : Array k.K 3#usize :=
  Array.make 3#usize [
    Array.make 4#usize [ 4295033140#u64, 1#u64, 1#u64, 0#u64 ],
    Array.make 4#usize [
      13615767099077934594#u64, 16509767166769775666#u64,
      17355192366725112763#u64, 17376248881838693815#u64
      ],
    Array.make 4#usize [
      7130861840827315158#u64, 10392374264518453188#u64,
      15770901345187791748#u64, 12098526349601314191#u64
      ]
    ]

/-- [seed_engine::k::{seed_engine::k::Wide}::add_product]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.Wide.add_product_loop.body
  (p : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (self : k.Wide) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.Wide) k.Wide)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← Array.index_usize self i
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update self i i3
    ok (cont (iter1, a))

/-- [seed_engine::k::{seed_engine::k::Wide}::add_product]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.Wide.add_product_loop
  (iter : core.ops.range.Range Std.Usize) (self : k.Wide)
  (p : Array Std.U64 8#usize) :
  Result k.Wide
  := do
  loop
    (fun (iter1, self1) => k.Wide.add_product_loop.body p iter1 self1)
    (iter, self)

/-- [seed_engine::k::{seed_engine::k::Wide}::add_product]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.Wide.add_product
  (self : k.Wide) (a : k.K) (b : k.K) : Result k.Wide := do
  let p ← clmul.product a b
  k.Wide.add_product_loop { start := 0#usize, «end» := 8#usize } self p

/-- [seed_engine::k::{seed_engine::k::Wide}::add_dot]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.Wide.add_dot_loop.body
  (p : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (self : k.Wide) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.Wide) k.Wide)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← Array.index_usize self i
    let i3 ← lift (i2 ^^^ i1)
    let a ← Array.update self i i3
    ok (cont (iter1, a))

/-- [seed_engine::k::{seed_engine::k::Wide}::add_dot]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.Wide.add_dot_loop
  (iter : core.ops.range.Range Std.Usize) (self : k.Wide)
  (p : Array Std.U64 8#usize) :
  Result k.Wide
  := do
  loop
    (fun (iter1, self1) => k.Wide.add_dot_loop.body p iter1 self1)
    (iter, self)

/-- [seed_engine::k::{seed_engine::k::Wide}::add_dot]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.Wide.add_dot
  (self : k.Wide) (a : Slice k.K) (b : Slice k.K) : Result k.Wide := do
  let p ← clmul.dot k.K.Insts.CoreConvertAsRefArrayU644 a b
  k.Wide.add_dot_loop { start := 0#usize, «end» := 8#usize } self p

/-- [seed_engine::k::{seed_engine::k::Wide}::reduce]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.Wide.reduce (self : k.Wide) : Result k.K := do
  let a ← clmul.reduce self
  ok a

/-- [seed_engine::k::{seed_engine::k::K}::ZERO]
    Source: 'seed-engine/src/k.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.k.K.ZERO : k.K := let a := Array.repeat 4#usize 0#u64
                                         a

/-- [seed_engine::k::{seed_engine::k::K}::ONE]
    Source: 'seed-engine/src/k.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.k.K.ONE : k.K := Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ]

/-- [seed_engine::k::{seed_engine::k::K}::GENERATOR]
    Source: 'seed-engine/src/k.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.k.K.GENERATOR : k.K := Array.make 4#usize [ 2#u64, 0#u64, 0#u64, 0#u64 ]

/-- [seed_engine::k::{seed_engine::k::K}::plus]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.plus (self : k.K) (b : k.K) : Result k.K := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize b 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize self 1#usize
  let i4 ← Array.index_usize b 1#usize
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← Array.index_usize self 2#usize
  let i7 ← Array.index_usize b 2#usize
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← Array.index_usize self 3#usize
  let i10 ← Array.index_usize b 3#usize
  let i11 ← lift (i9 ^^^ i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [seed_engine::k::{seed_engine::k::K}::times]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.times (self : k.K) (b : k.K) : Result k.K := do
  let a ← clmul.times self b
  ok a

/-- [seed_engine::k::{seed_engine::k::K}::square]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.square (self : k.K) : Result k.K := do
  let a ← clmul.square self
  ok a

/-- [seed_engine::k::{seed_engine::k::K}::dot]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.dot (a : Slice k.K) (b : Slice k.K) : Result k.K := do
  let a1 ← clmul.inner k.K.Insts.CoreConvertAsRefArrayU644 a b
  ok a1

/-- [seed_engine::k::{seed_engine::k::K}::power]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.power_loop.body
  (self : k.K) (e : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ← k.K.square out
    let i1 ← i / 64#usize
    let i2 ← 3#usize - i1
    let i3 ← Array.index_usize e i2
    let i4 ← i % 64#usize
    let i5 ← 63#usize - i4
    let i6 ← i3 >>> i5
    let i7 ← lift (i6 &&& 1#u64)
    if i7 = 1#u64
    then let out2 ← k.K.times out1 self
         ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [seed_engine::k::{seed_engine::k::K}::power]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.power_loop
  (iter : core.ops.range.Range Std.Usize) (self : k.K)
  (e : Array Std.U64 4#usize) (out : k.K) :
  Result k.K
  := do
  loop
    (fun (iter1, out1) => k.K.power_loop.body self e iter1 out1)
    (iter, out)

/-- [seed_engine::k::{seed_engine::k::K}::power]:
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.power (self : k.K) (e : Array Std.U64 4#usize) : Result k.K := do
  k.K.power_loop { start := 0#usize, «end» := 256#usize } self e k.K.ONE

/-- [seed_engine::k::{seed_engine::k::K}::squares]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.squares_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ => let out1 ← k.K.square out
              ok (cont (iter1, out1))

/-- [seed_engine::k::{seed_engine::k::K}::squares]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.squares_loop
  (iter : core.ops.range.Range Std.Usize) (out : k.K) : Result k.K := do
  loop
    (fun (iter1, out1) => k.K.squares_loop.body iter1 out1)
    (iter, out)

/-- [seed_engine::k::{seed_engine::k::K}::squares]:
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.squares (self : k.K) (n : Std.Usize) : Result k.K := do
  k.K.squares_loop { start := 0#usize, «end» := n } self

/-- [seed_engine::k::{seed_engine::k::K}::inverse]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.inverse_loop.body
  (self : k.K) (iter : core.ops.range.Range Std.I32) (out : k.K)
  (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × k.K × Std.Usize) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some _ =>
    let k1 ← k.K.squares out n
    let k2 ← k.K.times k1 out
    let k3 ← k.K.square k2
    let out1 ← k.K.times k3 self
    let i ← 2#usize * n
    let n1 ← i + 1#usize
    ok (cont (iter1, out1, n1))

/-- [seed_engine::k::{seed_engine::k::K}::inverse]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.inverse_loop
  (iter : core.ops.range.Range Std.I32) (self : k.K) (out : k.K)
  (n : Std.Usize) :
  Result k.K
  := do
  loop
    (fun (iter1, out1, n1) => k.K.inverse_loop.body self iter1 out1 n1)
    (iter, out, n)

/-- [seed_engine::k::{seed_engine::k::K}::inverse]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.inverse (self : k.K) : Result k.K := do
  let out ←
    k.K.inverse_loop { start := 0#i32, «end» := 7#i32 } self self 1#usize
  k.K.square out

/-- [seed_engine::k::{seed_engine::k::K}::decode]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.decode_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let word := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut word)
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let word1 := to_slice_mut_back s2
    let i4 ← lift (core.num.U64.from_le_bytes word1)
    let a ← Array.update out i i4
    ok (cont (iter1, a))

/-- [seed_engine::k::{seed_engine::k::K}::decode]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.decode_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => k.K.decode_loop.body b iter1 out1)
    (iter, out)

/-- [seed_engine::k::{seed_engine::k::K}::decode]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.decode (b : Slice Std.U8) : Result k.K := do
  let out := Array.repeat 4#usize 0#u64
  let out1 ← k.K.decode_loop { start := 0#usize, «end» := 4#usize } b out
  ok out1

/-- [seed_engine::k::{seed_engine::k::K}::encode]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.encode_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, self, out1))

/-- [seed_engine::k::{seed_engine::k::K}::encode]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.encode_loop
  (iter : core.ops.range.Range Std.Usize) (self : k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, self1, out1) => k.K.encode_loop.body iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::k::{seed_engine::k::K}::encode]:
    Source: 'seed-engine/src/k.rs' -/
@[reducible]
def _root_.seed_engine.k.K.encode
  (self : k.K) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  k.K.encode_loop { start := 0#usize, «end» := 4#usize } self out

/-- [seed_engine::k::{seed_engine::k::K}::draw]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.draw
  (s : mldsa.keccak.Stream) : Result (k.K × mldsa.keccak.Stream) := do
  let b := Array.repeat 32#usize 0#u8
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let b1 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice b1)
  let k1 ← k.K.decode s4
  ok (k1, s2)

/-- [seed_engine::k::{seed_engine::k::K}::node]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.node (m : Std.Usize) : Result k.K := do
  let i ← lift (UScalar.cast .U64 m)
  ok (Array.make 4#usize [ i, 0#u64, 0#u64, 0#u64 ])

/-- [seed_engine::k::{seed_engine::k::K}::is_node]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.is_node (self : k.K) : Result Bool := do
  let i ← Array.index_usize self 0#usize
  if i < 15#u64
  then
    let i1 ← Array.index_usize self 1#usize
    let i2 ← Array.index_usize self 2#usize
    let i3 ← lift (i1 ||| i2)
    let i4 ← Array.index_usize self 3#usize
    let i5 ← lift (i3 ||| i4)
    ok (i5 = 0#u64)
  else ok false

/-- [seed_engine::k::{seed_engine::k::K}::powers]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.powers_loop.body
  (z : k.K) (iter : core.ops.range.Range Std.Usize) (out : Array k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize))
    (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c - 1#usize
    let k1 ← Array.index_usize out i
    let k2 ← k.K.times k1 z
    let a ← Array.update out c k2
    ok (cont (iter1, a))

/-- [seed_engine::k::{seed_engine::k::K}::powers]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.powers_loop
  (iter : core.ops.range.Range Std.Usize) (out : Array k.K 8#usize) (z : k.K) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, out1) => k.K.powers_loop.body z iter1 out1)
    (iter, out)

/-- [seed_engine::k::{seed_engine::k::K}::powers]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.powers (e : small.Small) : Result (Array k.K 8#usize) := do
  let out := Array.repeat 8#usize k.K.ZERO
  let i ← core.num.Usize.trailing_zeros e.m
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 - 1#usize
  let z ← Array.index_usize k.ROOTS i2
  let a ← Array.update out 0#usize k.K.ONE
  k.K.powers_loop { start := 1#usize, «end» := e.m } a z

/-- [seed_engine::k::{seed_engine::k::K}::embed]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.embed_loop.body
  (a : Std.U8) (z : Array k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × k.K) k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← a >>> c
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let k1 ← Array.index_usize z c
      let out1 ← k.K.plus out k1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::k::{seed_engine::k::K}::embed]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.embed_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U8) (out : k.K)
  (z : Array k.K 8#usize) :
  Result k.K
  := do
  loop
    (fun (iter1, out1) => k.K.embed_loop.body a z iter1 out1)
    (iter, out)

/-- [seed_engine::k::{seed_engine::k::K}::embed]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.embed (e : small.Small) (a : Std.U8) : Result k.K := do
  let z ← k.K.powers e
  k.K.embed_loop { start := 0#usize, «end» := e.m } a k.K.ZERO z

/-- [seed_engine::k::{seed_engine::k::K}::basis]: loop body 1:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.basis_loop0_loop0.body
  («at» : k.K) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) (below : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec k.K)) ((alloc.vec.Vec k.K) × (alloc.vec.Vec k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, below))
  | some m =>
    if m != i
    then
      let k1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) out i
      let k2 ← k.K.node m
      let k3 ← k.K.plus «at» k2
      let k4 ← k.K.times k1 k3
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) out
          i
      let k5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) below i
      let i1 ← lift (i ^^^ m)
      let k6 ← k.K.node i1
      let k7 ← k.K.times k5 k6
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K)
          below i
      let below1 := index_mut_back1 k7
      let out1 := index_mut_back k4
      ok (cont (iter1, out1, below1))
    else ok (cont (iter1, out, below))

/-- [seed_engine::k::{seed_engine::k::K}::basis]: loop 1:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.basis_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : k.K)
  (out : alloc.vec.Vec k.K) (below : alloc.vec.Vec k.K) (i : Std.Usize) :
  Result ((alloc.vec.Vec k.K) × (alloc.vec.Vec k.K))
  := do
  loop
    (fun (iter1, out1, below1) => k.K.basis_loop0_loop0.body «at» i iter1 out1
      below1)
    (iter, out, below)

/-- [seed_engine::k::{seed_engine::k::K}::basis]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.basis_loop0.body
  (n : Std.Usize) («at» : k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) (below : alloc.vec.Vec k.K)
  (before : alloc.vec.Vec k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K)) ((alloc.vec.Vec k.K) ×
    (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, below, before))
  | some i =>
    let (out1, below1) ←
      k.K.basis_loop0_loop0 { start := 0#usize, «end» := n } «at» out below i
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) before i
    let k2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) below1 i
    let k3 ← k.K.times k1 k2
    let i1 ← i + 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K)
        before i1
    let before1 := index_mut_back k3
    ok (cont (iter1, out1, below1, before1))

/-- [seed_engine::k::{seed_engine::k::K}::basis]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.basis_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) («at» : k.K)
  (out : alloc.vec.Vec k.K) (below : alloc.vec.Vec k.K)
  (before : alloc.vec.Vec k.K) :
  Result ((alloc.vec.Vec k.K) × (alloc.vec.Vec k.K) × (alloc.vec.Vec k.K))
  := do
  loop
    (fun (iter1, out1, below1, before1) => k.K.basis_loop0.body n «at» iter1
      out1 below1 before1)
    (iter, out, below, before)

/-- [seed_engine::k::{seed_engine::k::K}::basis]: loop body 2:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.K.basis_loop1.body
  (n : Std.Usize) (below : alloc.vec.Vec k.K) (before : alloc.vec.Vec k.K)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec k.K)
  (rest : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    k.K) (alloc.vec.Vec k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← n - 1#usize
    let i1 ← i - j
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) out i1
    let k2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) before i1
    let k3 ← k.K.times rest k2
    let k4 ← k.K.times k1 k3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice k.K) out
        i1
    let k5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) below i1
    let rest1 ← k.K.times rest k5
    let out1 := index_mut_back k4
    ok (cont (iter1, out1, rest1))

/-- [seed_engine::k::{seed_engine::k::K}::basis]: loop 2:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.K.basis_loop1
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (out : alloc.vec.Vec k.K) (below : alloc.vec.Vec k.K)
  (before : alloc.vec.Vec k.K) (rest : k.K) :
  Result (alloc.vec.Vec k.K)
  := do
  loop
    (fun (iter1, out1, rest1) => k.K.basis_loop1.body n below before iter1 out1
      rest1)
    (iter, out, rest)

/-- [seed_engine::k::{seed_engine::k::K}::basis]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.K.basis (n : Std.Usize) («at» : k.K) : Result (alloc.vec.Vec k.K) := do
  let out ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ONE n
  let below ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ONE n
  let i ← n + 1#usize
  let before ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k.K.ONE i
  let (out1, below1, before1) ←
    k.K.basis_loop0 { start := 0#usize, «end» := n } n «at» out below before
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) before1 n
  let rest ← k.K.inverse k1
  k.K.basis_loop1 { start := 0#usize, «end» := n } n out1 below1 before1 rest

/-- [seed_engine::k::pack]: loop body 1:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.pack_loop0_loop0.body
  (planes : Slice Std.U64) (w : Std.Usize) («at» : Std.Usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parts : Array k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize))
    (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let i1 ← «at» + i
    if i1 < w
    then
      let i2 ← c * w
      let i3 ← i2 + «at»
      let i4 ← i3 + i
      let i5 ← Slice.index_usize planes i4
      let (k1, index_mut_back) ← Array.index_mut_usize parts c
      let a ← Array.update k1 i i5
      let a1 := index_mut_back a
      ok (cont (iter1, a1))
    else ok (cont (iter1, parts))

/-- [seed_engine::k::pack]: loop 1:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.pack_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (w : Std.Usize) («at» : Std.Usize) (parts : Array k.K 8#usize)
  (c : Std.Usize) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, parts1) => k.pack_loop0_loop0.body planes w «at» c iter1
      parts1)
    (iter, parts)

/-- [seed_engine::k::pack]: loop body 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop_body]
def _root_.seed_engine.k.pack_loop0.body
  (planes : Slice Std.U64) (w : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parts : Array k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array k.K 8#usize))
    (Array k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some c =>
    let parts1 ←
      k.pack_loop0_loop0 { start := 0#usize, «end» := 4#usize } planes w «at»
        parts c
    ok (cont (iter1, parts1))

/-- [seed_engine::k::pack]: loop 0:
    Source: 'seed-engine/src/k.rs' -/
@[rust_loop]
def _root_.seed_engine.k.pack_loop0
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (w : Std.Usize) («at» : Std.Usize) (parts : Array k.K 8#usize) :
  Result (Array k.K 8#usize)
  := do
  loop
    (fun (iter1, parts1) => k.pack_loop0.body planes w «at» iter1 parts1)
    (iter, parts)

/-- [seed_engine::k::pack]:
    Source: 'seed-engine/src/k.rs' -/
def _root_.seed_engine.k.pack
  (z : Array k.K 8#usize) (m : Std.Usize) (planes : Slice Std.U64)
  (w : Std.Usize) («at» : Std.Usize) :
  Result k.K
  := do
  let parts := Array.repeat 8#usize k.K.ZERO
  let parts1 ←
    k.pack_loop0 { start := 0#usize, «end» := m } planes w «at» parts
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) z { «end» := m }
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice k.K)) parts1 { «end» := m }
  k.K.dot s s1

end seed_engine
