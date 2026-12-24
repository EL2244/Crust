-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.Hash
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::fq::power]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.power_loop.body
  (e : Std.U32) (iter : core.ops.range.Range Std.U32) (out : Std.U32)
  (base : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← e >>> i
    let i2 ← lift (i1 &&& 1#u32)
    let out1 ← if i2 = 1#u32
               then mldsa.ring.mul out base
               else ok out
    let base1 ← mldsa.ring.mul base base
    ok (cont (iter1, out1, base1))

/-- [seed_engine::fq::power]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.power_loop
  (iter : core.ops.range.Range Std.U32) (e : Std.U32) (out : Std.U32)
  (base : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1, base1) => fq.power_loop.body e iter1 out1 base1)
    (iter, out, base)

/-- [seed_engine::fq::power]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.power (x : Std.U32) (e : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.leading_zeros e)
  let i1 ← 32#u32 - i
  fq.power_loop { start := 0#u32, «end» := i1 } e 1#u32 x

/-- [seed_engine::fq::inverse]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.inverse (x : Std.U32) : Result Std.U32 := do
  let i ← mldsa.ring.Q - 2#u32
  fq.power x i

/-- [seed_engine::fq::phi_at]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.phi_at_loop.body
  (set : Std.U32) (j : Std.Usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.U32) (above : Std.U32) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (above, below))
  | some u =>
    let i ← set >>> u
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      let i2 ← u + 1#u32
      let i3 ← lift (UScalar.cast .U32 j)
      let i4 ← i3 + 1#u32
      let i5 ← mldsa.ring.sub i2 i4
      let above1 ← mldsa.ring.mul above i5
      let i6 ← u + 1#u32
      let i7 ← lift (UScalar.cast .U32 s)
      let i8 ← i6 + i7
      let below1 ← mldsa.ring.mul below i8
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [seed_engine::fq::phi_at]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.phi_at_loop
  (iter : core.ops.range.Range Std.U32) (set : Std.U32) (j : Std.Usize)
  (s : Std.Usize) (above : Std.U32) (below : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => fq.phi_at_loop.body set j s iter1 above1
      below1)
    (iter, above, below)

/-- [seed_engine::fq::phi_at]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.phi_at
  (set : Std.U32) (j : Std.Usize) (s : Std.Usize) : Result Std.U32 := do
  let (above, below) ←
    fq.phi_at_loop { start := 0#u32, «end» := 32#u32 } set j s 1#u32 1#u32
  let i ← fq.inverse below
  mldsa.ring.mul above i

/-- [seed_engine::fq::lagrange_at]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.lagrange_at
  (panel : Std.U32) (j : Std.Usize) (s : Std.Usize) : Result Std.U32 := do
  let i ← 1#u32 <<< j
  let i1 ← lift (~~~ i)
  let i2 ← lift (panel &&& i1)
  let i3 ← fq.phi_at i2 j s
  fq.inverse i3

/-- [seed_engine::fq::lagrange]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.lagrange (panel : Std.U32) (j : Std.Usize) : Result Std.U32 := do
  fq.lagrange_at panel j 0#usize

/-- [seed_engine::fq::DEGREE]
    Source: 'seed-engine/src/fq.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.fq.DEGREE : Std.Usize := 11#usize

/-- [seed_engine::fq::{impl core::clone::Clone for seed_engine::fq::F}::clone]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.Insts.CoreCloneClone.clone (self : fq.F) : Result fq.F := do
  ok self

/-- Trait implementation: [seed_engine::fq::{impl core::clone::Clone for seed_engine::fq::F}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.F.Insts.CoreCloneClone : core.clone.Clone fq.F := {
  clone := fq.F.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::fq::{impl core::marker::Copy for seed_engine::fq::F}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.F.Insts.CoreMarkerCopy : core.marker.Copy fq.F := {
  cloneInst := fq.F.Insts.CoreCloneClone
}

/-- [seed_engine::fq::{impl core::default::Default for seed_engine::fq::F}::default]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.Insts.CoreDefaultDefault.default : Result fq.F := do
  let a ← core.default.DefaultArray.default 11#usize core.default.DefaultU32
  ok a

/-- Trait implementation: [seed_engine::fq::{impl core::default::Default for seed_engine::fq::F}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.F.Insts.CoreDefaultDefault : core.default.Default fq.F := {
  default := fq.F.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::fq::{impl core::marker::StructuralPartialEq for seed_engine::fq::F}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.F.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  fq.F := {
}

/-- [seed_engine::fq::{impl core::cmp::PartialEq<seed_engine::fq::F> for seed_engine::fq::F}::eq]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.Insts.CoreCmpPartialEqF.eq
  (self : fq.F) (other : fq.F) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 self other

/-- Trait implementation: [seed_engine::fq::{impl core::cmp::PartialEq<seed_engine::fq::F> for seed_engine::fq::F}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
impl_def fq.F.Insts.CoreCmpPartialEqF : core.cmp.PartialEq fq.F fq.F := {
  eq := fq.F.Insts.CoreCmpPartialEqF.eq
  ne := core.cmp.PartialEq.ne.trait_default fq.F.Insts.CoreCmpPartialEqF
}

/-- [seed_engine::fq::{impl core::cmp::Eq for seed_engine::fq::F}::assert_fields_are_eq]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.Insts.CoreCmpEq.assert_fields_are_eq (self : fq.F) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::fq::{impl core::cmp::Eq for seed_engine::fq::F}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.F.Insts.CoreCmpEq : core.cmp.Eq fq.F := {
  partialEqInst := fq.F.Insts.CoreCmpPartialEqF
  assert_fields_are_eq := fq.F.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [seed_engine::fq::{impl zeroize::DefaultIsZeroes for seed_engine::fq::F}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes fq.F := {
  coremarkerCopyInst := fq.F.Insts.CoreMarkerCopy
  coredefaultDefaultInst := fq.F.Insts.CoreDefaultDefault
}

/-- [seed_engine::fq::{impl core::clone::Clone for seed_engine::fq::Sum}::clone]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.Sum.Insts.CoreCloneClone.clone (self : fq.Sum) : Result fq.Sum := do
  ok self

/-- Trait implementation: [seed_engine::fq::{impl core::clone::Clone for seed_engine::fq::Sum}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Sum.Insts.CoreCloneClone : core.clone.Clone fq.Sum := {
  clone := fq.Sum.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::fq::{impl core::marker::Copy for seed_engine::fq::Sum}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Sum.Insts.CoreMarkerCopy : core.marker.Copy fq.Sum := {
  cloneInst := fq.Sum.Insts.CoreCloneClone
}

/-- [seed_engine::fq::{impl core::default::Default for seed_engine::fq::Sum}::default]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.Sum.Insts.CoreDefaultDefault.default : Result fq.Sum := do
  let a ← core.default.DefaultArray.default 12#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [seed_engine::fq::{impl core::default::Default for seed_engine::fq::Sum}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Sum.Insts.CoreDefaultDefault : core.default.Default fq.Sum := {
  default := fq.Sum.Insts.CoreDefaultDefault.default
}

/-- [seed_engine::fq::{impl core::clone::Clone for seed_engine::fq::Wrapped}::clone]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.Wrapped.Insts.CoreCloneClone.clone
  (self : fq.Wrapped) : Result fq.Wrapped := do
  ok self

/-- Trait implementation: [seed_engine::fq::{impl core::clone::Clone for seed_engine::fq::Wrapped}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Wrapped.Insts.CoreCloneClone : core.clone.Clone fq.Wrapped := {
  clone := fq.Wrapped.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::fq::{impl core::marker::Copy for seed_engine::fq::Wrapped}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Wrapped.Insts.CoreMarkerCopy : core.marker.Copy fq.Wrapped := {
  cloneInst := fq.Wrapped.Insts.CoreCloneClone
}

/-- [seed_engine::fq::{impl core::default::Default for seed_engine::fq::Wrapped}::default]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.Wrapped.Insts.CoreDefaultDefault.default : Result fq.Wrapped := do
  let a ← core.default.DefaultArray.default 24#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [seed_engine::fq::{impl core::default::Default for seed_engine::fq::Wrapped}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Wrapped.Insts.CoreDefaultDefault : core.default.Default fq.Wrapped := {
  default := fq.Wrapped.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [seed_engine::fq::{impl zeroize::DefaultIsZeroes for seed_engine::fq::Sum}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Sum.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes fq.Sum := {
  coremarkerCopyInst := fq.Sum.Insts.CoreMarkerCopy
  coredefaultDefaultInst := fq.Sum.Insts.CoreDefaultDefault
}

/-- Trait implementation: [seed_engine::fq::{impl zeroize::DefaultIsZeroes for seed_engine::fq::Wrapped}]
    Source: 'seed-engine/src/fq.rs' -/
@[reducible]
def _root_.seed_engine.fq.Wrapped.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  fq.Wrapped := {
  coremarkerCopyInst := fq.Wrapped.Insts.CoreMarkerCopy
  coredefaultDefaultInst := fq.Wrapped.Insts.CoreDefaultDefault
}

/-- [seed_engine::fq::reduce_word]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.reduce_word (x : Std.U64) : Result Std.U32 := do
  let i ← x >>> 41#i32
  let i1 ← lift (core.num.U64.wrapping_mul i 1834752#u64)
  let i2 ← 1#u64 <<< 41#i32
  let i3 ← i2 - 1#u64
  let i4 ← lift (x &&& i3)
  let i5 ← lift (core.num.U64.wrapping_add i1 i4)
  mldsa.ring.reduce i5

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_scaled]: loop body 1:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.Sum.add_scaled_loop0_loop0.body
  (a : Slice fq.F) (b : Slice Std.U32) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : fq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.Sum) fq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k1 =>
    let i1 ← Array.index_usize self k1
    let f ← Slice.index_usize a i
    let i2 ← Array.index_usize f k1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← Slice.index_usize b i
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (core.num.U64.wrapping_mul i3 i5)
    let i7 ← lift (core.num.U64.wrapping_add i1 i6)
    let a1 ← Array.update self k1 i7
    ok (cont (iter1, a1))

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_scaled]: loop 1:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.Sum.add_scaled_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : fq.Sum) (a : Slice fq.F)
  (b : Slice Std.U32) (i : Std.Usize) :
  Result fq.Sum
  := do
  loop
    (fun (iter1, self1) => fq.Sum.add_scaled_loop0_loop0.body a b i iter1
      self1)
    (iter, self)

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_scaled]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.Sum.add_scaled_loop0.body
  (a : Slice fq.F) (b : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : fq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.Sum) fq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let self1 ←
      fq.Sum.add_scaled_loop0_loop0 { start := 0#usize, «end» := fq.DEGREE }
        self a b i
    ok (cont (iter1, self1))

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_scaled]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.Sum.add_scaled_loop0
  (iter : core.ops.range.Range Std.Usize) (self : fq.Sum) (a : Slice fq.F)
  (b : Slice Std.U32) :
  Result fq.Sum
  := do
  loop
    (fun (iter1, self1) => fq.Sum.add_scaled_loop0.body a b iter1 self1)
    (iter, self)

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_scaled]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.Sum.add_scaled
  (self : fq.Sum) (a : Slice fq.F) (b : Slice Std.U32) : Result fq.Sum := do
  let i := Slice.len a
  fq.Sum.add_scaled_loop0 { start := 0#usize, «end» := i } self a b

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_shifted]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.Sum.add_shifted_loop.body
  (a : Std.U32) (b : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (self : fq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.Sum) fq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k1 =>
    let i ← Array.index_usize self k1
    let i1 ← lift (UScalar.cast .U64 a)
    let i2 ← Slice.index_usize b k1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i1 i4)
    let i6 ← lift (core.num.U64.wrapping_add i i5)
    let a1 ← Array.update self k1 i6
    ok (cont (iter1, a1))

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_shifted]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.Sum.add_shifted_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.Sum) (a : Std.U32)
  (b : Slice Std.U64) :
  Result fq.Sum
  := do
  loop
    (fun (iter1, self1) => fq.Sum.add_shifted_loop.body a b iter1 self1)
    (iter, self)

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_shifted]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.Sum.add_shifted
  (self : fq.Sum) (a : Std.U32) (i : Std.Usize) (b : fq.Wrapped) :
  Result fq.Sum
  := do
  let i1 ← fq.DEGREE - 1#usize
  let i2 ← i1 - i
  let i3 ← 2#usize * fq.DEGREE
  let i4 ← i3 - i
  let b1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) b
      { start := i2, «end» := i4 }
  fq.Sum.add_shifted_loop { start := 0#usize, «end» := 12#usize } self a b1

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_column]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.Sum.add_column
  (self : fq.Sum) (a : Array Std.U32 8#usize) (i : Std.Usize)
  (b : Array fq.Wrapped 8#usize) :
  Result fq.Sum
  := do
  let i1 ← Array.index_usize a 0#usize
  let w ← Array.index_usize b 0#usize
  let self1 ← fq.Sum.add_shifted self i1 i w
  let i2 ← Array.index_usize a 1#usize
  let w1 ← Array.index_usize b 1#usize
  let self2 ← fq.Sum.add_shifted self1 i2 i w1
  let i3 ← Array.index_usize a 2#usize
  let w2 ← Array.index_usize b 2#usize
  let self3 ← fq.Sum.add_shifted self2 i3 i w2
  let i4 ← Array.index_usize a 3#usize
  let w3 ← Array.index_usize b 3#usize
  let self4 ← fq.Sum.add_shifted self3 i4 i w3
  let i5 ← Array.index_usize a 4#usize
  let w4 ← Array.index_usize b 4#usize
  let self5 ← fq.Sum.add_shifted self4 i5 i w4
  let i6 ← Array.index_usize a 5#usize
  let w5 ← Array.index_usize b 5#usize
  let self6 ← fq.Sum.add_shifted self5 i6 i w5
  let i7 ← Array.index_usize a 6#usize
  let w6 ← Array.index_usize b 6#usize
  let self7 ← fq.Sum.add_shifted self6 i7 i w6
  let i8 ← Array.index_usize a 7#usize
  let w7 ← Array.index_usize b 7#usize
  fq.Sum.add_shifted self7 i8 i w7

/-- [seed_engine::fq::{seed_engine::fq::Sum}::add_product]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.Sum.add_product
  (self : fq.Sum) (a : fq.F) (b : fq.Wrapped) : Result fq.Sum := do
  let i ← Array.index_usize a 0#usize
  let self1 ← fq.Sum.add_shifted self i 0#usize b
  let i1 ← Array.index_usize a 1#usize
  let self2 ← fq.Sum.add_shifted self1 i1 1#usize b
  let i2 ← Array.index_usize a 2#usize
  let self3 ← fq.Sum.add_shifted self2 i2 2#usize b
  let i3 ← Array.index_usize a 3#usize
  let self4 ← fq.Sum.add_shifted self3 i3 3#usize b
  let i4 ← Array.index_usize a 4#usize
  let self5 ← fq.Sum.add_shifted self4 i4 4#usize b
  let i5 ← Array.index_usize a 5#usize
  let self6 ← fq.Sum.add_shifted self5 i5 5#usize b
  let i6 ← Array.index_usize a 6#usize
  let self7 ← fq.Sum.add_shifted self6 i6 6#usize b
  let i7 ← Array.index_usize a 7#usize
  let self8 ← fq.Sum.add_shifted self7 i7 7#usize b
  let i8 ← Array.index_usize a 8#usize
  let self9 ← fq.Sum.add_shifted self8 i8 8#usize b
  let i9 ← Array.index_usize a 9#usize
  let self10 ← fq.Sum.add_shifted self9 i9 9#usize b
  let i10 ← Array.index_usize a 10#usize
  fq.Sum.add_shifted self10 i10 10#usize b

/-- [seed_engine::fq::{seed_engine::fq::Sum}::reduce]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.Sum.reduce_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fq.Sum)
  (out : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.Sum × (Array
    Std.U32 11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let i ← Array.index_usize self k1
    let i1 ← fq.reduce_word i
    let a ← Array.update out k1 i1
    ok (cont (iter1, self, a))

/-- [seed_engine::fq::{seed_engine::fq::Sum}::reduce]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.Sum.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.Sum)
  (out : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, self1, out1) => fq.Sum.reduce_loop.body iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::fq::{seed_engine::fq::Sum}::reduce]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.Sum.reduce (self : fq.Sum) : Result fq.F := do
  let out := Array.repeat 11#usize 0#u32
  let out1 ←
    fq.Sum.reduce_loop { start := 0#usize, «end» := fq.DEGREE } self out
  ok out1

/-- [seed_engine::fq::{seed_engine::fq::F}::wrapped]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.wrapped_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (out : fq.Wrapped) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × fq.Wrapped)
    (fq.F × fq.Wrapped))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let i1 ← i + 1#usize
    let i2 ← Array.index_usize self i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i3 <<< 1#i32
    let a ← Array.update out i i4
    ok (cont (iter1, self, a))

/-- [seed_engine::fq::{seed_engine::fq::F}::wrapped]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.wrapped_loop0
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (out : fq.Wrapped) :
  Result (fq.F × fq.Wrapped)
  := do
  loop
    (fun (iter1, self1, out1) => fq.F.wrapped_loop0.body iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::fq::{seed_engine::fq::F}::wrapped]: loop body 1:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.wrapped_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (out : fq.Wrapped) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × fq.Wrapped)
    fq.Wrapped)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← fq.DEGREE - 1#usize
    let i3 ← i2 + i
    let i4 ← lift (UScalar.cast .U64 i1)
    let a ← Array.update out i3 i4
    ok (cont (iter1, self, a))

/-- [seed_engine::fq::{seed_engine::fq::F}::wrapped]: loop 1:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.wrapped_loop1
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (out : fq.Wrapped) :
  Result fq.Wrapped
  := do
  loop
    (fun (iter1, self1, out1) => fq.F.wrapped_loop1.body iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::fq::{seed_engine::fq::F}::wrapped]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.wrapped (self : fq.F) : Result fq.Wrapped := do
  let out ← fq.Wrapped.Insts.CoreDefaultDefault.default
  let i ← fq.DEGREE - 1#usize
  let (self1, out1) ←
    fq.F.wrapped_loop0 { start := 0#usize, «end» := i } self out
  fq.F.wrapped_loop1 { start := 0#usize, «end» := fq.DEGREE } self1 out1

/-- [seed_engine::fq::{seed_engine::fq::F}::plus]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.plus_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (b : fq.F)
  (out : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × fq.F × (Array
    Std.U32 11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize b i
    let i3 ← mldsa.ring.add i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, self, b, a))

/-- [seed_engine::fq::{seed_engine::fq::F}::plus]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.plus_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (b : fq.F)
  (out : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, self1, b1, out1) => fq.F.plus_loop.body iter1 self1 b1 out1)
    (iter, self, b, out)

/-- [seed_engine::fq::{seed_engine::fq::F}::plus]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.plus (self : fq.F) (b : fq.F) : Result fq.F := do
  let out := Array.repeat 11#usize 0#u32
  let out1 ← fq.F.plus_loop { start := 0#usize, «end» := fq.DEGREE } self b out
  ok out1

/-- [seed_engine::fq::{seed_engine::fq::F}::ZERO]
    Source: 'seed-engine/src/fq.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.fq.F.ZERO : fq.F := let a := Array.repeat 11#usize 0#u32
                                           a

/-- [seed_engine::fq::{seed_engine::fq::F}::dot]: loop body 1:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.dot_loop0_loop0.body
  (b : Slice fq.F) (run1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (right : Array fq.Wrapped 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array fq.Wrapped
    16#usize)) (Array fq.Wrapped 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done right)
  | some i =>
    let i1 ← 16#usize * run1
    let i2 ← i1 + i
    let f ← Slice.index_usize b i2
    let w ← fq.F.wrapped f
    let a ← Array.update right i w
    ok (cont (iter1, a))

/-- [seed_engine::fq::{seed_engine::fq::F}::dot]: loop 1:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.dot_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice fq.F)
  (right : Array fq.Wrapped 16#usize) (run1 : Std.Usize) :
  Result (Array fq.Wrapped 16#usize)
  := do
  loop
    (fun (iter1, right1) => fq.F.dot_loop0_loop0.body b run1 iter1 right1)
    (iter, right)

/-- [seed_engine::fq::{seed_engine::fq::F}::dot]: loop body 2:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.dot_loop0_loop1.body
  (a : Slice fq.F) (right : Array fq.Wrapped 16#usize) (run1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : fq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.Sum) fq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← 16#usize * run1
    let i2 ← i1 + i
    let f ← Slice.index_usize a i2
    let w ← Array.index_usize right i
    let sum1 ← fq.Sum.add_product sum f w
    ok (cont (iter1, sum1))

/-- [seed_engine::fq::{seed_engine::fq::F}::dot]: loop 2:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.dot_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Slice fq.F)
  (right : Array fq.Wrapped 16#usize) (sum : fq.Sum) (run1 : Std.Usize) :
  Result fq.Sum
  := do
  loop
    (fun (iter1, sum1) => fq.F.dot_loop0_loop1.body a right run1 iter1 sum1)
    (iter, sum)

/-- [seed_engine::fq::{seed_engine::fq::F}::dot]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.dot_loop0.body
  (a : Slice fq.F) (b : Slice fq.F) (iter : core.ops.range.Range Std.Usize)
  (out : fq.F) (right : Array fq.Wrapped 16#usize) (sum : fq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × (Array
    fq.Wrapped 16#usize) × fq.Sum) (fq.F × (Array fq.Wrapped 16#usize) ×
    fq.Sum))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, right, sum))
  | some run1 =>
    let i := Slice.len a
    let i1 ← 16#usize * run1
    let i2 ← i - i1
    let here ←
      if i2 < 16#usize
      then do
           let i3 := Slice.len a
           let i4 ← 16#usize * run1
           i3 - i4
      else ok 16#usize
    let right1 ←
      fq.F.dot_loop0_loop0 { start := 0#usize, «end» := here } b right run1
    let sum1 ←
      fq.F.dot_loop0_loop1 { start := 0#usize, «end» := here } a right1 sum
        run1
    let i3 ← run1 % 256#usize
    if i3 = 255#usize
    then
      let f ← fq.Sum.reduce sum1
      let out1 ← fq.F.plus out f
      let sum2 ← fq.Sum.Insts.CoreDefaultDefault.default
      ok (cont (iter1, out1, right1, sum2))
    else ok (cont (iter1, out, right1, sum1))

/-- [seed_engine::fq::{seed_engine::fq::F}::dot]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.dot_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice fq.F) (b : Slice fq.F)
  (out : fq.F) (right : Array fq.Wrapped 16#usize) (sum : fq.Sum) :
  Result (fq.F × (Array fq.Wrapped 16#usize) × fq.Sum)
  := do
  loop
    (fun (iter1, out1, right1, sum1) => fq.F.dot_loop0.body a b iter1 out1
      right1 sum1)
    (iter, out, right, sum)

/-- [seed_engine::fq::{seed_engine::fq::F}::dot]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.dot (a : Slice fq.F) (b : Slice fq.F) : Result fq.F := do
  let w ← fq.Wrapped.Insts.CoreDefaultDefault.default
  let right := Array.repeat 16#usize w
  let sum ← fq.Sum.Insts.CoreDefaultDefault.default
  let i := Slice.len a
  let i1 ← core.num.Usize.div_ceil i 16#usize
  let (out, right1, sum1) ←
    fq.F.dot_loop0 { start := 0#usize, «end» := i1 } a b fq.F.ZERO right sum
  let i2 := Slice.len a
  let i3 ← if i2 < 16#usize
           then ok (Slice.len a)
           else ok 16#usize
  let (s, _) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice fq.Wrapped)) right1
      { «end» := i3 }
  let _ ←
    Slice.Insts.ZeroizeZeroize.zeroize fq.Wrapped.Insts.ZeroizeDefaultIsZeroes
      s
  let f ← fq.Sum.reduce sum1
  fq.F.plus out f

/-- [seed_engine::fq::{seed_engine::fq::F}::embed]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.embed (a : Std.U32) : Result fq.F := do
  let a1 := fq.F.ZERO
  let a2 ← Array.update a1 0#usize a
  ok a2

/-- [seed_engine::fq::{seed_engine::fq::F}::minus]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.minus_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (b : fq.F)
  (out : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × fq.F × (Array
    Std.U32 11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize b i
    let i3 ← mldsa.ring.sub i1 i2
    let a ← Array.update out i i3
    ok (cont (iter1, self, b, a))

/-- [seed_engine::fq::{seed_engine::fq::F}::minus]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.minus_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (b : fq.F)
  (out : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, self1, b1, out1) => fq.F.minus_loop.body iter1 self1 b1 out1)
    (iter, self, b, out)

/-- [seed_engine::fq::{seed_engine::fq::F}::minus]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.minus (self : fq.F) (b : fq.F) : Result fq.F := do
  let out := Array.repeat 11#usize 0#u32
  let out1 ←
    fq.F.minus_loop { start := 0#usize, «end» := fq.DEGREE } self b out
  ok out1

/-- [seed_engine::fq::{seed_engine::fq::F}::scale]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.scale_loop.body
  (a : Std.U32) (iter : core.ops.range.Range Std.Usize) (self : fq.F)
  (out : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← mldsa.ring.mul i1 a
    let a1 ← Array.update out i i2
    ok (cont (iter1, self, a1))

/-- [seed_engine::fq::{seed_engine::fq::F}::scale]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.scale_loop
  (iter : core.ops.range.Range Std.Usize) (self : fq.F) (a : Std.U32)
  (out : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, self1, out1) => fq.F.scale_loop.body a iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::fq::{seed_engine::fq::F}::scale]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.scale (self : fq.F) (a : Std.U32) : Result fq.F := do
  let out := Array.repeat 11#usize 0#u32
  let out1 ←
    fq.F.scale_loop { start := 0#usize, «end» := fq.DEGREE } self a out
  ok out1

/-- [seed_engine::fq::{seed_engine::fq::F}::times]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.times (self : fq.F) (b : fq.F) : Result fq.F := do
  let sum ← fq.Sum.Insts.CoreDefaultDefault.default
  let w ← fq.F.wrapped b
  let sum1 ← fq.Sum.add_product sum self w
  fq.Sum.reduce sum1

/-- [seed_engine::fq::{seed_engine::fq::F}::draw]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.draw
  (s : mldsa.keccak.Stream) : Result (fq.F × mldsa.keccak.Stream) := do
  let a := fq.F.ZERO
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let (s2, s3) ← hash.residues s s1
  let a1 := to_slice_mut_back s3
  ok (a1, s2)

/-- [seed_engine::fq::{seed_engine::fq::F}::is_node]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.is_node (self : fq.F) : Result Bool := do
  let i ← Array.index_usize self 0#usize
  if i < 15#u32
  then
    let i1 ← Array.index_usize self 0#usize
    let f ← fq.F.embed i1
    fq.F.Insts.CoreCmpPartialEqF.eq self f
  else ok false

/-- [seed_engine::fq::{seed_engine::fq::F}::basis]: loop body 1:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.basis_loop0_loop0.body
  («at» : fq.F) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (above : fq.F) (below : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F × Std.U32) (fq.F
    × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some m =>
    if m != i
    then
      let i1 ← lift (UScalar.cast .U32 m)
      let f ← fq.F.embed i1
      let f1 ← fq.F.minus «at» f
      let above1 ← fq.F.times above f1
      let i2 ← lift (UScalar.cast .U32 i)
      let i3 ← lift (UScalar.cast .U32 m)
      let i4 ← mldsa.ring.sub i2 i3
      let below1 ← mldsa.ring.mul below i4
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [seed_engine::fq::{seed_engine::fq::F}::basis]: loop 1:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.basis_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : fq.F) (i : Std.Usize)
  (above : fq.F) (below : Std.U32) :
  Result (fq.F × Std.U32)
  := do
  loop
    (fun (iter1, above1, below1) => fq.F.basis_loop0_loop0.body «at» i iter1
      above1 below1)
    (iter, above, below)

/-- [seed_engine::fq::{seed_engine::fq::F}::basis]: loop body 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop_body]
def _root_.seed_engine.fq.F.basis_loop0.body
  (n : Std.Usize) («at» : fq.F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let above ← fq.F.embed 1#u32
    let (above1, below) ←
      fq.F.basis_loop0_loop0 { start := 0#usize, «end» := n } «at» i above
        1#u32
    let i1 ← fq.inverse below
    let f ← fq.F.scale above1 i1
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [seed_engine::fq::{seed_engine::fq::F}::basis]: loop 0:
    Source: 'seed-engine/src/fq.rs' -/
@[rust_loop]
def _root_.seed_engine.fq.F.basis_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) («at» : fq.F)
  (out : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, out1) => fq.F.basis_loop0.body n «at» iter1 out1)
    (iter, out)

/-- [seed_engine::fq::{seed_engine::fq::F}::basis]:
    Source: 'seed-engine/src/fq.rs' -/
def _root_.seed_engine.fq.F.basis
  (n : Std.Usize) («at» : fq.F) : Result (alloc.vec.Vec fq.F) := do
  let out := alloc.vec.Vec.with_capacity fq.F n
  fq.F.basis_loop0 { start := 0#usize, «end» := n } n «at» out

end seed_engine
