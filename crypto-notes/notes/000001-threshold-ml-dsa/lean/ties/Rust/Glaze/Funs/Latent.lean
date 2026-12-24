-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Draw
import Rust.Glaze.Funs.Fixed
import Rust.Glaze.Funs.Normal
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.Rotation
import Rust.Glaze.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::latent::BITS]
    Source: 'glaze/core/src/latent.rs' -/
@[global_simps, irreducible] def _root_.glaze.latent.BITS : Std.U32 := normal.NORMAL_FRAC

/-- [glaze::latent::{impl zeroize::Zeroize for glaze::latent::Fixed}::zeroize]:
    Source: 'glaze/core/src/latent.rs' -/
def _root_.glaze.latent.Fixed.Insts.ZeroizeZeroize.zeroize
  (self : latent.Fixed) : Result latent.Fixed := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.direction
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) self.a
  let i ←
    zeroize.Zeroize.Blanket.zeroize Usize.Insts.ZeroizeDefaultIsZeroes self.j
  let i1 ←
    zeroize.Zeroize.Blanket.zeroize Usize.Insts.ZeroizeDefaultIsZeroes self.j2
  ok { direction := v, a := v1, j := i, j2 := i1 }

/-- [glaze::latent::{impl core::ops::drop::Drop for glaze::latent::Fixed}::drop]:
    Source: 'glaze/core/src/latent.rs' -/
def _root_.glaze.latent.Fixed.Insts.CoreOpsDropDrop.drop
  (self : latent.Fixed) : Result latent.Fixed := do
  latent.Fixed.Insts.ZeroizeZeroize.zeroize self

/-- Trait implementation: [glaze::latent::{impl zeroize::Zeroize for glaze::latent::Fixed}]
    Source: 'glaze/core/src/latent.rs' -/
@[reducible]
def _root_.glaze.latent.Fixed.Insts.ZeroizeZeroize : zeroize.Zeroize latent.Fixed := {
  zeroize := latent.Fixed.Insts.ZeroizeZeroize.zeroize
}

/-- Trait implementation: [glaze::latent::{impl core::ops::drop::Drop for glaze::latent::Fixed}]
    Source: 'glaze/core/src/latent.rs' -/
@[reducible]
def _root_.glaze.latent.Fixed.Insts.CoreOpsDropDrop : core.ops.drop.Drop latent.Fixed := {
  drop := latent.Fixed.Insts.CoreOpsDropDrop.drop
}

/-- [glaze::latent::{impl core::clone::Clone for glaze::latent::Toss}::clone]:
    Source: 'glaze/core/src/latent.rs' -/
def _root_.glaze.latent.Toss.Insts.CoreCloneClone.clone
  (self : latent.Toss) : Result latent.Toss := do
  ok self

/-- Trait implementation: [glaze::latent::{impl core::clone::Clone for glaze::latent::Toss}]
    Source: 'glaze/core/src/latent.rs' -/
@[reducible]
def _root_.glaze.latent.Toss.Insts.CoreCloneClone : core.clone.Clone latent.Toss := {
  clone := latent.Toss.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze::latent::{impl core::marker::Copy for glaze::latent::Toss}]
    Source: 'glaze/core/src/latent.rs' -/
@[reducible]
def _root_.glaze.latent.Toss.Insts.CoreMarkerCopy : core.marker.Copy latent.Toss := {
  cloneInst := latent.Toss.Insts.CoreCloneClone
}

/-- [glaze::latent::fix::INVERSE]
    Source: 'glaze/core/src/latent.rs' -/
@[global_simps, irreducible] def _root_.glaze.latent.fix.INVERSE : Std.U32 := 120#u32

/-- [glaze::latent::fix]: loop body 0:
    Source: 'glaze/core/src/latent.rs' -/
@[rust_loop_body]
def _root_.glaze.latent.fix_loop.body
  (g : alloc.vec.Vec Std.I128) (inverse : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (direction : alloc.vec.Vec Std.I128)
  (a : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128) × (alloc.vec.Vec Std.I64)) ((alloc.vec.Vec Std.I128) ×
    (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (direction, a))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) g i
    let u ← fixed.mul_shift i1 inverse latent.fix.INVERSE
    let direction1 ← alloc.vec.Vec.push direction u
    let i2 ← latent.BITS - params.DIRECTION_BITS
    let i3 ← i2 - 1#u32
    let i4 ← 1#i128 <<< i3
    let i5 ← u + i4
    let i6 ← latent.BITS - params.DIRECTION_BITS
    let i7 ← i5 >>> i6
    let i8 ← lift (IScalar.cast .I64 i7)
    let a1 ← alloc.vec.Vec.push a i8
    ok (cont (iter1, direction1, a1))

/-- [glaze::latent::fix]: loop 0:
    Source: 'glaze/core/src/latent.rs' -/
@[rust_loop]
def _root_.glaze.latent.fix_loop
  (iter : core.ops.range.Range Std.Usize) (g : alloc.vec.Vec Std.I128)
  (inverse : Std.I128) (direction : alloc.vec.Vec Std.I128)
  (a : alloc.vec.Vec Std.I64) :
  Result ((alloc.vec.Vec Std.I128) × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, direction1, a1) => latent.fix_loop.body g inverse iter1
      direction1 a1)
    (iter, direction, a)

/-- [glaze::latent::fix]:
    Source: 'glaze/core/src/latent.rs' -/
def _root_.glaze.latent.fix (d : draw.Draw) : Result (latent.Fixed × draw.Draw) := do
  let (g, d1) ← normal.vector_wide d rotation.DIM
  let i ← latent.fix.INVERSE + latent.BITS
  let i1 ← i + 32#u32
  let i2 ← i1 - 128#u32
  let i3 ← 1#u128 <<< i2
  let s := alloc.vec.Vec.deref g
  let i4 ← fixed.norm s
  let i5 ← fixed.wide_div i3 0#u128 i4
  let inverse ← lift (UScalar.hcast .I128 i5)
  let direction := alloc.vec.Vec.with_capacity Std.I128 rotation.DIM
  let a := alloc.vec.Vec.with_capacity Std.I64 rotation.DIM
  let (direction1, a1) ←
    latent.fix_loop { start := 0#usize, «end» := rotation.DIM } g inverse
      direction a
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) g
  let (i6, d2) ← draw.Draw.u64 d1
  let i7 ← lift (i6 &&& 31#u64)
  let j ← lift (UScalar.cast .Usize i7)
  let (i8, d3) ← draw.Draw.u64 d2
  let i9 ← lift (i8 &&& 31#u64)
  let j2 ← lift (UScalar.cast .Usize i9)
  ok ({ direction := direction1, a := a1, j, j2 }, d3)

/-- [glaze::latent::shell]:
    Source: 'glaze/core/src/latent.rs' -/
def _root_.glaze.latent.shell (f : latent.Fixed) (t : latent.Toss) : Result Std.Usize := do
  let i ← f.j + t.shift
  let i1 ← lift (i &&& 31#usize)
  let s ← lift (UScalar.cast .U64 i1)
  let i2 ← f.j2 + t.shift2
  let i3 ← lift (i2 &&& 31#usize)
  let part ← lift (UScalar.cast .U64 i3)
  let i4 ← lift (s ^^^ 31#u64)
  let i5 ← normal.zero i4
  let i6 ← lift (i5 &&& part)
  let i7 ← s + i6
  ok (UScalar.cast .Usize i7)

/-- [glaze::latent::{impl core::ops::drop::Drop for glaze::latent::Latent}::drop]:
    Source: 'glaze/core/src/latent.rs' -/
def _root_.glaze.latent.Latent.Insts.CoreOpsDropDrop.drop
  (self : latent.Latent) : Result latent.Latent := do
  let i ←
    zeroize.Zeroize.Blanket.zeroize Usize.Insts.ZeroizeDefaultIsZeroes
      self.shell
  let i1 ←
    zeroize.Zeroize.Blanket.zeroize I128.Insts.ZeroizeDefaultIsZeroes self.rho
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.g
  ok { shell := i, rho := i1, g := v }

/-- Trait implementation: [glaze::latent::{impl core::ops::drop::Drop for glaze::latent::Latent}]
    Source: 'glaze/core/src/latent.rs' -/
@[reducible]
def _root_.glaze.latent.Latent.Insts.CoreOpsDropDrop : core.ops.drop.Drop latent.Latent := {
  drop := latent.Latent.Insts.CoreOpsDropDrop.drop
}

/-- [glaze::latent::draw]: loop body 0:
    Source: 'glaze/core/src/latent.rs' -/
@[rust_loop_body]
def _root_.glaze.latent.draw_loop.body
  (rho : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128) g i
    let i2 ← fixed.mul rho i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        g i
    let g1 := index_mut_back i2
    ok (cont (iter1, g1))

/-- [glaze::latent::draw]: loop 0:
    Source: 'glaze/core/src/latent.rs' -/
@[rust_loop]
def _root_.glaze.latent.draw_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Std.I128)
  (g : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, g1) => latent.draw_loop.body rho iter1 g1)
    (iter, g)

/-- [glaze::latent::draw]:
    Source: 'glaze/core/src/latent.rs' -/
def _root_.glaze.latent.draw
  (d : draw.Draw) (f : latent.Fixed) (t : latent.Toss)
  (rotation1 : rotation.Rotation) :
  Result (latent.Latent × draw.Draw)
  := do
  let s ← latent.shell f t
  let (rho, d1) ← normal.radius d s
  let s1 := alloc.vec.Vec.deref f.direction
  let g ← rotation.Rotation.apply rotation1 s1
  let g1 ← latent.draw_loop { start := 0#usize, «end» := rotation.DIM } rho g
  ok ({ shell := s, rho, g := g1 }, d1)

end glaze
