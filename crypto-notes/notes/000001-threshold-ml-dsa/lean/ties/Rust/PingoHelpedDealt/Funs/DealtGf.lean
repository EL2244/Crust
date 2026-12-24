-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
import Rust.Pingo.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::gf::SMALL]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.gf.SMALL : Std.Usize := 5#usize

/-- [glaze_helped::dealt::gf::mul]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.mul_loop.body
  (b : Std.U8) (iter : core.ops.range.Range Std.Usize) (out : Std.U8)
  (x : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 × Std.U8)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← b >>> c
    let i1 ← lift (i &&& 1#u8)
    let i2 ← core.num.U8.wrapping_neg i1
    let i3 ← lift (x &&& i2)
    let out1 ← lift (out ^^^ i3)
    let i4 ← x <<< 1#i32
    let i5 ← lift (i4 &&& 31#u8)
    let i6 ← x >>> 4#i32
    let i7 ← lift (i6 &&& 1#u8)
    let i8 ← core.num.U8.wrapping_neg i7
    let i9 ← lift (i8 &&& 5#u8)
    let x1 ← lift (i5 ^^^ i9)
    ok (cont (iter1, out1, x1))

/-- [glaze_helped::dealt::gf::mul]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.mul_loop
  (iter : core.ops.range.Range Std.Usize) (b : Std.U8) (out : Std.U8)
  (x : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1, x1) => dealt.gf.mul_loop.body b iter1 out1 x1)
    (iter, out, x)

/-- [glaze_helped::dealt::gf::mul]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.mul (a : Std.U8) (b : Std.U8) : Result Std.U8 := do
  dealt.gf.mul_loop { start := 0#usize, «end» := dealt.gf.SMALL } b 0#u8 a

/-- [glaze_helped::dealt::gf::inverse]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.inverse (a : Std.U8) : Result Std.U8 := do
  let a2 ← dealt.gf.mul a a
  let i ← dealt.gf.mul a2 a2
  let a6 ← dealt.gf.mul i a2
  let a12 ← dealt.gf.mul a6 a6
  let i1 ← dealt.gf.mul a12 a12
  dealt.gf.mul i1 a6

/-- [glaze_helped::dealt::gf::double]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.double
  (x : Array Std.U64 5#usize) : Result (Array Std.U64 5#usize) := do
  let i ← Array.index_usize x 4#usize
  let i1 ← Array.index_usize x 0#usize
  let i2 ← Array.index_usize x 1#usize
  let i3 ← Array.index_usize x 4#usize
  let i4 ← lift (i2 ^^^ i3)
  let i5 ← Array.index_usize x 2#usize
  let i6 ← Array.index_usize x 3#usize
  ok (Array.make 5#usize [ i, i1, i4, i5, i6 ])

/-- [glaze_helped::dealt::gf::DEGREE]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.gf.DEGREE : Std.Usize := 51#usize

/-- [glaze_helped::dealt::gf::BYTES]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.gf.BYTES : Std.Usize := 32#usize

/-- [glaze_helped::dealt::gf::PLANE]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.gf.PLANE : Result Std.U64 := do
  let i ← 1#u64 <<< dealt.gf.DEGREE
  i - 1#u64

/-- [glaze_helped::dealt::gf::trace]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.trace (a : Std.U8) : Result Std.U8 := do
  let i ← a >>> 3#i32
  let i1 ← lift (a ^^^ i)
  ok (i1 &&& 1#u8)

/-- [glaze_helped::dealt::gf::DUAL]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.gf.DUAL : Array Std.U8 5#usize :=
  Array.make 5#usize [ 23#u8, 25#u8, 9#u8, 22#u8, 11#u8 ]

/-- [glaze_helped::dealt::gf::weights]: loop body 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.weights_loop0_loop0.body
  (xs : Slice Std.U8) (x : Std.U8) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (above : Std.U8) (below : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8 × Std.U8)
    (Std.U8 × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some l =>
    if l != j
    then
      let i ← Slice.index_usize xs l
      let i1 ← lift (x ^^^ i)
      let above1 ← dealt.gf.mul above i1
      let i2 ← Slice.index_usize xs j
      let i3 ← Slice.index_usize xs l
      let i4 ← lift (i2 ^^^ i3)
      let below1 ← dealt.gf.mul below i4
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [glaze_helped::dealt::gf::weights]: loop 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.weights_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (xs : Slice Std.U8) (x : Std.U8)
  (j : Std.Usize) (above : Std.U8) (below : Std.U8) :
  Result (Std.U8 × Std.U8)
  := do
  loop
    (fun (iter1, above1, below1) => dealt.gf.weights_loop0_loop0.body xs x j
      iter1 above1 below1)
    (iter, above, below)

/-- [glaze_helped::dealt::gf::weights]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.weights_loop0.body
  (xs : Slice Std.U8) (x : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i := Slice.len xs
    let (above, below) ←
      dealt.gf.weights_loop0_loop0 { start := 0#usize, «end» := i } xs x j 1#u8
        1#u8
    let i1 ← dealt.gf.inverse below
    let i2 ← dealt.gf.mul above i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::gf::weights]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (xs : Slice Std.U8) (x : Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.gf.weights_loop0.body xs x iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::gf::weights]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.weights
  (xs : Slice Std.U8) (x : Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len xs
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := Slice.len xs
  dealt.gf.weights_loop0 { start := 0#usize, «end» := i1 } xs x out

/-- [glaze_helped::dealt::gf::lagrange]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.lagrange_loop.body
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xs)
  | some l =>
    let i ← lift (UScalar.cast .U8 l)
    let i1 ← i + 1#u8
    let xs1 ← alloc.vec.Vec.push xs i1
    ok (cont (iter1, xs1))

/-- [glaze_helped::dealt::gf::lagrange]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, xs1) => dealt.gf.lagrange_loop.body iter1 xs1)
    (iter, xs)

/-- [glaze_helped::dealt::gf::lagrange]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.lagrange (t : Std.Usize) (j : Std.Usize) : Result Std.U8 := do
  let xs := alloc.vec.Vec.with_capacity Std.U8 t
  let xs1 ← dealt.gf.lagrange_loop { start := 0#usize, «end» := t } xs
  let s := alloc.vec.Vec.deref xs1
  let v ← dealt.gf.weights s 0#u8
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v j

/-- [glaze_helped::dealt::gf::scale]: loop body 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.scale_loop0_loop0.body
  (power : Array Std.U64 5#usize) (mask : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize power i
    let i2 ← lift (i1 &&& mask)
    let i3 ← Array.index_usize out i
    let i4 ← lift (i3 ^^^ i2)
    let a ← Array.update out i i4
    ok (cont (iter1, a))

/-- [glaze_helped::dealt::gf::scale]: loop 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.scale_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 5#usize)
  (power : Array Std.U64 5#usize) (mask : Std.U64) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1) => dealt.gf.scale_loop0_loop0.body power mask iter1
      out1)
    (iter, out)

/-- [glaze_helped::dealt::gf::scale]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.scale_loop0.body
  (a : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 5#usize) (power : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize) × (Array Std.U64 5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← a >>> c
    let i1 ← lift (i &&& 1#u8)
    let i2 ← lift (UScalar.cast .U64 i1)
    let mask ← core.num.U64.wrapping_neg i2
    let out1 ←
      dealt.gf.scale_loop0_loop0 { start := 0#usize, «end» := dealt.gf.SMALL }
        out power mask
    let power1 ← dealt.gf.double power
    ok (cont (iter1, out1, power1))

/-- [glaze_helped::dealt::gf::scale]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.scale_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Std.U8)
  (out : Array Std.U64 5#usize) (power : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1, power1) => dealt.gf.scale_loop0.body a iter1 out1
      power1)
    (iter, out, power)

/-- [glaze_helped::dealt::gf::scale]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.scale
  (x : Array Std.U64 5#usize) (a : Std.U8) :
  Result (Array Std.U64 5#usize)
  := do
  let out := Array.repeat 5#usize 0#u64
  dealt.gf.scale_loop0 { start := 0#usize, «end» := dealt.gf.SMALL } a out x

/-- [glaze_helped::dealt::gf::times]: loop body 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.times_loop0_loop0.body
  (y : Array Std.U64 5#usize) (power : Array Std.U64 5#usize) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize power i
    let i2 ← Array.index_usize y c
    let i3 ← lift (i1 &&& i2)
    let i4 ← Array.index_usize out i
    let i5 ← lift (i4 ^^^ i3)
    let a ← Array.update out i i5
    ok (cont (iter1, a))

/-- [glaze_helped::dealt::gf::times]: loop 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.U64 5#usize)
  (out : Array Std.U64 5#usize) (power : Array Std.U64 5#usize) (c : Std.Usize)
  :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1) => dealt.gf.times_loop0_loop0.body y power c iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::gf::times]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.times_loop0.body
  (y : Array Std.U64 5#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 5#usize) (power : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize) × (Array Std.U64 5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let out1 ←
      dealt.gf.times_loop0_loop0 { start := 0#usize, «end» := dealt.gf.SMALL }
        y out power c
    let power1 ← dealt.gf.double power
    ok (cont (iter1, out1, power1))

/-- [glaze_helped::dealt::gf::times]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.times_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.U64 5#usize)
  (out : Array Std.U64 5#usize) (power : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1, power1) => dealt.gf.times_loop0.body y iter1 out1
      power1)
    (iter, out, power)

/-- [glaze_helped::dealt::gf::times]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.times
  (x : Array Std.U64 5#usize) (y : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  let out := Array.repeat 5#usize 0#u64
  dealt.gf.times_loop0 { start := 0#usize, «end» := dealt.gf.SMALL } y out x

/-- [glaze_helped::dealt::gf::{impl core::clone::Clone for glaze_helped::dealt::gf::Big}::clone]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreCloneClone.clone
  (self : dealt.gf.Big) : Result dealt.gf.Big := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::gf::{impl core::clone::Clone for glaze_helped::dealt::gf::Big}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreCloneClone : core.clone.Clone dealt.gf.Big := {
  clone := dealt.gf.Big.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::dealt::gf::{impl core::marker::Copy for glaze_helped::dealt::gf::Big}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreMarkerCopy : core.marker.Copy dealt.gf.Big := {
  cloneInst := dealt.gf.Big.Insts.CoreCloneClone
}

/-- [glaze_helped::dealt::gf::{impl core::default::Default for glaze_helped::dealt::gf::Big}::default]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreDefaultDefault.default : Result dealt.gf.Big := do
  let a ← core.default.DefaultArray.default 5#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [glaze_helped::dealt::gf::{impl core::default::Default for glaze_helped::dealt::gf::Big}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreDefaultDefault : core.default.Default dealt.gf.Big
  := {
  default := dealt.gf.Big.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [glaze_helped::dealt::gf::{impl core::marker::StructuralPartialEq for glaze_helped::dealt::gf::Big}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq dealt.gf.Big := {
}

/-- [glaze_helped::dealt::gf::{impl core::cmp::PartialEq<glaze_helped::dealt::gf::Big> for glaze_helped::dealt::gf::Big}::eq]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreCmpPartialEqBig.eq
  (self : dealt.gf.Big) (other : dealt.gf.Big) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- Trait implementation: [glaze_helped::dealt::gf::{impl core::cmp::PartialEq<glaze_helped::dealt::gf::Big> for glaze_helped::dealt::gf::Big}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreCmpPartialEqBig : core.cmp.PartialEq dealt.gf.Big
  dealt.gf.Big := {
  eq := dealt.gf.Big.Insts.CoreCmpPartialEqBig.eq
}

/-- [glaze_helped::dealt::gf::{impl core::cmp::Eq for glaze_helped::dealt::gf::Big}::assert_fields_are_eq]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreCmpEq.assert_fields_are_eq
  (self : dealt.gf.Big) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_helped::dealt::gf::{impl core::cmp::Eq for glaze_helped::dealt::gf::Big}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Big.Insts.CoreCmpEq : core.cmp.Eq dealt.gf.Big := {
  partialEqInst := dealt.gf.Big.Insts.CoreCmpPartialEqBig
  assert_fields_are_eq := dealt.gf.Big.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [glaze_helped::dealt::gf::{impl zeroize::DefaultIsZeroes for glaze_helped::dealt::gf::Big}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Big.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  dealt.gf.Big := {
  coremarkerCopyInst := dealt.gf.Big.Insts.CoreMarkerCopy
  coredefaultDefaultInst := dealt.gf.Big.Insts.CoreDefaultDefault
}

/-- [glaze_helped::dealt::gf::carryless::HOLES]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.gf.carryless.HOLES : Std.U64 := 1229782938247303441#u64

/-- [glaze_helped::dealt::gf::carryless]: loop body 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.carryless_loop0_loop0.body
  (x : Std.U64) (y : Std.U64) (k : Std.I32)
  (iter : core.ops.range.Range Std.I32) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← dealt.gf.carryless.HOLES <<< i
    let a ← lift (x &&& i1)
    let i2 ← k + 4#i32
    let i3 ← i2 - i
    let i4 ← i3 % 4#i32
    let i5 ← dealt.gf.carryless.HOLES <<< i4
    let b ← lift (y &&& i5)
    let i6 ← lift (UScalar.cast .U128 a)
    let i7 ← lift (UScalar.cast .U128 b)
    let i8 ← lift (core.num.U128.wrapping_mul i6 i7)
    let sum1 ← lift (sum ^^^ i8)
    ok (cont (iter1, sum1))

/-- [glaze_helped::dealt::gf::carryless]: loop 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.carryless_loop0_loop0
  (iter : core.ops.range.Range Std.I32) (x : Std.U64) (y : Std.U64)
  (k : Std.I32) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => dealt.gf.carryless_loop0_loop0.body x y k iter1 sum1)
    (iter, sum)

/-- [glaze_helped::dealt::gf::carryless]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.carryless_loop0.body
  (x : Std.U64) (y : Std.U64) (iter : core.ops.range.Range Std.I32)
  (out : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some k =>
    let sum ←
      dealt.gf.carryless_loop0_loop0 { start := 0#i32, «end» := 4#i32 } x y k
        0#u128
    let i ← lift (UScalar.cast .U128 dealt.gf.carryless.HOLES)
    let i1 ← i <<< 64#i32
    let i2 ← lift (UScalar.cast .U128 dealt.gf.carryless.HOLES)
    let i3 ← lift (i1 ||| i2)
    let i4 ← i3 <<< k
    let i5 ← lift (sum &&& i4)
    let out1 ← lift (out ||| i5)
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::gf::carryless]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.carryless_loop0
  (iter : core.ops.range.Range Std.I32) (x : Std.U64) (y : Std.U64)
  (out : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, out1) => dealt.gf.carryless_loop0.body x y iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::gf::carryless]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.carryless (x : Std.U64) (y : Std.U64) : Result Std.U128 := do
  dealt.gf.carryless_loop0 { start := 0#i32, «end» := 4#i32 } x y 0#u128

/-- [glaze_helped::dealt::gf::{impl core::clone::Clone for glaze_helped::dealt::gf::Sum}::clone]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Sum.Insts.CoreCloneClone.clone
  (self : dealt.gf.Sum) : Result dealt.gf.Sum := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::gf::{impl core::clone::Clone for glaze_helped::dealt::gf::Sum}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Sum.Insts.CoreCloneClone : core.clone.Clone dealt.gf.Sum := {
  clone := dealt.gf.Sum.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::dealt::gf::{impl core::marker::Copy for glaze_helped::dealt::gf::Sum}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Sum.Insts.CoreMarkerCopy : core.marker.Copy dealt.gf.Sum := {
  cloneInst := dealt.gf.Sum.Insts.CoreCloneClone
}

/-- [glaze_helped::dealt::gf::{impl core::default::Default for glaze_helped::dealt::gf::Sum}::default]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Sum.Insts.CoreDefaultDefault.default : Result dealt.gf.Sum := do
  let a ← core.default.DefaultArray.default 9#usize core.default.DefaultU128
  ok a

/-- Trait implementation: [glaze_helped::dealt::gf::{impl core::default::Default for glaze_helped::dealt::gf::Sum}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Sum.Insts.CoreDefaultDefault : core.default.Default dealt.gf.Sum
  := {
  default := dealt.gf.Sum.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [glaze_helped::dealt::gf::{impl zeroize::DefaultIsZeroes for glaze_helped::dealt::gf::Sum}]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Sum.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  dealt.gf.Sum := {
  coremarkerCopyInst := dealt.gf.Sum.Insts.CoreMarkerCopy
  coredefaultDefaultInst := dealt.gf.Sum.Insts.CoreDefaultDefault
}

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::ZERO]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.gf.Sum.ZERO : dealt.gf.Sum := let a := Array.repeat 9#usize 0#u128
                                                            a

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::add]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Sum.add_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : dealt.gf.Sum)
  (a : dealt.gf.Big) (b : dealt.gf.Big) (own : Array Std.U128 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.gf.Sum ×
    dealt.gf.Big × dealt.gf.Big × (Array Std.U128 5#usize)) (dealt.gf.Sum ×
    dealt.gf.Big × dealt.gf.Big × (Array Std.U128 5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, a, b, own))
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← dealt.gf.carryless i1 i2
    let own1 ← Array.update own i i3
    let i4 ← Array.index_usize own1 i
    let i5 ← 2#usize * i
    let i6 ← Array.index_usize self i5
    let i7 ← lift (i6 ^^^ i4)
    let a1 ← Array.update self i5 i7
    ok (cont (iter1, a1, a, b, own1))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::add]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Sum.add_loop0
  (iter : core.ops.range.Range Std.Usize) (self : dealt.gf.Sum)
  (a : dealt.gf.Big) (b : dealt.gf.Big) (own : Array Std.U128 5#usize) :
  Result (dealt.gf.Sum × dealt.gf.Big × dealt.gf.Big × (Array Std.U128
    5#usize))
  := do
  loop
    (fun (iter1, self1, a1, b1, own1) => dealt.gf.Sum.add_loop0.body iter1
      self1 a1 b1 own1)
    (iter, self, a, b, own)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::add]: loop body 2:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Sum.add_loop1_loop0.body
  (own : Array Std.U128 5#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : dealt.gf.Sum)
  (a : dealt.gf.Big) (b : dealt.gf.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.gf.Sum ×
    dealt.gf.Big × dealt.gf.Big) (dealt.gf.Sum × dealt.gf.Big × dealt.gf.Big))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, a, b))
  | some j =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize a j
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← Array.index_usize b i
    let i5 ← Array.index_usize b j
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← dealt.gf.carryless i3 i6
    let i8 ← Array.index_usize own i
    let i9 ← lift (i7 ^^^ i8)
    let i10 ← Array.index_usize own j
    let i11 ← lift (i9 ^^^ i10)
    let i12 ← i + j
    let i13 ← Array.index_usize self i12
    let i14 ← lift (i13 ^^^ i11)
    let a1 ← Array.update self i12 i14
    ok (cont (iter1, a1, a, b))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::add]: loop 2:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Sum.add_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : dealt.gf.Sum)
  (a : dealt.gf.Big) (b : dealt.gf.Big) (own : Array Std.U128 5#usize)
  (i : Std.Usize) :
  Result (dealt.gf.Sum × dealt.gf.Big × dealt.gf.Big)
  := do
  loop
    (fun (iter1, self1, a1, b1) => dealt.gf.Sum.add_loop1_loop0.body own i
      iter1 self1 a1 b1)
    (iter, self, a, b)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::add]: loop body 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Sum.add_loop1.body
  (own : Array Std.U128 5#usize) (iter : core.ops.range.Range Std.Usize)
  (self : dealt.gf.Sum) (a : dealt.gf.Big) (b : dealt.gf.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.gf.Sum ×
    dealt.gf.Big × dealt.gf.Big) dealt.gf.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← i + 1#usize
    let (self1, a1, b1) ←
      dealt.gf.Sum.add_loop1_loop0 { start := i1, «end» := dealt.gf.SMALL }
        self a b own i
    ok (cont (iter1, self1, a1, b1))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::add]: loop 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Sum.add_loop1
  (iter : core.ops.range.Range Std.Usize) (self : dealt.gf.Sum)
  (a : dealt.gf.Big) (b : dealt.gf.Big) (own : Array Std.U128 5#usize) :
  Result dealt.gf.Sum
  := do
  loop
    (fun (iter1, self1, a1, b1) => dealt.gf.Sum.add_loop1.body own iter1 self1
      a1 b1)
    (iter, self, a, b)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::add]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Sum.add
  (self : dealt.gf.Sum) (a : dealt.gf.Big) (b : dealt.gf.Big) :
  Result dealt.gf.Sum
  := do
  let own := Array.repeat 5#usize 0#u128
  let (self1, a1, b1, own1) ←
    dealt.gf.Sum.add_loop0 { start := 0#usize, «end» := dealt.gf.SMALL } self a
      b own
  dealt.gf.Sum.add_loop1 { start := 0#usize, «end» := dealt.gf.SMALL } self1 a1
    b1 own1

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::reduce]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Sum.reduce_loop0.body
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (p : Array Std.U128 9#usize) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (Array Std.U128 9#usize)) (Array Std.U128 9#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done p)
  | some k =>
    let i ← Array.index_usize p k
    let i1 ← k - 5#usize
    let i2 ← Array.index_usize p i1
    let i3 ← lift (i2 ^^^ i)
    let p1 ← Array.update p i1 i3
    let i4 ← Array.index_usize p1 k
    let i5 ← k - 3#usize
    let i6 ← Array.index_usize p1 i5
    let i7 ← lift (i6 ^^^ i4)
    let a ← Array.update p1 i5 i7
    ok (cont (iter1, a))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::reduce]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Sum.reduce_loop0
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (p : Array Std.U128 9#usize) :
  Result (Array Std.U128 9#usize)
  := do
  loop
    (fun (iter1, p1) => dealt.gf.Sum.reduce_loop0.body iter1 p1)
    (iter, p)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::reduce]: loop body 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Sum.reduce_loop1.body
  (p : Array Std.U128 9#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize p c
    let i1 ← i >>> dealt.gf.DEGREE
    let high ← lift (UScalar.cast .U64 i1)
    let i2 ← Array.index_usize p c
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← dealt.gf.PLANE
    let i5 ← lift (i3 &&& i4)
    let i6 ← lift (i5 ^^^ high)
    let i7 ← high <<< 1#i32
    let i8 ← lift (i6 ^^^ i7)
    let i9 ← high <<< 3#i32
    let i10 ← lift (i8 ^^^ i9)
    let i11 ← high <<< 6#i32
    let once ← lift (i10 ^^^ i11)
    let high1 ← once >>> dealt.gf.DEGREE
    let i12 ← dealt.gf.PLANE
    let i13 ← lift (once &&& i12)
    let i14 ← lift (i13 ^^^ high1)
    let i15 ← high1 <<< 1#i32
    let i16 ← lift (i14 ^^^ i15)
    let i17 ← high1 <<< 3#i32
    let i18 ← lift (i16 ^^^ i17)
    let i19 ← high1 <<< 6#i32
    let i20 ← lift (i18 ^^^ i19)
    let a ← Array.update out c i20
    ok (cont (iter1, a))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::reduce]: loop 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Sum.reduce_loop1
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U128 9#usize)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1) => dealt.gf.Sum.reduce_loop1.body p iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Sum}::reduce]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Sum.reduce (self : dealt.gf.Sum) : Result dealt.gf.Big := do
  let i ← 2#usize * dealt.gf.SMALL
  let i1 ← i - 1#usize
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := dealt.gf.SMALL, «end» := i1 }
  let p ← dealt.gf.Sum.reduce_loop0 iter self
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    dealt.gf.Sum.reduce_loop1 { start := 0#usize, «end» := dealt.gf.SMALL } p
      out
  ok out1

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::ZERO]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.gf.Big.ZERO : dealt.gf.Big := let a := Array.repeat 5#usize 0#u64
                                                            a

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::ONE]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.gf.Big.ONE : dealt.gf.Big :=
  Array.make 5#usize [ 1#u64, 0#u64, 0#u64, 0#u64, 0#u64 ]

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::small]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Big.small_loop.body
  (a : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← a >>> c
    let i1 ← lift (i &&& 1#u8)
    let i2 ← lift (UScalar.cast .U64 i1)
    let a1 ← Array.update out c i2
    ok (cont (iter1, a1))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::small]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Big.small_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U8)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1) => dealt.gf.Big.small_loop.body a iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::small]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.small (a : Std.U8) : Result dealt.gf.Big := do
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    dealt.gf.Big.small_loop { start := 0#usize, «end» := dealt.gf.SMALL } a out
  ok out1

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of]: loop body 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Big.of_loop0_loop0.body
  (v : Slice Std.U8) (z : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Slice.index_usize v z
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u8)
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← i3 <<< z
    let i5 ← Array.index_usize out c
    let i6 ← lift (i5 ||| i4)
    let a ← Array.update out c i6
    ok (cont (iter1, a))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of]: loop 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Big.of_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U8)
  (out : Array Std.U64 5#usize) (z : Std.Usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1) => dealt.gf.Big.of_loop0_loop0.body v z iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Big.of_loop0.body
  (v : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some z =>
    let out1 ←
      dealt.gf.Big.of_loop0_loop0 { start := 0#usize, «end» := dealt.gf.SMALL }
        v out z
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Big.of_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U8)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1) => dealt.gf.Big.of_loop0.body v iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.of (v : Slice Std.U8) : Result dealt.gf.Big := do
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    dealt.gf.Big.of_loop0 { start := 0#usize, «end» := dealt.gf.DEGREE } v out
  ok out1

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::plus]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.plus
  (self : dealt.gf.Big) (b : dealt.gf.Big) : Result dealt.gf.Big := do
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
  let i12 ← Array.index_usize self 4#usize
  let i13 ← Array.index_usize b 4#usize
  let i14 ← lift (i12 ^^^ i13)
  ok (Array.make 5#usize [ i2, i5, i8, i11, i14 ])

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::scale]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.scale
  (self : dealt.gf.Big) (a : Std.U8) : Result dealt.gf.Big := do
  let a1 ← dealt.gf.scale self a
  ok a1

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::times_small]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Big.times_small_loop.body
  (a : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (masks : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done masks)
  | some c =>
    let i ← a >>> c
    let i1 ← lift (i &&& 1#u8)
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← core.num.U64.wrapping_neg i2
    let i4 ← core.hint.black_box i3
    let a1 ← Array.update masks c i4
    ok (cont (iter1, a1))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::times_small]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Big.times_small_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U8)
  (masks : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, masks1) => dealt.gf.Big.times_small_loop.body a iter1 masks1)
    (iter, masks)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::times_small]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.times_small
  (self : dealt.gf.Big) (a : Std.U8) : Result dealt.gf.Big := do
  let masks := Array.repeat 5#usize 0#u64
  let masks1 ←
    dealt.gf.Big.times_small_loop { start := 0#usize, «end» := dealt.gf.SMALL }
      a masks
  let a1 ← dealt.gf.times self masks1
  ok a1

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::times]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.times
  (self : dealt.gf.Big) (b : dealt.gf.Big) : Result dealt.gf.Big := do
  let sum ← dealt.gf.Sum.add dealt.gf.Sum.ZERO self b
  dealt.gf.Sum.reduce sum

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::encode]: loop body 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Big.encode_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) (bits : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
    ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize))
  := do
  if bits >= 8#usize
  then
    let i ← lift (UScalar.cast .U8 held)
    let out1 ← alloc.vec.Vec.push out i
    let held1 ← held >>> 8#i32
    let bits1 ← bits - 8#usize
    ok (cont (out1, held1, bits1))
  else ok (done (out, held, bits))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::encode]: loop 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Big.encode_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) (bits : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize)
  := do
  loop
    (fun (out1, held1, bits1) => dealt.gf.Big.encode_loop0_loop0.body out1
      held1 bits1)
    (out, held, bits)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::encode]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Big.encode_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : dealt.gf.Big)
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.gf.Big ×
    (alloc.vec.Vec Std.U8) × Std.U128 × Std.Usize) ((alloc.vec.Vec Std.U8) ×
    Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held))
  | some c =>
    let i ← Array.index_usize self c
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← i1 <<< bits
    let held1 ← lift (held ||| i2)
    let bits1 ← bits + dealt.gf.DEGREE
    let (out1, held2, bits2) ← dealt.gf.Big.encode_loop0_loop0 out held1 bits1
    ok (cont (iter1, self, out1, held2, bits2))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::encode]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Big.encode_loop0
  (iter : core.ops.range.Range Std.Usize) (self : dealt.gf.Big)
  (out : alloc.vec.Vec Std.U8) (held : Std.U128) (bits : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Std.U128)
  := do
  loop
    (fun (iter1, self1, out1, held1, bits1) => dealt.gf.Big.encode_loop0.body
      iter1 self1 out1 held1 bits1)
    (iter, self, out, held, bits)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::encode]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.encode
  (self : dealt.gf.Big) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (out1, held) ←
    dealt.gf.Big.encode_loop0 { start := 0#usize, «end» := dealt.gf.SMALL }
      self out 0#u128 0#usize
  let i ← lift (UScalar.cast .U8 held)
  alloc.vec.Vec.push out1 i

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of_stream]: loop body 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Big.of_stream_loop0_loop0.body
  (b : Array Std.U8 32#usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (word : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done word)
  | some i =>
    let i1 ← «at» / 8#usize
    let i2 ← i1 + i
    if i2 < dealt.gf.BYTES
    then
      let i3 ← «at» / 8#usize
      let i4 ← i3 + i
      let i5 ← Array.index_usize b i4
      let i6 ← lift (UScalar.cast .U64 i5)
      let i7 ← 8#usize * i
      let i8 ← i6 <<< i7
      let word1 ← lift (word ||| i8)
      ok (cont (iter1, word1))
    else ok (cont (iter1, word))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of_stream]: loop 1:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Big.of_stream_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 32#usize)
  («at» : Std.Usize) (word : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, word1) => dealt.gf.Big.of_stream_loop0_loop0.body b «at» iter1
      word1)
    (iter, word)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of_stream]: loop body 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.gf.Big.of_stream_loop0.body
  (b : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let «at» ← dealt.gf.DEGREE * c
    let word ←
      dealt.gf.Big.of_stream_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        b «at» 0#u64
    let i ← «at» % 8#usize
    let i1 ← word >>> i
    let i2 ← dealt.gf.PLANE
    let i3 ← lift (i1 &&& i2)
    let a ← Array.update out c i3
    ok (cont (iter1, a))

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of_stream]: loop 0:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.gf.Big.of_stream_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 32#usize)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1) => dealt.gf.Big.of_stream_loop0.body b iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::of_stream]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.of_stream
  (b : Array Std.U8 32#usize) : Result dealt.gf.Big := do
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    dealt.gf.Big.of_stream_loop0 { start := 0#usize, «end» := dealt.gf.SMALL }
      b out
  ok out1

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::decode]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.decode
  (b : Array Std.U8 32#usize) : Result (Option dealt.gf.Big) := do
  let i ← dealt.gf.BYTES - 1#usize
  let i1 ← Array.index_usize b i
  let i2 ← i1 >>> 7#i32
  if i2 = 0#u8
  then let b1 ← dealt.gf.Big.of_stream b
       ok (some b1)
  else ok none

/-- [glaze_helped::dealt::gf::{glaze_helped::dealt::gf::Big}::draw]:
    Source: 'glaze/helped/src/dealt/gf.rs' -/
def _root_.glaze_helped.dealt.gf.Big.draw
  (s : mldsa.keccak.Stream) : Result (dealt.gf.Big × mldsa.keccak.Stream) := do
  let a := Array.repeat 32#usize 0#u8
  let b ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let (s1, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let a2 := index_mut_back s3
  let b1 := deref_mut_back a2
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let b2 ← dealt.gf.Big.of_stream a3
  ok (b2, s2)

end glaze_helped
