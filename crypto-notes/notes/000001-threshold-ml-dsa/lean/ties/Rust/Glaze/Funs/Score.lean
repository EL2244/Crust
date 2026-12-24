-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Fixed
import Rust.Glaze.Funs.Latent
import Rust.Glaze.Funs.Normal
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.Ring
import Rust.Glaze.Funs.Rotation
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::score::pad]: loop body 0:
    Source: 'glaze/core/src/score.rs' -/
@[rust_loop_body]
def _root_.glaze.score.pad_loop.body
  (kc : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) (n2 : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize) × Std.I128) ((Array Std.I64 256#usize) × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, n2))
  | some i =>
    let i1 ← Array.index_usize kc i
    let a ← Array.update out i i1
    let i2 ← Array.index_usize kc i
    let i3 ← lift (IScalar.cast .I128 i2)
    let i4 ← Array.index_usize kc i
    let i5 ← lift (IScalar.cast .I128 i4)
    let i6 ← i3 * i5
    let n21 ← n2 + i6
    ok (cont (iter1, a, n21))

/-- [glaze::score::pad]: loop 0:
    Source: 'glaze/core/src/score.rs' -/
@[rust_loop]
def _root_.glaze.score.pad_loop
  (iter : core.ops.range.Range Std.Usize) (kc : Array Std.I64 256#usize)
  (out : Array Std.I64 256#usize) (n2 : Std.I128) :
  Result ((Array Std.I64 256#usize) × Std.I128)
  := do
  loop
    (fun (iter1, out1, n21) => score.pad_loop.body kc iter1 out1 n21)
    (iter, out, n2)

/-- [glaze::score::pad]:
    Source: 'glaze/core/src/score.rs' -/
def _root_.glaze.score.pad
  (kappa : Array Std.I64 256#usize) (c : Array Std.I64 256#usize) (b : Std.I64)
  :
  Result (Option ((Array Std.I64 256#usize) × Std.I64))
  := do
  let kc ← ring.mul_sparse c kappa
  let out := Array.repeat 256#usize 0#i64
  let (out1, n2) ←
    score.pad_loop { start := 0#usize, «end» := ring.N } kc out 0#i128
  let i ← lift (IScalar.cast .I128 b)
  let i1 ← lift (IScalar.cast .I128 b)
  let i2 ← i * i1
  let room ← i2 - n2
  let b1 ← ct.open core.core.marker.CopyBool (room < 0#i128)
  if b1
  then ok none
  else
    let i3 ← lift (IScalar.hcast .U128 room)
    let i4 ← fixed.isqrt i3
    let i5 ← lift (UScalar.hcast .I64 i4)
    ok (some (out1, i5))

/-- [glaze::score::padded]: loop body 0:
    Source: 'glaze/core/src/score.rs' -/
@[rust_loop_body]
def _root_.glaze.score.padded_loop.body
  (kc : Array Std.I64 256#usize) (latent1 : latent.Latent)
  (iter : core.ops.range.Range Std.Usize) (n2 : Std.I128) (dot : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128 × Std.I128)
    (latent.Latent × Std.I128 × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (latent1, n2, dot))
  | some i =>
    let i1 ← Array.index_usize kc i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← Array.index_usize kc i
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← i2 * i4
    let n21 ← n2 + i5
    let i6 ← Array.index_usize kc i
    let i7 ← lift (IScalar.cast .I128 i6)
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
        latent1.g i
    let i9 ← fixed.times i7 i8
    let dot1 ← dot + i9
    ok (cont (iter1, n21, dot1))

/-- [glaze::score::padded]: loop 0:
    Source: 'glaze/core/src/score.rs' -/
@[rust_loop]
def _root_.glaze.score.padded_loop
  (iter : core.ops.range.Range Std.Usize) (kc : Array Std.I64 256#usize)
  (latent1 : latent.Latent) (n2 : Std.I128) (dot : Std.I128) :
  Result (latent.Latent × Std.I128 × Std.I128)
  := do
  loop
    (fun (iter1, n21, dot1) => score.padded_loop.body kc latent1 iter1 n21
      dot1)
    (iter, n2, dot)

/-- [glaze::score::padded]:
    Source: 'glaze/core/src/score.rs' -/
def _root_.glaze.score.padded
  (d : params.Derived) (kc : Array Std.I64 256#usize) (b : Std.I64)
  (latent1 : latent.Latent) :
  Result Std.I128
  := do
  let (latent2, n2, dot) ←
    score.padded_loop { start := 0#usize, «end» := ring.N } kc latent1 0#i128
      0#i128
  let i ← lift (IScalar.cast .I128 b)
  let i1 ← lift (IScalar.cast .I128 b)
  let b2 ← i * i1
  let i2 ← b2 - n2
  let i3 ← lift (IScalar.hcast .U128 i2)
  let i4 ← 2#u32 * latent.BITS
  let i5 ← i4 - 128#u32
  let i6 ← i3 <<< i5
  let i7 ← fixed.isqrt_wide i6 0#u128
  let root ← lift (UScalar.hcast .I128 i7)
  let i8 ← b2 <<< 32#i32
  let i9 ← params.INVERSE_BITS + 32#u32
  let i10 ← i9 + 1#u32
  let i11 ← i10 - latent.BITS
  let half ← fixed.mul_shift i8 d.inverse_scale i11
  let i12 ← rotation.DIM - 1#usize
  let i13 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
      latent2.g i12
  let i14 ← fixed.mul_shift root i13 latent.BITS
  let i15 ← dot + i14
  let sum ← i15 + half
  let i16 ← fixed.mul_shift sum d.inverse_scale params.INVERSE_BITS
  -. i16

/-- [glaze::score::UNIT_BITS]
    Source: 'glaze/core/src/score.rs' -/
@[global_simps, irreducible] def _root_.glaze.score.UNIT_BITS : Std.U32 := 56#u32

/-- [glaze::score::in_units::FINE]
    Source: 'glaze/core/src/score.rs' -/
@[global_simps, irreducible]
def _root_.glaze.score.in_units.FINE : Result Std.U32 := latent.BITS + params.DITHER_LOG2

/-- [glaze::score::in_units]:
    Source: 'glaze/core/src/score.rs' -/
def _root_.glaze.score.in_units (theta : Std.I128) (z : Std.I128) : Result Std.I128 := do
  let i ← theta <<< params.DITHER_LOG2
  let i1 ← i + z
  let i2 ← 2#u32 * params.DITHER_LOG2
  let i3 ← score.in_units.FINE
  let i4 ← i3 - i2
  let i5 ← i4 - 1#u32
  let i6 ← 1#i128 <<< i5
  let sum ← i1 - i6
  let i7 ← score.in_units.FINE
  let i8 ← i7 + params.NAT_BITS
  let i9 ← i8 - score.UNIT_BITS
  fixed.mul_shift sum params.UNITS_PER_NAT i9

/-- [glaze::score::dithered]:
    Source: 'glaze/core/src/score.rs' -/
def _root_.glaze.score.dithered
  (dr : draw.Draw) (theta : Std.I128) : Result (Std.I64 × draw.Draw) := do
  let (i, dr1) ← normal.standard dr
  let i1 ← score.in_units theta i
  let i2 ← score.UNIT_BITS - 1#u32
  let i3 ← 1#i128 <<< i2
  let i4 ← i1 + i3
  let i5 ← i4 >>> score.UNIT_BITS
  let i6 ← lift (IScalar.cast .I64 i5)
  ok (i6, dr1)

end glaze
