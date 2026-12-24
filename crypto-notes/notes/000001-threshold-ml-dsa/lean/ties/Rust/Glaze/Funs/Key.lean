-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.CoreSrcTuple
import Rust.Glaze.Funs.Fixed
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.Quick
import Rust.Glaze.Funs.Ring
import Rust.Glaze.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::check::HALF]
    Source: 'glaze/core/src/check.rs' -/
@[global_simps, irreducible]
def _root_.glaze.check.HALF : Result Std.Usize := ring.N / 2#usize

/-- [glaze::check::cosines]: loop body 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.cosines_loop.body
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I128 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    512#usize)) (Array Std.I128 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← lift (UScalar.hcast .I128 i)
    let i2 ← i1 <<< 39#i32
    let (i3, _) ← quick.cos_sin i2
    let a ← Array.update c i i3
    ok (cont (iter1, a))

/-- [glaze::check::cosines]: loop 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.cosines_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I128 512#usize) :
  Result (Array Std.I128 512#usize)
  := do
  loop
    (fun (iter1, c1) => check.cosines_loop.body iter1 c1)
    (iter, c)

/-- [glaze::check::cosines]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.cosines : Result (Array Std.I128 512#usize) := do
  let c := Array.repeat 512#usize 0#i128
  let i ← 2#usize * ring.N
  check.cosines_loop { start := 0#usize, «end» := i } c

/-- [glaze::check::at]: loop body 1:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.at_loop0_loop0.body
  (p : Array Std.I128 128#usize) (c : Array Std.I128 512#usize) (z : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← Array.index_usize p t
    let i1 ← 2#usize * z
    let i2 ← i1 + 1#usize
    let i3 ← t * i2
    let i4 ← 2#usize * ring.N
    let i5 ← i3 % i4
    let i6 ← Array.index_usize c i5
    let i7 ← fixed.times i i6
    let sum1 ← sum + i7
    ok (cont (iter1, sum1))

/-- [glaze::check::at]: loop 1:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.at_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I128 128#usize)
  (c : Array Std.I128 512#usize) (z : Std.Usize) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => check.at_loop0_loop0.body p c z iter1 sum1)
    (iter, sum)

/-- [glaze::check::at]: loop body 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.at_loop0.body
  (p : Array Std.I128 128#usize) (c : Array Std.I128 512#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some z =>
    let i ← check.HALF
    let sum ←
      check.at_loop0_loop0 { start := 1#usize, «end» := i } p c z 0#i128
    let i1 ← Array.index_usize p 0#usize
    let i2 ← i1 <<< 48#i32
    let i3 ← 2#i128 * sum
    let i4 ← i2 + i3
    let a ← Array.update out z i4
    ok (cont (iter1, a))

/-- [glaze::check::at]: loop 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.at_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I128 128#usize)
  (c : Array Std.I128 512#usize) (out : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, out1) => check.at_loop0.body p c iter1 out1)
    (iter, out)

/-- [glaze::check::at]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.at
  (p : Array Std.I128 128#usize) (c : Array Std.I128 512#usize) :
  Result (Array Std.I128 128#usize)
  := do
  let out := Array.repeat 128#usize 0#i128
  let i ← check.HALF
  check.at_loop0 { start := 0#usize, «end» := i } p c out

/-- [glaze::key::draw_variances]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.draw_variances
  (d : params.Derived) : Result (Array (Std.I64 × Std.I64) 2#usize) := do
  let r2 ← 16#i64 * 16#i64
  let (i, i1) := d.var1
  let i2 ← r2 * i1
  let i3 ← i - i2
  let (i4, i5) := d.var2
  let i6 ← r2 * i5
  let i7 ← i4 - i6
  ok (Array.make 2#usize [ (i3, i1), (i7, i5) ])

/-- [glaze::key::SMOOTHING]
    Source: 'glaze/core/src/key.rs' -/
@[global_simps, irreducible] def _root_.glaze.key.SMOOTHING : Std.I64 := 1200#i64

/-- [glaze::check::cover]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.cover (d : params.Derived) : Result Std.I128 := do
  let v ← key.draw_variances d
  let i ← params.Format.smoothing d.format
  let c ← lift (IScalar.cast .I128 i)
  let i1 ← key.SMOOTHING * key.SMOOTHING
  let i2 ← lift (IScalar.cast .I128 i1)
  let (_, i3) ← Array.index_usize v 1#usize
  let i4 ← lift (IScalar.cast .I128 i3)
  let i5 ← i2 * i4
  let (i6, _) ← Array.index_usize v 1#usize
  let i7 ← lift (IScalar.cast .I128 i6)
  let i8 ← fixed.ONE
  let second ← fixed.mul_div i5 i8 i7
  let i9 ← 32#i128 * c
  let i10 ← i9 * c
  let (_, i11) ← Array.index_usize v 0#usize
  let i12 ← lift (IScalar.cast .I128 i11)
  let i13 ← i10 * i12
  let (i14, _) ← Array.index_usize v 0#usize
  let i15 ← lift (IScalar.cast .I128 i14)
  let i16 ← fixed.ONE
  let first ← fixed.mul_div i13 i16 i15
  let i17 ← core.cmp.Ord.max.trait_default core.cmp.OrdI128 first second
  let i18 ← fixed.ONE
  let i19 ← i18 - i17
  let i20 ← fixed.ONE
  fixed.div i20 i19

/-- [glaze::check::long]: loop body 1:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.long_loop0_loop0.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v j
    let i1 ← Array.index_usize a i
    let i2 ← 1#i64 <<< 21#i32
    let i3 ← i2 - 1#i64
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let i5 ← lift (IScalar.hcast .U64 i4)
    let i6 ← 1#u64 <<< 22#i32
    let i7 ← i6 - 1#u64
    let i8 ← lift (IScalar.cast_fromBool .I64 (i5 >= i7))
    let over1 ← lift («over» ||| i8)
    ok (cont (iter1, over1))

/-- [glaze::check::long]: loop 1:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.long_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) («over» : Std.I64)
  (j : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, over1) => check.long_loop0_loop0.body v j iter1 over1)
    (iter, «over»)

/-- [glaze::check::long]: loop body 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.long_loop0.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) («over» : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some j =>
    let over1 ←
      check.long_loop0_loop0 { start := 0#usize, «end» := ring.N } v «over» j
    ok (cont (iter1, over1))

/-- [glaze::check::long]: loop 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.long_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) («over» : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, over1) => check.long_loop0.body v iter1 over1)
    (iter, «over»)

/-- [glaze::check::long]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.long (rest : key.Rest) : Result Bool := do
  let i := alloc.vec.Vec.len rest.x
  let «over» ← check.long_loop0 { start := 0#usize, «end» := i } rest.x 0#i64
  ok («over» != 0#i64)

/-- [glaze::check::narrow]: loop body 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.narrow_loop.body
  (kappa : Array Std.I128 128#usize) (iter : core.ops.range.Range Std.Usize)
  (half : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done half)
  | some t =>
    let i ← Array.index_usize kappa t
    let i1 ← lift (IScalar.cast .I64 i)
    let a ← Array.update half t i1
    ok (cont (iter1, a))

/-- [glaze::check::narrow]: loop 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.narrow_loop
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I128 128#usize)
  (half : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, half1) => check.narrow_loop.body kappa iter1 half1)
    (iter, half)

/-- [glaze::check::narrow]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.narrow
  (kappa : Array Std.I128 128#usize) : Result (Array Std.I64 128#usize) := do
  let half := Array.repeat 128#usize 0#i64
  let i ← check.HALF
  check.narrow_loop { start := 0#usize, «end» := i } kappa half

/-- [glaze::check::{impl core::ops::drop::Drop for glaze::check::Steps}::drop]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.Steps.Insts.CoreOpsDropDrop.drop
  (self : check.Steps) : Result check.Steps := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.upper
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.target
  ok { upper := a, target := a1 }

/-- Trait implementation: [glaze::check::{impl core::ops::drop::Drop for glaze::check::Steps}]
    Source: 'glaze/core/src/check.rs' -/
@[reducible]
def _root_.glaze.check.Steps.Insts.CoreOpsDropDrop : core.ops.drop.Drop check.Steps := {
  drop := check.Steps.Insts.CoreOpsDropDrop.drop
}

/-- [glaze::key::over_pad]: loop body 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.over_pad_loop0.body
  (kappa : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (m2 : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done m2)
  | some i =>
    let i1 ← Array.index_usize kappa i
    let i2 ← Array.index_usize kappa i
    let i3 ← i1 * i2
    let m21 ← m2 + i3
    ok (cont (iter1, m21))

/-- [glaze::key::over_pad]: loop 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.over_pad_loop0
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I64 256#usize)
  (m2 : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, m21) => key.over_pad_loop0.body kappa iter1 m21)
    (iter, m2)

/-- [glaze::key::over_pad]: loop body 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.over_pad_loop1.body
  (k2 : Array Std.I128 256#usize) (iter : core.ops.range.Range Std.Usize)
  (var : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done var)
  | some i =>
    let i1 ← Array.index_usize k2 i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (IScalar.cast .I128 i2)
    let i4 ← Array.index_usize k2 i
    let i5 ← lift (IScalar.cast .I64 i4)
    let i6 ← lift (IScalar.cast .I128 i5)
    let i7 ← i3 * i6
    let var1 ← var + i7
    ok (cont (iter1, var1))

/-- [glaze::key::over_pad]: loop 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.over_pad_loop1
  (iter : core.ops.range.Range Std.Usize) (k2 : Array Std.I128 256#usize)
  (var : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, var1) => key.over_pad_loop1.body k2 iter1 var1)
    (iter, var)

/-- [glaze::key::over_pad]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.over_pad
  (d : params.Derived) (kappa : Array Std.I64 256#usize) : Result Bool := do
  let i ← params.Format.tau d.format
  let tau ← lift (UScalar.hcast .I64 i)
  let spread ← params.Format.spread_hundredths d.format
  let m2 ← key.over_pad_loop0 { start := 0#usize, «end» := ring.N } kappa 0#i64
  let k2 ← ring.mul_ints kappa kappa
  let i1 ← lift (IScalar.cast .I128 m2)
  let i2 ← lift (IScalar.cast .I128 m2)
  let i3 ← i1 * i2
  let var ← -. i3
  let var1 ← key.over_pad_loop1 { start := 0#usize, «end» := ring.N } k2 var
  let i4 ← d.b * d.b
  let i5 ← tau * m2
  let i6 ← i4 - i5
  let room ← 100#i64 * i6
  let i7 ← spread * spread
  let spread2 ← lift (IScalar.cast .I128 i7)
  let i8 ← fixed.times spread2 var1
  let i9 ← lift (IScalar.cast .I128 room)
  let i10 ← lift (IScalar.cast .I128 room)
  let i11 ← i9 * i10
  ok ((room < 0#i64) || (i8 > i11))

/-- [glaze::key::self_adjoint]: loop body 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.self_adjoint_loop.body
  (half : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (kappa : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kappa)
  | some t =>
    let i ← Array.index_usize half t
    let kappa1 ← Array.update kappa t i
    let i1 ← Array.index_usize half t
    let i2 ← ring.N - t
    let i3 ← -. i1
    let a ← Array.update kappa1 i2 i3
    ok (cont (iter1, a))

/-- [glaze::key::self_adjoint]: loop 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.self_adjoint_loop
  (iter : core.ops.range.Range Std.Usize) (half : Array Std.I64 128#usize)
  (kappa : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, kappa1) => key.self_adjoint_loop.body half iter1 kappa1)
    (iter, kappa)

/-- [glaze::key::self_adjoint]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.self_adjoint
  (half : Array Std.I64 128#usize) : Result (Array Std.I64 256#usize) := do
  let kappa := Array.repeat 256#usize 0#i64
  let i ← Array.index_usize half 0#usize
  let a ← Array.update kappa 0#usize i
  let i1 ← ring.N / 2#usize
  key.self_adjoint_loop { start := 1#usize, «end» := i1 } half a

/-- [glaze::key::weigh_three]: loop body 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.weigh_three_loop0_loop0.body
  (s : Array (Array Std.I128 256#usize) 3#usize)
  (v : Array (Std.I64 × Std.I64) 3#usize) (div : Std.I128) (unit : Std.I128)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let a ← Array.index_usize s p
    let i1 ← Array.index_usize a i
    let (_, i2) ← Array.index_usize v p
    let i3 ← lift (IScalar.cast .I128 i2)
    let i4 ← i3 * unit
    let (i5, _) ← Array.index_usize v p
    let i6 ← lift (IScalar.cast .I128 i5)
    let i7 ← i6 * div
    let i8 ← fixed.mul_div i1 i4 i7
    let i9 ← Array.index_usize out i
    let i10 ← i9 + i8
    let a1 ← Array.update out i i10
    ok (cont (iter1, a1))

/-- [glaze::key::weigh_three]: loop 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.weigh_three_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.I128 256#usize) 3#usize)
  (v : Array (Std.I64 × Std.I64) 3#usize) (div : Std.I128) (unit : Std.I128)
  (out : Array Std.I128 256#usize) (i : Std.Usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => key.weigh_three_loop0_loop0.body s v div unit i iter1
      out1)
    (iter, out)

/-- [glaze::key::weigh_three]: loop body 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.weigh_three_loop0.body
  (s : Array (Array Std.I128 256#usize) 3#usize)
  (v : Array (Std.I64 × Std.I64) 3#usize) (div : Std.I128) (unit : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      key.weigh_three_loop0_loop0 { start := 0#usize, «end» := 3#usize } s v
        div unit out i
    ok (cont (iter1, out1))

/-- [glaze::key::weigh_three]: loop 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.weigh_three_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.I128 256#usize) 3#usize)
  (v : Array (Std.I64 × Std.I64) 3#usize) (div : Std.I128) (unit : Std.I128)
  (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => key.weigh_three_loop0.body s v div unit iter1 out1)
    (iter, out)

/-- [glaze::key::weigh_three]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.weigh_three
  (s : Array (Array Std.I128 256#usize) 3#usize)
  (v : Array (Std.I64 × Std.I64) 3#usize) (div : Std.I128) (unit : Std.I128) :
  Result (Array Std.I128 256#usize)
  := do
  let out := Array.repeat 256#usize 0#i128
  key.weigh_three_loop0 { start := 0#usize, «end» := ring.N } s v div unit out

/-- [glaze::key::part_sums]: loop body 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.part_sums_loop0_loop0.body
  (part : Std.Usize) (p : Array Std.I128 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.I128 256#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.I128 256#usize) 2#usize)) (Array (Array Std.I128 256#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize p i
    let a ← Array.index_usize s part
    let i2 ← Array.index_usize a i
    let i3 ← i2 + i1
    let (a1, index_mut_back) ← Array.index_mut_usize s part
    let a2 ← Array.update a1 i i3
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [glaze::key::part_sums]: loop 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.part_sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.I128 256#usize) 2#usize) (part : Std.Usize)
  (p : Array Std.I128 256#usize) :
  Result (Array (Array Std.I128 256#usize) 2#usize)
  := do
  loop
    (fun (iter1, s1) => key.part_sums_loop0_loop0.body part p iter1 s1)
    (iter, s)

/-- [glaze::key::part_sums]: loop body 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.part_sums_loop0.body
  (l : Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (y : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.I128 256#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    Std.I128 256#usize) 2#usize)) (Array (Array Std.I128 256#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some j =>
    let part ← if j < l
               then ok 0#usize
               else ok 1#usize
    let a ← Slice.index_usize y j
    let a1 ← Slice.index_usize x j
    let a2 ← ring.adjoint_int a1
    let p ← ring.mul_ints a a2
    let s1 ←
      key.part_sums_loop0_loop0 { start := 0#usize, «end» := ring.N } s part p
    ok (cont (iter1, s1))

/-- [glaze::key::part_sums]: loop 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.part_sums_loop0
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize)
  (x : Slice (Array Std.I64 256#usize)) (y : Slice (Array Std.I64 256#usize))
  (s : Array (Array Std.I128 256#usize) 2#usize) :
  Result (Array (Array Std.I128 256#usize) 2#usize)
  := do
  loop
    (fun (iter1, s1) => key.part_sums_loop0.body l x y iter1 s1)
    (iter, s)

/-- [glaze::key::part_sums]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.part_sums
  (l : Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (y : Slice (Array Std.I64 256#usize)) :
  Result (Array (Array Std.I128 256#usize) 2#usize)
  := do
  let a := Array.repeat 256#usize 0#i128
  let s := Array.repeat 2#usize a
  let i := Slice.len x
  key.part_sums_loop0 { start := 0#usize, «end» := i } l x y s

/-- [glaze::key::three_sums]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.three_sums
  (l : Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (y : Slice (Array Std.I64 256#usize)) :
  Result (Array (Array Std.I128 256#usize) 3#usize)
  := do
  let i ← l + 1#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I64 256#usize)) x { «end» := i }
  let i1 ← l + 1#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (Array Std.I64 256#usize)) y { «end» := i1 }
  let two ← key.part_sums l s s1
  let i2 ← l + 1#usize
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
      256#usize)) x { start := i2 }
  let i3 ← l + 1#usize
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice (Array Std.I64
      256#usize)) y { start := i3 }
  let last ← key.part_sums 0#usize s2 s3
  let a ← Array.index_usize two 0#usize
  let a1 ← Array.index_usize two 1#usize
  let a2 ← Array.index_usize last 1#usize
  ok (Array.make 3#usize [ a, a1, a2 ])

/-- [glaze::key::three_variances]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.three_variances
  (d : params.Derived) : Result (Array (Std.I64 × Std.I64) 3#usize) := do
  let two ← key.draw_variances d
  let p ← Array.index_usize two 0#usize
  let (i, i1) := d.var0
  let i2 ← 16#i64 * 16#i64
  let i3 ← i2 * i1
  let i4 ← i - i3
  let p1 ← Array.index_usize two 1#usize
  ok (Array.make 3#usize [ p, (i4, i1), p1 ])

/-- [glaze::key::SCALE_MAX]
    Source: 'glaze/core/src/key.rs' -/
@[global_simps, irreducible] def _root_.glaze.key.SCALE_MAX : Std.I64 := 2520#i64

/-- [glaze::key::KAPPA_MAX]
    Source: 'glaze/core/src/key.rs' -/
@[global_simps, irreducible]
def _root_.glaze.key.KAPPA_MAX : Result Std.I64 := do let i ← 729#i64 - 1#i64
                                                      i / 2#i64

/-- [glaze::key::KAPPA_ZERO_MAX]
    Source: 'glaze/core/src/key.rs' -/
@[global_simps, irreducible]
def _root_.glaze.key.KAPPA_ZERO_MAX : Result Std.I64 := do
  let i ← 59049#i64 - 1#i64
  i / 2#i64

/-- [glaze::check::program]: loop body 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.program_loop0.body
  (g : Array Std.I128 128#usize) (iter : core.ops.range.Range Std.Usize)
  (squares : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done squares)
  | some t =>
    let i ← Array.index_usize g t
    let i1 ← Array.index_usize g t
    let i2 ← fixed.times i i1
    let squares1 ← squares + i2
    ok (cont (iter1, squares1))

/-- [glaze::check::program]: loop 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.program_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Array Std.I128 128#usize)
  (squares : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, squares1) => check.program_loop0.body g iter1 squares1)
    (iter, squares)

/-- [glaze::check::program]: loop body 1:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.program_loop1.body
  (i : Std.I128) (inv : Std.I128) (values : Array Std.I128 128#usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some z =>
    let i1 ← Array.index_usize values z
    let i2 ← i1 >>> 48#i32
    let i3 ← fixed.mul i2 inv
    let i4 ← 1#i128 <<< 44#i32
    let square ← fixed.larger i3 i4
    let i5 ← i >>> 20#i32
    let i6 ← lift (IScalar.hcast .U128 square)
    let i7 ← i6 <<< 64#i32
    let i8 ← fixed.isqrt i7
    let i9 ← lift (UScalar.hcast .I128 i8)
    let i10 ← fixed.times i5 i9
    let i11 ← i10 >>> 76#i32
    let a1 ← Array.update a z i11
    ok (cont (iter1, a1))

/-- [glaze::check::program]: loop 1:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.program_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.I128)
  (a : Array Std.I128 128#usize) (inv : Std.I128)
  (values : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, a1) => check.program_loop1.body i inv values iter1 a1)
    (iter, a)

/-- [glaze::check::program]: loop body 3:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.program_loop2_loop0.body
  (a : Array Std.I128 128#usize) (c : Array Std.I128 512#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some z =>
    let i ← Array.index_usize a z
    let i1 ← 2#usize * z
    let i2 ← i1 + 1#usize
    let i3 ← t * i2
    let i4 ← 2#usize * ring.N
    let i5 ← i3 % i4
    let i6 ← Array.index_usize c i5
    let i7 ← fixed.times i i6
    let sum1 ← sum + i7
    ok (cont (iter1, sum1))

/-- [glaze::check::program]: loop 3:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.program_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize)
  (c : Array Std.I128 512#usize) (t : Std.Usize) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => check.program_loop2_loop0.body a c t iter1 sum1)
    (iter, sum)

/-- [glaze::check::program]: loop body 2:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.program_loop2.body
  (a : Array Std.I128 128#usize) (c : Array Std.I128 512#usize)
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kappa)
  | some t =>
    let sum ← 1#i128 <<< 86#i32
    let i ← check.HALF
    let sum1 ←
      check.program_loop2_loop0 { start := 0#usize, «end» := i } a c t sum
    let value ← sum1 >>> 87#i32
    let i1 ← key.KAPPA_MAX
    let most ← lift (IScalar.cast .I128 i1)
    let value1 ←
      if t = 0#usize
      then ok value
      else
        do
        let i2 ← -. most
        let i3 ← fixed.larger value i2
        let i4 ← -. i3
        let i5 ← -. most
        let i6 ← fixed.larger i4 i5
        -. i6
    let a1 ← Array.update kappa t value1
    ok (cont (iter1, a1))

/-- [glaze::check::program]: loop 2:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.program_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize)
  (c : Array Std.I128 512#usize) (kappa : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, kappa1) => check.program_loop2.body a c iter1 kappa1)
    (iter, kappa)

/-- [glaze::check::program]: loop body 4:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.program_loop3.body
  (a : Array Std.I128 128#usize) (values : Array Std.I128 128#usize)
  (iter : core.ops.range.Range Std.Usize) (gap : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gap)
  | some z =>
    let i ← Array.index_usize a z
    let i1 ← i <<< 16#i32
    let i2 ← Array.index_usize values z
    let i3 ← i1 - i2
    let gap1 ← fixed.larger gap i3
    ok (cont (iter1, gap1))

/-- [glaze::check::program]: loop 4:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.program_loop3
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 128#usize)
  (values : Array Std.I128 128#usize) (gap : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, gap1) => check.program_loop3.body a values iter1 gap1)
    (iter, gap)

/-- [glaze::check::program]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.program
  (d : params.Derived) (rest : key.Rest) (steps : check.Steps) :
  Result ((core.result.Result ((Array Std.I64 256#usize) × (Array Std.I128
    256#usize)) key.KeyCheck) × check.Steps)
  := do
  let i := alloc.vec.Vec.len rest.x
  let i1 ← params.Format.l d.format
  let i2 ← params.Format.k d.format
  let i3 ← i1 + i2
  if i != i3
  then ok (core.result.Result.Err key.KeyCheck.Length, steps)
  else
    if rest.scale < 1#i64
    then ok (core.result.Result.Err key.KeyCheck.Length, steps)
    else
      if rest.scale > key.SCALE_MAX
      then ok (core.result.Result.Err key.KeyCheck.Length, steps)
      else
        let b ← check.long rest
        let b1 ← ct.open core.core.marker.CopyBool b
        if b1
        then ok (core.result.Result.Err key.KeyCheck.Upper, steps)
        else
          let i4 ← params.Format.tau d.format
          let tau ← lift (UScalar.hcast .I128 i4)
          let i5 ← params.Format.spread_hundredths d.format
          let spread ← lift (IScalar.cast .I128 i5)
          let sc ← lift (IScalar.cast .I128 rest.scale)
          let i6 ← params.Format.l d.format
          let s := alloc.vec.Vec.deref rest.x
          let s1 := alloc.vec.Vec.deref rest.x
          let sums ← key.three_sums i6 s s1
          let a ← key.three_variances d
          let i7 ← sc * sc
          let i8 ← fixed.ONE
          let gamma ← key.weigh_three sums a i7 i8
          let g := Array.repeat 128#usize 0#i128
          let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut g)
          let i9 ← check.HALF
          let s3 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.I128)) gamma
              { «end» := i9 }
          let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyI128 s2 s3
          let i10 ← 2#i128 * d.half_b2
          let i11 ← 1#i128 <<< 72#i32
          let i12 ← i11 / 1000000#i128
          let i13 ← i10 - i12
          let i14 ← 1#i128 <<< 12#i32
          let i15 ← i13 - i14
          let g1 := to_slice_mut_back s4
          let i16 ← Array.index_usize g1 0#usize
          let i17 ← fixed.times tau i16
          let room ← i15 - i17
          let i18 ← Array.index_usize g1 0#usize
          let a1 ← Array.update steps.upper 0#usize i18
          let (_, index_mut_back) ← Array.index_mut_usize a1 1#usize
          let b2 ← ct.open core.core.marker.CopyBool (room < 0#i128)
          if b2
          then
            let a2 := index_mut_back room
            ok (core.result.Result.Err key.KeyCheck.Upper,
              { steps with upper := a2 })
          else
            let i19 ← check.HALF
            let squares ←
              check.program_loop0 { start := 1#usize, «end» := i19 } g1 0#i128
            let i20 ← lift (IScalar.hcast .U128 squares)
            let i21 ← 2#u128 * i20
            let i22 ← fixed.isqrt i21
            let sd ← lift (UScalar.hcast .I128 i22)
            let a2 := index_mut_back room
            let (_, index_mut_back1) ← Array.index_mut_usize a2 2#usize
            let i23 ← fixed.times spread sd
            let i24 ← fixed.times 100#i128 room
            let b3 ← ct.open core.core.marker.CopyBool (i23 > i24)
            if b3
            then
              let a3 := index_mut_back1 sd
              ok (core.result.Result.Err key.KeyCheck.Upper,
                { steps with upper := a3 })
            else
              let c ← check.cosines
              let inv ← check.cover d
              let values ← check.at g1 c
              let i25 ← check.HALF
              let a3 ←
                check.program_loop1 { start := 0#usize, «end» := i25 } 
                  d.scale steps.target inv values
              let kappa := Array.repeat 128#usize 0#i128
              let i26 ← check.HALF
              let kappa1 ←
                check.program_loop2 { start := 0#usize, «end» := i26 } a3 c
                  kappa
              let values1 ← check.at kappa1 c
              let gap ← core.num.I128.MIN + 1#i128
              let i27 ← check.HALF
              let gap1 ←
                check.program_loop3 { start := 0#usize, «end» := i27 } a3
                  values1 gap
              let i28 ← -. gap1
              let i29 ← i28 >>> 48#i32
              let i30 ← 1#i128 - i29
              let i31 ← Array.index_usize kappa1 0#usize
              let i32 ← i31 + i30
              let kappa2 ← Array.update kappa1 0#usize i32
              let a4 ← check.narrow kappa2
              let kappa3 ← key.self_adjoint a4
              let i33 ← Array.index_usize kappa3 0#usize
              let i34 ← key.KAPPA_ZERO_MAX
              let i35 ← Array.index_usize kappa3 0#usize
              let i36 ← key.KAPPA_ZERO_MAX
              let i37 ← -. i36
              let b4 ←
                ct.open core.core.marker.CopyBool ((i33 > i34) || (i35 < i37))
              if b4
              then
                let a5 := index_mut_back1 sd
                ok (core.result.Result.Err key.KeyCheck.Range,
                  { upper := a5, target := a3 })
              else
                let b5 ← key.over_pad d kappa3
                let b6 ← ct.open core.core.marker.CopyBool b5
                if b6
                then
                  let a5 := index_mut_back1 sd
                  ok (core.result.Result.Err key.KeyCheck.Pad,
                    { upper := a5, target := a3 })
                else
                  let a5 := index_mut_back1 sd
                  ok (core.result.Result.Ok (kappa3, gamma),
                    { upper := a5, target := a3 })

/-- [glaze::check::fit]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.fit
  (d : params.Derived) (rest : key.Rest) :
  Result (core.result.Result ((Array Std.I64 256#usize) × (Array Std.I128
    256#usize)) key.KeyCheck)
  := do
  let a := Array.repeat 3#usize 0#i128
  let a1 := Array.repeat 128#usize 0#i128
  let (r, _) ← check.program d rest { upper := a, target := a1 }
  ok r

/-- [glaze::check::run]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.run
  (d : params.Derived) (rest : key.Rest) (steps : check.Steps) :
  Result ((core.result.Result ((Array Std.I64 256#usize) × (Array Std.I128
    256#usize)) key.KeyCheck) × check.Steps)
  := do
  check.program d rest steps

/-- [glaze::check::within]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.within
  (x : Std.I128) (low : Std.I128) (high : Std.I128) : Result Std.I128 := do
  let i ← fixed.larger x low
  let i1 ← -. i
  let i2 ← -. high
  let i3 ← fixed.larger i1 i2
  -. i3

/-- [glaze::check::start]: loop body 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.start_loop0.body
  (a : Array Std.I128 256#usize) (most : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some t =>
    let i ← Array.index_usize a t
    let i1 ← i >>> 41#i32
    let i2 ← ring.N - t
    let i3 ← Array.index_usize a i2
    let i4 ← i3 >>> 41#i32
    let i5 ← i1 - i4
    let i6 ← -. most
    let i7 ← check.within i5 i6 most
    let a1 ← Array.update p t i7
    ok (cont (iter1, a1))

/-- [glaze::check::start]: loop 0:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.start_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 256#usize)
  (most : Std.I128) (p : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, p1) => check.start_loop0.body a most iter1 p1)
    (iter, p)

/-- [glaze::check::start]: loop body 1:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.start_loop1.body
  (root : Bool) (iter : core.ops.range.Range Std.Usize)
  (y : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some z =>
    let i ← Array.index_usize y z
    let i1 ← i >>> 40#i32
    let i2 ← 1#i128 <<< 44#i32
    let i3 ← 1#i128 <<< 66#i32
    let value ← check.within i1 i2 i3
    let i4 ← 1#i128 <<< 48#i32
    let value1 ← if root
                 then fixed.sqrt value
                 else ok value
    let image ← fixed.div i4 value1
    let i5 ← Array.index_usize y z
    let i6 ← 1#i128 <<< 84#i32
    let i7 ← fixed.mask (i5 >= i6)
    let i8 ← lift (UScalar.hcast .I128 i7)
    let i9 ← lift (image &&& i8)
    let a ← Array.update y z i9
    ok (cont (iter1, a))

/-- [glaze::check::start]: loop 1:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.start_loop1
  (iter : core.ops.range.Range Std.Usize) (root : Bool)
  (y : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, y1) => check.start_loop1.body root iter1 y1)
    (iter, y)

/-- [glaze::check::start]: loop body 3:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.start_loop2_loop0.body
  (c : Array Std.I128 512#usize) (y : Array Std.I128 128#usize) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some z =>
    let i ← Array.index_usize y z
    let i1 ← 2#usize * z
    let i2 ← i1 + 1#usize
    let i3 ← t * i2
    let i4 ← 2#usize * ring.N
    let i5 ← i3 % i4
    let i6 ← Array.index_usize c i5
    let i7 ← fixed.times i i6
    let sum1 ← sum + i7
    ok (cont (iter1, sum1))

/-- [glaze::check::start]: loop 3:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.start_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I128 512#usize)
  (y : Array Std.I128 128#usize) (t : Std.Usize) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) => check.start_loop2_loop0.body c y t iter1 sum1)
    (iter, sum)

/-- [glaze::check::start]: loop body 2:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.start_loop2.body
  (c : Array Std.I128 512#usize) (y : Array Std.I128 128#usize)
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I128 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    128#usize)) (Array Std.I128 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some t =>
    let i ← check.HALF
    let sum ←
      check.start_loop2_loop0 { start := 0#usize, «end» := i } c y t 0#i128
    let i1 ← sum >>> 7#i32
    let a ← Array.update p t i1
    ok (cont (iter1, a))

/-- [glaze::check::start]: loop 2:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.start_loop2
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I128 512#usize)
  (p : Array Std.I128 128#usize) (y : Array Std.I128 128#usize) :
  Result (Array Std.I128 128#usize)
  := do
  loop
    (fun (iter1, p1) => check.start_loop2.body c y iter1 p1)
    (iter, p)

/-- [glaze::check::start]: loop body 4:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop_body]
def _root_.glaze.check.start_loop3.body
  (p : Array Std.I128 128#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize p t
    let out1 ← Array.update out t i
    let i1 ← Array.index_usize p t
    let i2 ← ring.N - t
    let i3 ← -. i1
    let a ← Array.update out1 i2 i3
    ok (cont (iter1, a))

/-- [glaze::check::start]: loop 4:
    Source: 'glaze/core/src/check.rs' -/
@[rust_loop]
def _root_.glaze.check.start_loop3
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I128 128#usize)
  (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => check.start_loop3.body p iter1 out1)
    (iter, out)

/-- [glaze::check::start]:
    Source: 'glaze/core/src/check.rs' -/
def _root_.glaze.check.start
  (a : Array Std.I128 256#usize) (root : Bool) :
  Result (Array Std.I128 256#usize)
  := do
  let c ← check.cosines
  let most ← 1#i128 <<< 58#i32
  let p := Array.repeat 128#usize 0#i128
  let i ← Array.index_usize a 0#usize
  let i1 ← i >>> 40#i32
  let i2 ← -. most
  let i3 ← check.within i1 i2 most
  let a1 ← Array.update p 0#usize i3
  let i4 ← check.HALF
  let p1 ← check.start_loop0 { start := 1#usize, «end» := i4 } a most a1
  let y ← check.at p1 c
  let i5 ← check.HALF
  let y1 ← check.start_loop1 { start := 0#usize, «end» := i5 } root y
  let i6 ← check.HALF
  let p2 ← check.start_loop2 { start := 0#usize, «end» := i6 } c p1 y1
  let out := Array.repeat 256#usize 0#i128
  let i7 ← Array.index_usize p2 0#usize
  let a2 ← Array.update out 0#usize i7
  let i8 ← check.HALF
  check.start_loop3 { start := 1#usize, «end» := i8 } p2 a2

/-- [glaze::key::{impl core::ops::drop::Drop for glaze::key::Rest}::drop]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.Rest.Insts.CoreOpsDropDrop.drop
  (self : key.Rest) : Result key.Rest := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.x
  ok { self with x := v }

/-- [glaze::key::{impl core::ops::drop::Drop for glaze::key::Tested}::drop]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.Tested.Insts.CoreOpsDropDrop.drop
  (self : key.Tested) : Result key.Tested := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) self.kappa
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.inverse
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes) self.phi
  ok { self with kappa := a, inverse := a1, phi := a2 }

/-- [glaze::key::weigh_wide]: loop body 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.weigh_wide_loop0_loop0.body
  (s : Array (Array Std.I128 256#usize) 2#usize)
  (v : Array (Std.I64 × Std.I64) 2#usize) (div : Std.I128) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let a ← Array.index_usize s p
    let i1 ← Array.index_usize a i
    let (_, i2) ← Array.index_usize v p
    let i3 ← lift (IScalar.cast .I128 i2)
    let i4 ← 1#i128 <<< ring.WIDE
    let i5 ← i3 * i4
    let (i6, _) ← Array.index_usize v p
    let i7 ← lift (IScalar.cast .I128 i6)
    let i8 ← i7 * div
    let i9 ← fixed.mul_div i1 i5 i8
    let i10 ← Array.index_usize out i
    let i11 ← i10 + i9
    let a1 ← Array.update out i i11
    ok (cont (iter1, a1))

/-- [glaze::key::weigh_wide]: loop 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.weigh_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.I128 256#usize) 2#usize)
  (v : Array (Std.I64 × Std.I64) 2#usize) (div : Std.I128)
  (out : Array Std.I128 256#usize) (i : Std.Usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => key.weigh_wide_loop0_loop0.body s v div i iter1 out1)
    (iter, out)

/-- [glaze::key::weigh_wide]: loop body 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.weigh_wide_loop0.body
  (s : Array (Array Std.I128 256#usize) 2#usize)
  (v : Array (Std.I64 × Std.I64) 2#usize) (div : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      key.weigh_wide_loop0_loop0 { start := 0#usize, «end» := 2#usize } s v div
        out i
    ok (cont (iter1, out1))

/-- [glaze::key::weigh_wide]: loop 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.weigh_wide_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.I128 256#usize) 2#usize)
  (v : Array (Std.I64 × Std.I64) 2#usize) (div : Std.I128)
  (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => key.weigh_wide_loop0.body s v div iter1 out1)
    (iter, out)

/-- [glaze::key::weigh_wide]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.weigh_wide
  (s : Array (Array Std.I128 256#usize) 2#usize)
  (v : Array (Std.I64 × Std.I64) 2#usize) (div : Std.I128) :
  Result (Array Std.I128 256#usize)
  := do
  let out := Array.repeat 256#usize 0#i128
  key.weigh_wide_loop0 { start := 0#usize, «end» := ring.N } s v div out

/-- [glaze::key::weigh_rest]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.weigh_rest
  (l : Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (y : Slice (Array Std.I64 256#usize))
  (two : Array (Std.I64 × Std.I64) 2#usize) (wide : (Std.I64 × Std.I64))
  (div : Std.I128) :
  Result (Array Std.I128 256#usize)
  := do
  let p ← Array.index_usize two 1#usize
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64
      core.cmp.PartialEqI64 wide p
  if b
  then let a ← key.part_sums l x y
       key.weigh_wide a two div
  else
    let a ← key.three_sums l x y
    let p1 ← Array.index_usize two 0#usize
    let p2 ← Array.index_usize two 1#usize
    let i ← 1#i128 <<< ring.WIDE
    key.weigh_three a (Array.make 3#usize [ p1, wide, p2 ]) div i

/-- [glaze::key::start_root]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.start_root
  (a : Array Std.I128 256#usize) : Result (Array Std.I128 256#usize) := do
  check.start a true

/-- [glaze::key::start_reciprocal]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.start_reciprocal
  (a : Array Std.I128 256#usize) : Result (Array Std.I128 256#usize) := do
  check.start a false

/-- [glaze::key::shape]: loop body 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.shape_loop0.body
  (i : Std.I128) (kappa : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (kr : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kr)
  | some i1 =>
    let i2 ← params.INVERSE_BITS + 40#u32
    let shift ← i2 - ring.WIDE
    let i3 ← Array.index_usize kappa i1
    let i4 ← lift (IScalar.cast .I128 i3)
    let i5 ← i4 <<< 40#i32
    let i6 ← fixed.mul_shift i5 i shift
    let a ← Array.update kr i1 i6
    ok (cont (iter1, a))

/-- [glaze::key::shape]: loop 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.shape_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.I128)
  (kappa : Array Std.I64 256#usize) (kr : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, kr1) => key.shape_loop0.body i kappa iter1 kr1)
    (iter, kr)

/-- [glaze::key::shape]: loop body 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.shape_loop1.body
  (kr : Array Std.I128 256#usize) (iter : core.ops.range.Range Std.I32)
  (inverse : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done inverse)
  | some _ =>
    let inverse1 ← ring.inverse_step_wide kr inverse
    ok (cont (iter1, inverse1))

/-- [glaze::key::shape]: loop 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.shape_loop1
  (iter : core.ops.range.Range Std.I32) (kr : Array Std.I128 256#usize)
  (inverse : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, inverse1) => key.shape_loop1.body kr iter1 inverse1)
    (iter, inverse)

/-- [glaze::key::shape]: loop body 2:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.shape_loop2.body
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some i =>
    let i1 ← Array.index_usize b i
    let i2 ← -. i1
    let a ← Array.update b i i2
    ok (cont (iter1, a))

/-- [glaze::key::shape]: loop 2:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.shape_loop2
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, b1) => key.shape_loop2.body iter1 b1)
    (iter, b)

/-- [glaze::key::shape]: loop body 3:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.shape_loop3.body
  (b : Array Std.I128 256#usize) (iter : core.ops.range.Range Std.I32)
  (r : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done r)
  | some _ => let r1 ← ring.inverse_sqrt_step_wide b r
              ok (cont (iter1, r1))

/-- [glaze::key::shape]: loop 3:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.shape_loop3
  (iter : core.ops.range.Range Std.I32) (b : Array Std.I128 256#usize)
  (r : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, r1) => key.shape_loop3.body b iter1 r1)
    (iter, r)

/-- [glaze::key::shape]: loop body 4:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.shape_loop4.body
  (one_s : Array Std.I128 256#usize) (iter : core.ops.range.Range Std.I32)
  (u : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done u)
  | some _ => let u1 ← ring.inverse_step_wide one_s u
              ok (cont (iter1, u1))

/-- [glaze::key::shape]: loop 4:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.shape_loop4
  (iter : core.ops.range.Range Std.I32) (one_s : Array Std.I128 256#usize)
  (u : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, u1) => key.shape_loop4.body one_s iter1 u1)
    (iter, u)

/-- [glaze::key::shape]: loop body 5:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.shape_loop5.body
  (rec : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (inverse : Array Std.I128 256#usize) (phi : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize) × (Array Std.I128 256#usize)) ((Array Std.I128 256#usize) ×
    (Array Std.I128 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inverse, phi))
  | some i =>
    let i1 ← Array.index_usize inverse i
    let i2 ← fixed.mul_shift i1 rec ring.WIDE
    let a ← Array.update inverse i i2
    let i3 ← Array.index_usize phi i
    let i4 ← fixed.mul_shift i3 rec ring.WIDE
    let a1 ← Array.update phi i i4
    ok (cont (iter1, a, a1))

/-- [glaze::key::shape]: loop 5:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.shape_loop5
  (iter : core.ops.range.Range Std.Usize) (inverse : Array Std.I128 256#usize)
  (phi : Array Std.I128 256#usize) (rec : Std.I128) :
  Result ((Array Std.I128 256#usize) × (Array Std.I128 256#usize))
  := do
  loop
    (fun (iter1, inverse1, phi1) => key.shape_loop5.body rec iter1 inverse1
      phi1)
    (iter, inverse, phi)

/-- [glaze::key::shape]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.shape
  (row : params.Row) (d : params.Derived) (rest : key.Rest)
  (kappa : Array Std.I64 256#usize) :
  Result key.Tested
  := do
  let variances ← key.draw_variances d
  let a ← key.three_variances d
  let wide ← Array.index_usize a 1#usize
  let sc ← lift (IScalar.cast .I128 rest.scale)
  let i ← params.Format.l d.format
  let s := alloc.vec.Vec.deref rest.x
  let s1 := alloc.vec.Vec.deref rest.x
  let i1 ← sc * sc
  let g ← key.weigh_rest i s s1 variances wide i1
  let one ← 1#i128 <<< ring.WIDE
  let kr := Array.repeat 256#usize 0#i128
  let kr1 ←
    key.shape_loop0 { start := 0#usize, «end» := ring.N } d.inverse_scale kappa
      kr
  let inverse ← key.start_reciprocal kr1
  let inverse1 ← key.shape_loop1 { start := 0#i32, «end» := 2#i32 } kr1 inverse
  let inv2 ← ring.mul_wide inverse1 inverse1
  let b ← ring.mul_wide g inv2
  let b1 ← key.shape_loop2 { start := 0#usize, «end» := ring.N } b
  let i2 ← Array.index_usize b1 0#usize
  let i3 ← i2 + one
  let b2 ← Array.update b1 0#usize i3
  let r ← key.start_root b2
  let r1 ← key.shape_loop3 { start := 0#i32, «end» := 2#i32 } b2 r
  let one_s ← ring.mul_wide b2 r1
  let i4 ← Array.index_usize one_s 0#usize
  let i5 ← i4 + one
  let one_s1 ← Array.update one_s 0#usize i5
  let u ← key.start_reciprocal one_s1
  let u1 ← key.shape_loop4 { start := 0#i32, «end» := 2#i32 } one_s1 u
  let phi ← ring.mul_wide inv2 u1
  if sc != 1#i128
  then
    let i6 ← 1#i128 <<< ring.WIDE
    let rec ← i6 / sc
    let (inverse2, phi1) ←
      key.shape_loop5 { start := 0#usize, «end» := ring.N } inverse1 phi rec
    let l ← params.Format.l d.format
    ok
      {
        rest,
        kappa,
        inverse := inverse2,
        phi := phi1,
        variances,
        wide,
        row := row.number,
        bound := (d.m0, d.b),
        l
      }
  else
    let l ← params.Format.l d.format
    ok
      {
        rest,
        kappa,
        inverse := inverse1,
        phi,
        variances,
        wide,
        row := row.number,
        bound := (d.m0, d.b),
        l
      }

/-- [glaze::key::reserved]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.reserved (d : params.Derived) : Result Bool := do
  let v ← key.draw_variances d
  let i ← params.Format.smoothing d.format
  let c ← lift (IScalar.cast .I128 i)
  let i1 ← key.SMOOTHING * key.SMOOTHING
  let i2 ← lift (IScalar.cast .I128 i1)
  let i3 ← 8#i128 * i2
  let (_, i4) ← Array.index_usize v 1#usize
  let i5 ← lift (IScalar.cast .I128 i4)
  let i6 ← i3 * i5
  let (i7, _) ← Array.index_usize v 1#usize
  let i8 ← lift (IScalar.cast .I128 i7)
  if i6 <= i8
  then
    let i9 ← 8#i128 * 32#i128
    let i10 ← i9 * c
    let i11 ← i10 * c
    let (_, i12) ← Array.index_usize v 0#usize
    let i13 ← lift (IScalar.cast .I128 i12)
    let i14 ← i11 * i13
    let (i15, _) ← Array.index_usize v 0#usize
    let i16 ← lift (IScalar.cast .I128 i15)
    ok (i14 <= i16)
  else ok false

/-- [glaze::key::sized]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.sized
  (row : params.Row) (d : params.Derived) (rest : key.Rest) : Result Bool := do
  let i := alloc.vec.Vec.len rest.x
  let i1 ← params.Format.l row.format
  let i2 ← params.Format.k row.format
  let i3 ← i1 + i2
  if i = i3
  then
    let b ← params.Format.Insts.CoreCmpPartialEqFormat.eq row.format d.format
    if b
    then ok (rest.scale >= 1#i64)
    else ok false
  else ok false

/-- [glaze::key::fit]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.fit
  (row : params.Row) (d : params.Derived) (rest : key.Rest) :
  Result (core.result.Result ((Array Std.I64 256#usize) × (Array Std.I128
    256#usize)) key.KeyCheck)
  := do
  let b ← key.sized row d rest
  if b
  then
    let b1 ← key.reserved d
    if b1
    then check.fit d rest
    else ok (core.result.Result.Err key.KeyCheck.Cover)
  else ok (core.result.Result.Err key.KeyCheck.Length)

/-- [glaze::key::test]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.test
  (row : params.Row) (d : params.Derived) (rest : key.Rest) :
  Result (core.result.Result key.Tested key.KeyCheck)
  := do
  let r ← key.fit row d rest
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (kappa, _) := val
    let t ← key.shape row d rest kappa
    ok (core.result.Result.Ok t)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Tested (core.convert.FromSame key.KeyCheck) residual

/-- [glaze::list::VERSION]
    Source: 'glaze/core/src/list.rs' -/
@[global_simps, irreducible] def _root_.glaze.list.VERSION : Std.U8 := 1#u8

/-- [glaze::key::blank]: loop body 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.blank_loop0_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (any : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let a ← Slice.index_usize x j
    let i1 ← Array.index_usize a i
    let any1 ← lift (any ||| i1)
    ok (cont (iter1, any1))

/-- [glaze::key::blank]: loop 1:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.blank_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (any : Std.I64) (j : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, any1) => key.blank_loop0_loop0.body x j iter1 any1)
    (iter, any)

/-- [glaze::key::blank]: loop body 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.blank_loop0.body
  (x : Slice (Array Std.I64 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (any : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some j =>
    let any1 ←
      key.blank_loop0_loop0 { start := 0#usize, «end» := ring.N } x any j
    ok (cont (iter1, any1))

/-- [glaze::key::blank]: loop 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.blank_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.I64 256#usize))
  (any : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, any1) => key.blank_loop0.body x iter1 any1)
    (iter, any)

/-- [glaze::key::blank]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.blank (x : Slice (Array Std.I64 256#usize)) : Result Bool := do
  let i := Slice.len x
  let any ← key.blank_loop0 { start := 0#usize, «end» := i } x 0#i64
  ok (any = 0#i64)

/-- [glaze::key::unlike]: loop body 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop_body]
def _root_.glaze.key.unlike_loop.body
  (kappa : Array Std.I64 256#usize) (half : Array Std.I64 128#usize)
  (iter : core.ops.range.Range Std.Usize) (other : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done other)
  | some t =>
    let i ← Array.index_usize kappa t
    let i1 ← Array.index_usize half t
    let i2 ← lift (i ^^^ i1)
    let other1 ← lift (other ||| i2)
    ok (cont (iter1, other1))

/-- [glaze::key::unlike]: loop 0:
    Source: 'glaze/core/src/key.rs' -/
@[rust_loop]
def _root_.glaze.key.unlike_loop
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I64 256#usize)
  (half : Array Std.I64 128#usize) (other : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, other1) => key.unlike_loop.body kappa half iter1 other1)
    (iter, other)

/-- [glaze::key::unlike]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.unlike
  (kappa : Array Std.I64 256#usize) (half : Array Std.I64 128#usize) :
  Result Bool
  := do
  let i ← ring.N / 2#usize
  let other ← key.unlike_loop { start := 0#usize, «end» := i } kappa half 0#i64
  ok (other != 0#i64)

/-- [glaze::key::named]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.named
  (row : params.Row) (d : params.Derived) (rest : key.Rest)
  (variances : Array (Std.I64 × Std.I64) 2#usize) (bound : (Std.I64 × Std.I64))
  :
  Result Bool
  := do
  let (d1, numbers) ←
    if row.number = 0#u8
    then
      do
      let a ← key.draw_variances d
      let b ←
        core.array.equality.PartialEqArray.eq (Pair.Insts.CoreCmpPartialEqPair
          core.cmp.PartialEqI64 core.cmp.PartialEqI64) variances a
      if b
      then
        let numbers1 ←
          Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64
            core.cmp.PartialEqI64 bound (d.m0, d.b)
        ok (d, numbers1)
      else ok (d, false)
    else ok (d, false)
  let b ← key.sized row d1 rest
  if b
  then ok numbers
  else ok false

/-- [glaze::key::from_dealer]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.from_dealer
  (row : params.Row) (d : params.Derived) (rest : key.Rest)
  (half : Array Std.I64 128#usize)
  (variances : Array (Std.I64 × Std.I64) 2#usize) (bound : (Std.I64 × Std.I64))
  (version : Std.U8) :
  Result (core.result.Result key.Tested key.KeyCheck)
  := do
  if version != list.VERSION
  then ok (core.result.Result.Err key.KeyCheck.Length)
  else
    let b ← key.named row d rest variances bound
    if b
    then
      let s := alloc.vec.Vec.deref rest.x
      let b1 ← key.blank s
      let b2 ← ct.open core.core.marker.CopyBool b1
      if b2
      then ok (core.result.Result.Err key.KeyCheck.Range)
      else
        let r ← key.fit row d rest
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (kappa, _) := val
          let b3 ← key.unlike kappa half
          let b4 ← ct.open core.core.marker.CopyBool b3
          if b4
          then ok (core.result.Result.Err key.KeyCheck.Cover)
          else let t ← key.shape row d rest kappa
               ok (core.result.Result.Ok t)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Tested (core.convert.FromSame key.KeyCheck) residual
    else ok (core.result.Result.Err key.KeyCheck.Length)

/-- [glaze::key::design]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.design
  (row : params.Row) (d : params.Derived) (rest : key.Rest) :
  Result (core.result.Result ((Array Std.I64 256#usize) × (Array Std.I128
    256#usize)) key.KeyCheck)
  := do
  key.fit row d rest

/-- [glaze::key::passes]:
    Source: 'glaze/core/src/key.rs' -/
def _root_.glaze.key.passes
  (row : params.Row) (d : params.Derived) (rest : key.Rest) :
  Result (core.result.Result Unit key.KeyCheck)
  := do
  let r ← key.fit row d rest
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok ())
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame key.KeyCheck) residual

end glaze
