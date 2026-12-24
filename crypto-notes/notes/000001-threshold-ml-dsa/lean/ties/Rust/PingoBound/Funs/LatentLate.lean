-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::latent::late::DROPPED]
    Source: 'glaze/shared/src/latent/late.rs' -/
@[global_simps, irreducible]
def _root_.pingo.latent.late.DROPPED : Array Std.U32 16#usize :=
  Array.make 16#usize [
    1#u32, 4#u32, 4#u32, 4#u32, 4#u32, 4#u32, 4#u32, 4#u32, 4#u32, 4#u32,
    4#u32, 3#u32, 3#u32, 2#u32, 2#u32, 0#u32
    ]

/-- [pingo::latent::late::radii]: loop body 1:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.late.radii_loop0_loop0.body
  (l : Std.Usize) (low : Std.U128) (scale : Std.U128) (width : Std.U128)
  (d : glaze.draw.Draw) :
  Result (ControlFlow glaze.draw.Draw (glaze.draw.Draw × Std.U128))
  := do
  let (i, d1) ← latent.number_of d 16#usize
  let (i1, _) ← glaze.fixed.wide_mul width i
  let rho ← lift (core.num.U128.wrapping_add low i1)
  let (i2, d2) ← latent.number_of d1 15#usize
  let i3 ← Array.index_usize latent.late.DROPPED l
  let coin1 ← i2 >>> i3
  let i4 ← latent.chance rho scale
  let i5 ← lift (core.num.U128.wrapping_sub coin1 i4)
  let i6 ← i5 >>> 127#i32
  let b ← ct.open core.core.marker.CopyBool (i6 = 1#u128)
  if b
  then ok (done (d2, rho))
  else ok (cont d2)

/-- [pingo::latent::late::radii]: loop 1:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop]
def _root_.pingo.latent.late.radii_loop0_loop0
  (d : glaze.draw.Draw) (l : Std.Usize) (low : Std.U128) (scale : Std.U128)
  (width : Std.U128) :
  Result (glaze.draw.Draw × Std.U128)
  := do
  loop
    (fun d1 => latent.late.radii_loop0_loop0.body l low scale width d1)
    d

/-- [pingo::latent::late::radii]: loop body 0:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.late.radii_loop0.body
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array Std.I128 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (Array Std.I128 16#usize)) (glaze.draw.Draw × (Array Std.I128 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out))
  | some l =>
    let i ← Array.index_usize latent.STARTS l
    let low ← lift (IScalar.hcast .U128 i)
    let i1 ← Array.index_usize latent.SCALES l
    let scale ← lift (IScalar.hcast .U128 i1)
    let i2 ← l + 1#usize
    let i3 ← Array.index_usize latent.STARTS i2
    let i4 ← i3 - 1#i128
    let i5 ← Array.index_usize latent.STARTS l
    let i6 ← i4 - i5
    let width ← lift (IScalar.hcast .U128 i6)
    let (d1, rho) ← latent.late.radii_loop0_loop0 d l low scale width
    let i7 ← lift (UScalar.hcast .I128 rho)
    let a ← Array.update out l i7
    ok (cont (iter1, d1, a))

/-- [pingo::latent::late::radii]: loop 0:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop]
def _root_.pingo.latent.late.radii_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array Std.I128 16#usize) :
  Result (glaze.draw.Draw × (Array Std.I128 16#usize))
  := do
  loop
    (fun (iter1, d1, out1) => latent.late.radii_loop0.body iter1 d1 out1)
    (iter, d, out)

/-- [pingo::latent::late::radii]:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[reducible]
def _root_.pingo.latent.late.radii
  (d : glaze.draw.Draw) (out : Array Std.I128 16#usize) :
  Result (glaze.draw.Draw × (Array Std.I128 16#usize))
  := do
  latent.late.radii_loop0 { start := 0#usize, «end» := params.SHELLS } d out

/-- [pingo::latent::late::rounded]: loop body 0:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.late.rounded_loop.body
  (radii : Array Std.I128 16#usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (Array Std.I64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I64 16#usize))) (zeroize.Zeroizing (Array Std.I64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Array.index_usize radii l
    let i1 ← latent.RHO_BITS - params.RADIUS_BITS
    let i2 ← i1 - 1#u32
    let i3 ← 1#i128 <<< i2
    let i4 ← lift (core.num.I128.wrapping_add i i3)
    let i5 ← latent.RHO_BITS - params.RADIUS_BITS
    let i6 ← i4 >>> i5
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) out
    let i7 ← lift (IScalar.cast .I64 i6)
    let a1 ← Array.update a l i7
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [pingo::latent::late::rounded]: loop 0:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop]
def _root_.pingo.latent.late.rounded_loop
  (iter : core.ops.range.Range Std.Usize) (radii : Array Std.I128 16#usize)
  (out : zeroize.Zeroizing (Array Std.I64 16#usize)) :
  Result (zeroize.Zeroizing (Array Std.I64 16#usize))
  := do
  loop
    (fun (iter1, out1) => latent.late.rounded_loop.body radii iter1 out1)
    (iter, out)

/-- [pingo::latent::late::rounded]:
    Source: 'glaze/shared/src/latent/late.rs' -/
def _root_.pingo.latent.late.rounded
  (radii : Array Std.I128 16#usize) :
  Result (zeroize.Zeroizing (Array Std.I64 16#usize))
  := do
  let a := Array.repeat 16#usize 0#i64
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  latent.late.rounded_loop { start := 0#usize, «end» := params.SHELLS } radii
    out

/-- [pingo::latent::late::draw]: loop body 0:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.late.draw_loop0.body
  (radii : Array Std.I128 16#usize) (shell : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rho : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rho)
  | some l =>
    let i ← lift (UScalar.cast .U64 shell)
    let i1 ← lift (UScalar.cast .U64 l)
    let i2 ← lift (i ^^^ i1)
    let i3 ← latent.below i2 1#u64
    let i4 ← Array.index_usize radii l
    let rho1 ← wide.pick i3 i4 rho
    ok (cont (iter1, rho1))

/-- [pingo::latent::late::draw]: loop 0:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop]
def _root_.pingo.latent.late.draw_loop0
  (iter : core.ops.range.Range Std.Usize) (radii : Array Std.I128 16#usize)
  (shell : Std.Usize) (rho : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, rho1) => latent.late.draw_loop0.body radii shell iter1 rho1)
    (iter, rho)

/-- [pingo::latent::late::draw]: loop body 1:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.late.draw_loop1.body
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
    let w ← wide.Wide.product rho i1
    let i2 ← wide.Wide.down w latent.RHO_BITS
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        g i
    let g1 := index_mut_back i2
    ok (cont (iter1, g1))

/-- [pingo::latent::late::draw]: loop 1:
    Source: 'glaze/shared/src/latent/late.rs' -/
@[rust_loop]
def _root_.pingo.latent.late.draw_loop1
  (iter : core.ops.range.Range Std.Usize) (rho : Std.I128)
  (g : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, g1) => latent.late.draw_loop1.body rho iter1 g1)
    (iter, g)

/-- [pingo::latent::late::draw]:
    Source: 'glaze/shared/src/latent/late.rs' -/
def _root_.pingo.latent.late.draw
  (f : latent.Fixed) (radii : Array Std.I128 16#usize) (t : latent.Twist) :
  Result glaze.latent.Latent
  := do
  let i ← lift (core.num.U64.wrapping_add f.u t.shift)
  let i1 ← 1#u64 <<< params.RANK_BITS
  let i2 ← i1 - 1#u64
  let i3 ← lift (i &&& i2)
  let shell ← latent.shell i3
  let rho ←
    latent.late.draw_loop0 { start := 0#usize, «end» := params.SHELLS } radii
      shell 0#i128
  let s := alloc.vec.Vec.deref f.direction
  let g ← latent.rotation.Rotation.apply t.rotation s
  let g1 ←
    latent.late.draw_loop1 { start := 0#usize, «end» := params.DIM } rho g
  ok { shell, rho, g := g1 }

end pingo
