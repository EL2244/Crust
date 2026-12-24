-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Draw
import Rust.Std.Extra.Isqrt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::quick::BITS]
    Source: 'glaze/core/src/quick.rs' -/
@[global_simps, irreducible] def _root_.glaze.quick.BITS : Std.U32 := 48#u32

/-- [glaze::quick::mul]:
    Source: 'glaze/core/src/quick.rs' -/
def _root_.glaze.quick.mul (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  let i ← a * b
  let i1 ← quick.BITS - 1#u32
  let i2 ← 1#i128 <<< i1
  let i3 ← i + i2
  i3 >>> quick.BITS

/-- [glaze::quick::TWO_PI]
    Source: 'glaze/core/src/quick.rs' -/
@[global_simps, irreducible]
def _root_.glaze.quick.TWO_PI : Std.I128 := 1768559438007110#i128

/-- [glaze::quick::ONE]
    Source: 'glaze/core/src/quick.rs' -/
@[global_simps, irreducible]
def _root_.glaze.quick.ONE : Result Std.I128 := 1#i128 <<< quick.BITS

/-- [glaze::quick::cos_sin]: loop body 0:
    Source: 'glaze/core/src/quick.rs' -/
@[rust_loop_body]
def _root_.glaze.quick.cos_sin_loop.body
  (a2 : Std.I128) (iter : core.ops.range.Range Std.I128) (c : Std.I128)
  (s : Std.I128) (tc : Std.I128) (ts : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.I128) × Std.I128 × Std.I128 ×
    Std.I128 × Std.I128) (Std.I128 × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI128 iter
  match o with
  | none => ok (done (c, s))
  | some k =>
    let i ← quick.mul tc a2
    let i1 ← -. i
    let i2 ← 2#i128 * k
    let i3 ← i2 - 1#i128
    let i4 ← 2#i128 * k
    let i5 ← i3 * i4
    let tc1 ← i1 / i5
    let i6 ← quick.mul ts a2
    let i7 ← -. i6
    let i8 ← 2#i128 * k
    let i9 ← 2#i128 * k
    let i10 ← i9 + 1#i128
    let i11 ← i8 * i10
    let ts1 ← i7 / i11
    let c1 ← c + tc1
    let s1 ← s + ts1
    ok (cont (iter1, c1, s1, tc1, ts1))

/-- [glaze::quick::cos_sin]: loop 0:
    Source: 'glaze/core/src/quick.rs' -/
@[rust_loop]
def _root_.glaze.quick.cos_sin_loop
  (iter : core.ops.range.Range Std.I128) (a2 : Std.I128) (c : Std.I128)
  (s : Std.I128) (tc : Std.I128) (ts : Std.I128) :
  Result (Std.I128 × Std.I128)
  := do
  loop
    (fun (iter1, c1, s1, tc1, ts1) => quick.cos_sin_loop.body a2 iter1 c1 s1
      tc1 ts1)
    (iter, c, s, tc, ts)

/-- [glaze::quick::cos_sin]:
    Source: 'glaze/core/src/quick.rs' -/
def _root_.glaze.quick.cos_sin (v : Std.I128) : Result (Std.I128 × Std.I128) := do
  let i ← quick.ONE
  let eighth ← i / 8#i128
  let i1 ← v / eighth
  let o ← lift (IScalar.hcast .Usize i1)
  let i2 ← lift (UScalar.hcast .I128 o)
  let i3 ← i2 * eighth
  let w ← v - i3
  let i4 ← o % 2#usize
  let (w1, odd) ←
    if i4 = 1#usize
    then do
         let w2 ← eighth - w
         ok (w2, true)
    else ok (w, false)
  let a ← quick.mul w1 quick.TWO_PI
  let a2 ← quick.mul a a
  let c ← quick.ONE
  let tc ← quick.ONE
  let (c1, s) ←
    quick.cos_sin_loop { start := 1#i128, «end» := 9#i128 } a2 c a tc a
  let (c2, s1) ← if odd
                 then ok (s, c1)
                 else ok (c1, s)
  let i5 ← o / 2#usize
  match i5.val with
  | 0 => ok (c2, s1)
  | 1 => let i6 ← -. s1
         ok (i6, c2)
  | 2 => let i6 ← -. c2
         let i7 ← -. s1
         ok (i6, i7)
  | _ => let i6 ← -. c2
         ok (s1, i6)

/-- [glaze::quick::LN2]
    Source: 'glaze/core/src/quick.rs' -/
@[global_simps, irreducible] def _root_.glaze.quick.LN2 : Std.I128 := 195103586505167#i128

/-- [glaze::quick::ln_fraction]: loop body 0:
    Source: 'glaze/core/src/quick.rs' -/
@[rust_loop_body]
def _root_.glaze.quick.ln_fraction_loop.body
  (t2 : Std.I128) (iter : core.ops.range.Range Std.I128) (term : Std.I128)
  (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.I128) × Std.I128 × Std.I128)
    Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI128 iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← 2#i128 * k
    let i1 ← i + 1#i128
    let i2 ← term / i1
    let sum1 ← sum + i2
    let term1 ← quick.mul term t2
    ok (cont (iter1, term1, sum1))

/-- [glaze::quick::ln_fraction]: loop 0:
    Source: 'glaze/core/src/quick.rs' -/
@[rust_loop]
def _root_.glaze.quick.ln_fraction_loop
  (iter : core.ops.range.Range Std.I128) (t2 : Std.I128) (term : Std.I128)
  (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, term1, sum1) => quick.ln_fraction_loop.body t2 iter1 term1
      sum1)
    (iter, term, sum)

/-- [glaze::quick::ln_fraction]:
    Source: 'glaze/core/src/quick.rs' -/
def _root_.glaze.quick.ln_fraction (x : Std.I128) : Result Std.I128 := do
  let i ← lift (core.num.I128.leading_zeros x)
  let i1 ← lift (UScalar.hcast .I32 i)
  let lead ← 127#i32 - i1
  let i2 ← x <<< quick.BITS
  let m ← i2 >>> lead
  let i3 ← quick.ONE
  let i4 ← m - i3
  let i5 ← i4 <<< quick.BITS
  let i6 ← quick.ONE
  let i7 ← m + i6
  let t ← i5 / i7
  let t2 ← quick.mul t t
  let sum ←
    quick.ln_fraction_loop { start := 0#i128, «end» := 16#i128 } t2 t 0#i128
  let i8 ← 2#i128 * sum
  let i9 ← lift (IScalar.cast .I128 lead)
  let i10 ← i9 - 64#i128
  let i11 ← i10 * quick.LN2
  i8 + i11

/-- [glaze::quick::pair]: loop body 0:
    Source: 'glaze/core/src/quick.rs' -/
@[rust_loop_body]
def _root_.glaze.quick.pair_loop.body
  (d : draw.Draw) (x : Std.U64) (y : Std.U64) :
  Result (ControlFlow (draw.Draw × Std.U64 × Std.U64) (draw.Draw × Std.U64 ×
    Std.U64))
  := do
  let i ← 1#u64 <<< 28#i32
  if x < i
  then
    let (x1, d1) ← draw.Draw.u64 d
    let (y1, d2) ← draw.Draw.u64 d1
    ok (cont (d2, x1, y1))
  else ok (done (d, x, y))

/-- [glaze::quick::pair]: loop 0:
    Source: 'glaze/core/src/quick.rs' -/
@[rust_loop]
def _root_.glaze.quick.pair_loop
  (d : draw.Draw) (x : Std.U64) (y : Std.U64) :
  Result (draw.Draw × Std.U64 × Std.U64)
  := do
  loop
    (fun (d1, x1, y1) => quick.pair_loop.body d1 x1 y1)
    (d, x, y)

/-- [glaze::quick::pair]:
    Source: 'glaze/core/src/quick.rs' -/
def _root_.glaze.quick.pair
  (d : draw.Draw) : Result ((Std.I128 × Std.I128) × draw.Draw) := do
  let (x, d1) ← draw.Draw.u64 d
  let (y, d2) ← draw.Draw.u64 d1
  let (d3, x1, y1) ← quick.pair_loop d2 x y
  let i ← lift (UScalar.hcast .I128 x1)
  let i1 ← i + 1#i128
  let l ← quick.ln_fraction i1
  let i2 ← 64#u32 - quick.BITS
  let i3 ← y1 >>> i2
  let v ← lift (UScalar.hcast .I128 i3)
  let i4 ← (-2)#i128 * l
  let r2 ← lift (IScalar.hcast .U128 i4)
  let i5 ← r2 <<< quick.BITS
  let i6 ← core.num.U128.isqrt i5
  let r ← lift (UScalar.hcast .I128 i6)
  let (c, s) ← quick.cos_sin v
  let i7 ← quick.mul r c
  let i8 ← quick.mul r s
  ok ((i7, i8), d3)

end glaze
