-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Wide
import Rust.Pingo.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::latent::direction::PAIRS]
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[global_simps, irreducible]
def _root_.pingo.latent.direction.PAIRS : Result Std.Usize :=
  core.num.Usize.div_ceil params.DIM 2#usize

/-- [pingo::latent::direction::minus]: loop body 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.minus_loop.body
  (a : Array Std.U64 3#usize) (b : Array Std.U64 3#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 3#usize)
  (borrow : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize) × Std.U64) ((Array Std.U64 3#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, borrow))
  | some w =>
    let i ← Array.index_usize a w
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← Array.index_usize b w
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← lift (UScalar.cast .U128 borrow)
    let i5 ← i3 + i4
    let t ← lift (core.num.U128.wrapping_sub i1 i5)
    let i6 ← lift (UScalar.cast .U64 t)
    let i7 ← t >>> 127#i32
    let borrow1 ← lift (UScalar.cast .U64 i7)
    let a1 ← Array.update out w i6
    ok (cont (iter1, a1, borrow1))

/-- [pingo::latent::direction::minus]: loop 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.minus_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 3#usize)
  (b : Array Std.U64 3#usize) (out : Array Std.U64 3#usize) (borrow : Std.U64)
  :
  Result ((Array Std.U64 3#usize) × Std.U64)
  := do
  loop
    (fun (iter1, out1, borrow1) => latent.direction.minus_loop.body a b iter1
      out1 borrow1)
    (iter, out, borrow)

/-- [pingo::latent::direction::minus]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.minus
  (a : Array Std.U64 3#usize) (b : Array Std.U64 3#usize) :
  Result ((Array Std.U64 3#usize) × Std.U64)
  := do
  let out := Array.repeat 3#usize 0#u64
  let (out1, borrow) ←
    latent.direction.minus_loop { start := 0#usize, «end» := 3#usize } a b out
      0#u64
  let i ← core.hint.black_box borrow
  let i1 ← core.num.U64.wrapping_neg i
  ok (out1, i1)

/-- [pingo::latent::direction::order]: loop body 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.order_loop.body
  (swap : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 3#usize) (y : Array Std.U64 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    3#usize) × (Array Std.U64 3#usize)) ((Array Std.U64 3#usize) × (Array
    Std.U64 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some w =>
    let i ← Array.index_usize x w
    let i1 ← Array.index_usize y w
    let i2 ← lift (i ^^^ i1)
    let t ← lift (swap &&& i2)
    let i3 ← Array.index_usize x w
    let i4 ← lift (i3 ^^^ t)
    let a ← Array.update x w i4
    let i5 ← Array.index_usize y w
    let i6 ← lift (i5 ^^^ t)
    let a1 ← Array.update y w i6
    ok (cont (iter1, a, a1))

/-- [pingo::latent::direction::order]: loop 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.order_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 3#usize)
  (y : Array Std.U64 3#usize) (swap : Std.U64) :
  Result ((Array Std.U64 3#usize) × (Array Std.U64 3#usize))
  := do
  loop
    (fun (iter1, x1, y1) => latent.direction.order_loop.body swap iter1 x1 y1)
    (iter, x, y)

/-- [pingo::latent::direction::order]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.order
  (s : Array (Array Std.U64 3#usize) 128#usize) (i : Std.Usize) (j : Std.Usize)
  :
  Result (Array (Array Std.U64 3#usize) 128#usize)
  := do
  let x ← Array.index_usize s i
  let y ← Array.index_usize s j
  let (_, swap) ← latent.direction.minus y x
  let (x1, y1) ←
    latent.direction.order_loop { start := 0#usize, «end» := 3#usize } x y swap
  let s1 ← Array.update s i x1
  Array.update s1 j y1

/-- [pingo::latent::direction::sort]: loop body 3:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.sort_loop0_loop0_loop0_loop0.body
  (p : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 3#usize) 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U64
    3#usize) 128#usize)) (Array (Array Std.U64 3#usize) 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← 2#usize * p
    let i2 ← i / i1
    let i3 ← i + k
    let i4 ← 2#usize * p
    let i5 ← i3 / i4
    if i2 = i5
    then
      let i6 ← i + k
      let s1 ← latent.direction.order s i i6
      ok (cont (iter1, s1))
    else ok (cont (iter1, s))

/-- [pingo::latent::direction::sort]: loop 3:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.sort_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 3#usize) 128#usize) (p : Std.Usize) (k : Std.Usize)
  :
  Result (Array (Array Std.U64 3#usize) 128#usize)
  := do
  loop
    (fun (iter1, s1) => latent.direction.sort_loop0_loop0_loop0_loop0.body p k
      iter1 s1)
    (iter, s)

/-- [pingo::latent::direction::sort]: loop body 2:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.sort_loop0_loop0_loop0.body
  (p : Std.Usize) (k : Std.Usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (s : Array (Array Std.U64 3#usize) 128#usize) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (Array (Array Std.U64 3#usize) 128#usize)) (Array (Array
    Std.U64 3#usize) 128#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done s)
  | some j =>
    let i ← j + k
    let s1 ←
      latent.direction.sort_loop0_loop0_loop0_loop0 { start := j, «end» := i }
        s p k
    ok (cont (iter1, s1))

/-- [pingo::latent::direction::sort]: loop 2:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.sort_loop0_loop0_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (s : Array (Array Std.U64 3#usize) 128#usize) (p : Std.Usize) (k : Std.Usize)
  :
  Result (Array (Array Std.U64 3#usize) 128#usize)
  := do
  loop
    (fun (iter1, s1) => latent.direction.sort_loop0_loop0_loop0.body p k iter1
      s1)
    (iter, s)

/-- [pingo::latent::direction::sort]: loop body 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.sort_loop0_loop0.body
  (n : Std.Usize) (p : Std.Usize) (s : Array (Array Std.U64 3#usize) 128#usize)
  (k : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U64 3#usize) 128#usize) × Std.Usize)
    (Array (Array Std.U64 3#usize) 128#usize))
  := do
  if k >= 1#usize
  then
    let i ← k % p
    let i1 ← n - k
    let i2 ← 2#usize * k
    let iter ←
      core.iter.traits.iterator.Iterator.step_by.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        { start := i, «end» := i1 } i2
    let s1 ← latent.direction.sort_loop0_loop0_loop0 iter s p k
    let k1 ← k / 2#usize
    ok (cont (s1, k1))
  else ok (done s)

/-- [pingo::latent::direction::sort]: loop 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.sort_loop0_loop0
  (s : Array (Array Std.U64 3#usize) 128#usize) (n : Std.Usize) (p : Std.Usize)
  (k : Std.Usize) :
  Result (Array (Array Std.U64 3#usize) 128#usize)
  := do
  loop
    (fun (s1, k1) => latent.direction.sort_loop0_loop0.body n p s1 k1)
    (s, k)

/-- [pingo::latent::direction::sort]: loop body 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.sort_loop0.body
  (n : Std.Usize) (s : Array (Array Std.U64 3#usize) 128#usize) (p : Std.Usize)
  :
  Result (ControlFlow ((Array (Array Std.U64 3#usize) 128#usize) × Std.Usize)
    (Array (Array Std.U64 3#usize) 128#usize))
  := do
  if p < n
  then
    let s1 ← latent.direction.sort_loop0_loop0 s n p p
    let p1 ← p * 2#usize
    ok (cont (s1, p1))
  else ok (done s)

/-- [pingo::latent::direction::sort]: loop 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.sort_loop0
  (s : Array (Array Std.U64 3#usize) 128#usize) (n : Std.Usize) (p : Std.Usize)
  :
  Result (Array (Array Std.U64 3#usize) 128#usize)
  := do
  loop
    (fun (s1, p1) => latent.direction.sort_loop0.body n s1 p1)
    (s, p)

/-- [pingo::latent::direction::sort]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.sort
  (s : Array (Array Std.U64 3#usize) 128#usize) :
  Result (Array (Array Std.U64 3#usize) 128#usize)
  := do
  let s1 ← lift (Array.to_slice s)
  let n := Slice.len s1
  latent.direction.sort_loop0 s n 1#usize

/-- [pingo::latent::direction::short]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.short
  (a : Std.U128) (b : Std.U128) : Result Std.U128 := do
  let i ← lift (core.num.U128.wrapping_sub a b)
  let i1 ← i >>> 127#i32
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← core.hint.black_box i2
  let i4 ← core.num.U64.wrapping_neg i3
  let i5 ← lift (UScalar.hcast .I64 i4)
  let i6 ← lift (IScalar.cast .I128 i5)
  ok (IScalar.hcast .U128 i6)

/-- [pingo::latent::direction::roots]: loop body 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.roots_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (rest : Array (Std.U128 × Std.U128) 2#usize) (left : Array Std.U128 2#usize)
  (root : Array Std.U128 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Std.U128 ×
    Std.U128) 2#usize) × (Array Std.U128 2#usize) × (Array Std.U128 2#usize))
    ((Array (Std.U128 × Std.U128) 2#usize) × (Array Std.U128 2#usize) × (Array
    Std.U128 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rest, left, root))
  | some l =>
    let (hi, _) ← Array.index_usize rest l
    let (_, lo) ← Array.index_usize rest l
    let i ← Array.index_usize left l
    let i1 ← i <<< 2#i32
    let i2 ← hi >>> 126#i32
    let r ← lift (i1 ||| i2)
    let i3 ← Array.index_usize root l
    let i4 ← i3 <<< 2#i32
    let trial ← lift (i4 ||| 1#u128)
    let less ← latent.direction.short r trial
    let i5 ← hi <<< 2#i32
    let i6 ← lo >>> 126#i32
    let i7 ← lift (i5 ||| i6)
    let i8 ← lo <<< 2#i32
    let a ← Array.update rest l (i7, i8)
    let i9 ← lift (core.num.U128.wrapping_sub r trial)
    let i10 ← lift (trial &&& less)
    let i11 ← lift (core.num.U128.wrapping_add i9 i10)
    let a1 ← Array.update left l i11
    let i12 ← Array.index_usize root l
    let i13 ← i12 <<< 1#i32
    let i14 ← lift (core.num.U128.wrapping_add less 1#u128)
    let i15 ← lift (i13 ||| i14)
    let a2 ← Array.update root l i15
    ok (cont (iter1, a, a1, a2))

/-- [pingo::latent::direction::roots]: loop 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.roots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rest : Array (Std.U128 × Std.U128) 2#usize) (left : Array Std.U128 2#usize)
  (root : Array Std.U128 2#usize) :
  Result ((Array (Std.U128 × Std.U128) 2#usize) × (Array Std.U128 2#usize) ×
    (Array Std.U128 2#usize))
  := do
  loop
    (fun (iter1, rest1, left1, root1) =>
      latent.direction.roots_loop0_loop0.body iter1 rest1 left1 root1)
    (iter, rest, left, root)

/-- [pingo::latent::direction::roots]: loop body 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.roots_loop0.body
  (iter : core.ops.range.Range Std.U32)
  (rest : Array (Std.U128 × Std.U128) 2#usize) (left : Array Std.U128 2#usize)
  (root : Array Std.U128 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (Array (Std.U128 ×
    Std.U128) 2#usize) × (Array Std.U128 2#usize) × (Array Std.U128 2#usize))
    (Array Std.U128 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done root)
  | some _ =>
    let (rest1, left1, root1) ←
      latent.direction.roots_loop0_loop0 { start := 0#usize, «end» := 2#usize }
        rest left root
    ok (cont (iter1, rest1, left1, root1))

/-- [pingo::latent::direction::roots]: loop 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.roots_loop0
  (iter : core.ops.range.Range Std.U32)
  (rest : Array (Std.U128 × Std.U128) 2#usize) (left : Array Std.U128 2#usize)
  (root : Array Std.U128 2#usize) :
  Result (Array Std.U128 2#usize)
  := do
  loop
    (fun (iter1, rest1, left1, root1) => latent.direction.roots_loop0.body
      iter1 rest1 left1 root1)
    (iter, rest, left, root)

/-- [pingo::latent::direction::roots]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.roots
  (x : Array wide.Wide 2#usize) (steps : Std.U32) :
  Result (Array Std.U128 2#usize)
  := do
  let w ← Array.index_usize x 0#usize
  let i ← 2#u32 * steps
  let i1 ← 256#u32 - i
  let w1 ← wide.Wide.up w i1
  let p ← wide.Wide.halves w1
  let w2 ← Array.index_usize x 1#usize
  let i2 ← 2#u32 * steps
  let i3 ← 256#u32 - i2
  let w3 ← wide.Wide.up w2 i3
  let p1 ← wide.Wide.halves w3
  let left := Array.repeat 2#usize 0#u128
  let root := Array.repeat 2#usize 0#u128
  latent.direction.roots_loop0 { start := 0#u32, «end» := steps }
    (Array.make 2#usize [ p, p1 ]) left root

/-- [pingo::latent::direction::quotients]: loop body 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.quotients_loop0_loop0.body
  (d : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (left : Array Std.U128 2#usize) (out : Array Std.U128 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    2#usize) × (Array Std.U128 2#usize)) ((Array Std.U128 2#usize) × (Array
    Std.U128 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, out))
  | some l =>
    let i ← Array.index_usize left l
    let i1 ← i <<< 1#i32
    let i2 ← Array.index_usize out l
    let i3 ← i2 >>> 127#i32
    let r ← lift (i1 ||| i3)
    let less ← latent.direction.short r d
    let i4 ← lift (core.num.U128.wrapping_sub r d)
    let i5 ← lift (d &&& less)
    let i6 ← lift (core.num.U128.wrapping_add i4 i5)
    let a ← Array.update left l i6
    let i7 ← Array.index_usize out l
    let i8 ← i7 <<< 1#i32
    let i9 ← lift (core.num.U128.wrapping_add less 1#u128)
    let i10 ← lift (i8 ||| i9)
    let a1 ← Array.update out l i10
    ok (cont (iter1, a, a1))

/-- [pingo::latent::direction::quotients]: loop 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.quotients_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : Std.U128)
  (left : Array Std.U128 2#usize) (out : Array Std.U128 2#usize) :
  Result ((Array Std.U128 2#usize) × (Array Std.U128 2#usize))
  := do
  loop
    (fun (iter1, left1, out1) => latent.direction.quotients_loop0_loop0.body d
      iter1 left1 out1)
    (iter, left, out)

/-- [pingo::latent::direction::quotients]: loop body 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.quotients_loop0.body
  (d : Std.U128) (iter : core.ops.range.Range Std.U32)
  (left : Array Std.U128 2#usize) (out : Array Std.U128 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (Array Std.U128
    2#usize) × (Array Std.U128 2#usize)) (Array Std.U128 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (left1, out1) ←
      latent.direction.quotients_loop0_loop0
        { start := 0#usize, «end» := 2#usize } d left out
    ok (cont (iter1, left1, out1))

/-- [pingo::latent::direction::quotients]: loop 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.quotients_loop0
  (iter : core.ops.range.Range Std.U32) (d : Std.U128)
  (left : Array Std.U128 2#usize) (out : Array Std.U128 2#usize) :
  Result (Array Std.U128 2#usize)
  := do
  loop
    (fun (iter1, left1, out1) => latent.direction.quotients_loop0.body d iter1
      left1 out1)
    (iter, left, out)

/-- [pingo::latent::direction::quotients]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.quotients
  (x : Array wide.Wide 2#usize) (d : Std.U128) (steps : Std.U32) :
  Result (Array Std.U128 2#usize)
  := do
  let w ← Array.index_usize x 0#usize
  let i ← wide.Wide.down w steps
  let i1 ← lift (IScalar.hcast .U128 i)
  let w1 ← Array.index_usize x 1#usize
  let i2 ← wide.Wide.down w1 steps
  let i3 ← lift (IScalar.hcast .U128 i2)
  let w2 ← Array.index_usize x 0#usize
  let (_, i4) ← wide.Wide.halves w2
  let i5 ← 128#u32 - steps
  let i6 ← i4 <<< i5
  let w3 ← Array.index_usize x 1#usize
  let (_, i7) ← wide.Wide.halves w3
  let i8 ← 128#u32 - steps
  let i9 ← i7 <<< i8
  latent.direction.quotients_loop0 { start := 0#u32, «end» := steps } d
    (Array.make 2#usize [ i1, i3 ]) (Array.make 2#usize [ i6, i9 ])

/-- [pingo::latent::direction::ring]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.ring
  (x : Std.I128) (y : Std.I128) : Result (wide.Wide × Bool) := do
  let w ← wide.Wide.product x x
  let w1 ← wide.Wide.product y y
  let square ← wide.Wide.plus w w1
  let i ← 1#i128 <<< 98#i32
  let i1 ← i + 1#i128
  let w2 ← wide.Wide.of i1
  let low ← wide.Wide.up w2 106#u32
  let i2 ← 1#i128 <<< 102#i32
  let i3 ← i2 - 1#i128
  let w3 ← wide.Wide.of i3
  let high ← wide.Wide.up w3 106#u32
  let w4 ← wide.Wide.minus square low
  let (i4, _) ← wide.Wide.halves w4
  let w5 ← wide.Wide.minus high square
  let (i5, _) ← wide.Wide.halves w5
  let i6 ← lift (i4 ||| i5)
  let outside ← core.hint.black_box i6
  let i7 ← outside >>> 127#i32
  ok (square, decide (i7 = 0#u128))

/-- [pingo::latent::direction::of_coins]: loop body 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.of_coins_loop0_loop0.body
  (points : Array (Array Std.I128 2#usize) 129#usize) (j : Std.Usize)
  (r : Std.U128) (n : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (sizes : Array wide.Wide 2#usize) (signs : Array Std.U64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array wide.Wide
    2#usize) × (Array Std.U64 2#usize)) ((Array wide.Wide 2#usize) × (Array
    Std.U64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sizes, signs))
  | some l =>
    let a ← Array.index_usize points j
    let i ← Array.index_usize a l
    let i1 ← wide.negative i
    let signs1 ← Array.update signs l i1
    let i2 ← Array.index_usize signs1 l
    let a1 ← Array.index_usize points j
    let i3 ← Array.index_usize a1 l
    let i4 ← core.num.I128.wrapping_neg i3
    let a2 ← Array.index_usize points j
    let i5 ← Array.index_usize a2 l
    let size ← wide.pick i2 i4 i5
    let i6 ← lift (UScalar.hcast .I128 r)
    let w ← wide.Wide.product size i6
    let i7 ← Array.index_usize signs1 l
    let i8 ← lift (core.num.U128.wrapping_sub n 1#u128)
    let i9 ← lift (UScalar.hcast .I128 i8)
    let i10 ← wide.pick i7 i9 0#i128
    let w1 ← wide.Wide.of i10
    let w2 ← wide.Wide.plus w w1
    let a3 ← Array.update sizes l w2
    ok (cont (iter1, a3, signs1))

/-- [pingo::latent::direction::of_coins]: loop 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.of_coins_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (points : Array (Array Std.I128 2#usize) 129#usize) (j : Std.Usize)
  (r : Std.U128) (n : Std.U128) (sizes : Array wide.Wide 2#usize)
  (signs : Array Std.U64 2#usize) :
  Result ((Array wide.Wide 2#usize) × (Array Std.U64 2#usize))
  := do
  loop
    (fun (iter1, sizes1, signs1) => latent.direction.of_coins_loop0_loop0.body
      points j r n iter1 sizes1 signs1)
    (iter, sizes, signs)

/-- [pingo::latent::direction::of_coins]: loop body 2:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.of_coins_loop0_loop1.body
  (j : Std.Usize) (signs : Array Std.U64 2#usize) (q : Array Std.U128 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (Array Std.I128 258#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I128 258#usize))) (zeroize.Zeroizing (Array Std.I128
    258#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let i ← Array.index_usize signs l
    let i1 ← Array.index_usize q l
    let i2 ← lift (UScalar.hcast .I128 i1)
    let i3 ← core.num.I128.wrapping_neg i2
    let i4 ← Array.index_usize q l
    let i5 ← lift (UScalar.hcast .I128 i4)
    let i6 ← wide.pick i i3 i5
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 258#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) z
    let i7 ← 2#usize * j
    let i8 ← i7 + l
    let a1 ← Array.update a i8 i6
    let z1 := deref_mut_back a1
    ok (cont (iter1, z1))

/-- [pingo::latent::direction::of_coins]: loop 2:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.of_coins_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (Array Std.I128 258#usize)) (j : Std.Usize)
  (signs : Array Std.U64 2#usize) (q : Array Std.U128 2#usize) :
  Result (zeroize.Zeroizing (Array Std.I128 258#usize))
  := do
  loop
    (fun (iter1, z1) => latent.direction.of_coins_loop0_loop1.body j signs q
      iter1 z1)
    (iter, z)

/-- [pingo::latent::direction::of_coins]: loop body 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.of_coins_loop0.body
  (s : Array (Array Std.U64 3#usize) 128#usize)
  (points : Array (Array Std.I128 2#usize) 129#usize)
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (Array Std.I128 258#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I128 258#usize))) (zeroize.Zeroizing (Array Std.I128
    258#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some j =>
    let «from» ←
      if j > 0#usize
      then do
           let i ← j - 1#usize
           Array.index_usize s i
      else ok (Array.repeat 3#usize 0#u64)
    let i ← j + 1#usize
    let i1 ← latent.direction.PAIRS
    let «to» ←
      if i < i1
      then Array.index_usize s j
      else ok (Array.repeat 3#usize 0#u64)
    let (gap, _) ← latent.direction.minus «to» «from»
    let i2 ← Array.index_usize gap 2#usize
    let i3 ← lift (UScalar.hcast .I128 i2)
    let w ← wide.Wide.of i3
    let w1 ← wide.Wide.up w 64#u32
    let i4 ← Array.index_usize gap 1#usize
    let i5 ← lift (UScalar.hcast .I128 i4)
    let w2 ← wide.Wide.of i5
    let w3 ← wide.Wide.plus w1 w2
    let w4 ← wide.Wide.up w3 64#u32
    let i6 ← Array.index_usize gap 0#usize
    let i7 ← lift (UScalar.hcast .I128 i6)
    let w5 ← wide.Wide.of i7
    let gap1 ← wide.Wide.plus w4 w5
    let a ← Array.index_usize points j
    let i8 ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize points j
    let i9 ← Array.index_usize a1 1#usize
    let (w6, _) ← latent.direction.ring i8 i9
    let a2 ← latent.direction.roots (Array.make 2#usize [ gap1, w6 ]) 104#u32
    let r ← Array.index_usize a2 0#usize
    let n ← Array.index_usize a2 1#usize
    let n1 ← n <<< 16#i32
    let sizes := Array.repeat 2#usize wide.Wide.ZERO
    let signs := Array.repeat 2#usize 0#u64
    let (sizes1, signs1) ←
      latent.direction.of_coins_loop0_loop0
        { start := 0#usize, «end» := 2#usize } points j r n1 sizes signs
    let q ← latent.direction.quotients sizes1 n1 81#u32
    let z1 ←
      latent.direction.of_coins_loop0_loop1
        { start := 0#usize, «end» := 2#usize } z j signs1 q
    ok (cont (iter1, z1))

/-- [pingo::latent::direction::of_coins]: loop 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.of_coins_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : Array (Array Std.U64 3#usize) 128#usize)
  (points : Array (Array Std.I128 2#usize) 129#usize)
  (z : zeroize.Zeroizing (Array Std.I128 258#usize)) :
  Result (zeroize.Zeroizing (Array Std.I128 258#usize))
  := do
  loop
    (fun (iter1, z1) => latent.direction.of_coins_loop0.body s points iter1 z1)
    (iter, z)

/-- [pingo::latent::direction::of_coins]: loop body 3:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.of_coins_loop1.body
  (z : zeroize.Zeroizing (Array Std.I128 258#usize))
  (iter : core.ops.range.Range Std.Usize) (square : wide.Wide) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide) wide.Wide)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done square)
  | some t =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 258#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← Array.index_usize a t
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 258#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← Array.index_usize a1 t
    let w ← wide.Wide.product i i1
    let square1 ← wide.Wide.plus square w
    ok (cont (iter1, square1))

/-- [pingo::latent::direction::of_coins]: loop 3:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.of_coins_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (Array Std.I128 258#usize)) (square : wide.Wide) :
  Result wide.Wide
  := do
  loop
    (fun (iter1, square1) => latent.direction.of_coins_loop1.body z iter1
      square1)
    (iter, square)

/-- [pingo::latent::direction::of_coins]: loop body 4:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.of_coins_loop2.body
  (z : zeroize.Zeroizing (Array Std.I128 258#usize)) (inverse : Std.I128)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 258#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← Array.index_usize a t
    let w ← wide.Wide.product i inverse
    let i1 ← wide.Wide.down w 96#u32
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [pingo::latent::direction::of_coins]: loop 4:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.of_coins_loop2
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (Array Std.I128 258#usize)) (inverse : Std.I128)
  (out : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, out1) => latent.direction.of_coins_loop2.body z inverse iter1
      out1)
    (iter, out)

/-- [pingo::latent::direction::of_coins]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.of_coins
  (s : Array (Array Std.U64 3#usize) 128#usize)
  (points : Array (Array Std.I128 2#usize) 129#usize) :
  Result (alloc.vec.Vec Std.I128)
  := do
  let a := Array.repeat 258#usize 0#i128
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 258#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← latent.direction.PAIRS
  let z1 ←
    latent.direction.of_coins_loop0 { start := 0#usize, «end» := i } s points z
  let square ←
    latent.direction.of_coins_loop1 { start := 0#usize, «end» := params.DIM }
      z1 wide.Wide.ZERO
  let i1 ← 1#u128 <<< 64#i32
  let w ← wide.Wide.up square 32#u32
  let i2 ← wide.Wide.root w
  let i3 ← lift (IScalar.hcast .U128 i2)
  let i4 ← glaze.fixed.wide_div i1 0#u128 i3
  let inverse ← lift (UScalar.hcast .I128 i4)
  let out := alloc.vec.Vec.with_capacity Std.I128 params.DIM
  latent.direction.of_coins_loop2 { start := 0#usize, «end» := params.DIM } z1
    inverse out

/-- [pingo::latent::direction::coordinate]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.coordinate
  (d : glaze.draw.Draw) : Result (Std.I128 × glaze.draw.Draw) := do
  let a := Array.repeat 16#usize 0#u8
  let b ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a1
      { «end» := 14#usize }
  let (d1, s1) ← glaze.draw.Draw.fill d s
  let a2 := index_mut_back s1
  let b1 := deref_mut_back a2
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      16#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let i ← lift (core.num.U128.from_le_bytes a3)
  let i1 ← 1#u128 <<< 105#i32
  let i2 ← i1 - 1#u128
  let i3 ← lift (i &&& i2)
  let i4 ← lift (UScalar.hcast .I128 i3)
  let i5 ← 1#i128 <<< 104#i32
  let i6 ← lift (core.num.I128.wrapping_sub i4 i5)
  ok (i6, d1)

/-- [pingo::latent::direction::draw]: loop body 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.draw_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (s : zeroize.Zeroizing (Array (Array Std.U64 3#usize) 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (Array (Array Std.U64 3#usize) 128#usize)))
    (glaze.draw.Draw × (zeroize.Zeroizing (Array (Array Std.U64 3#usize)
    128#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, s))
  | some j =>
    let (i, d1) ← glaze.draw.Draw.u64 d
    let (i1, d2) ← glaze.draw.Draw.u64 d1
    let (i2, d3) ← glaze.draw.Draw.u64 d2
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 128#usize (Array.Insts.ZeroizeZeroize
        3#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) s
    let a1 ←
      Array.update a j (Array.make 3#usize [ i, i1, i2 ] : Array Std.U64
        3#usize)
    let z := deref_mut_back a1
    ok (cont (iter1, d3, z))

/-- [pingo::latent::direction::draw]: loop 1:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.draw_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (s : zeroize.Zeroizing (Array (Array Std.U64 3#usize) 128#usize)) :
  Result (glaze.draw.Draw × (zeroize.Zeroizing (Array (Array Std.U64 3#usize)
    128#usize)))
  := do
  loop
    (fun (iter1, d1, s1) => latent.direction.draw_loop0_loop0.body iter1 d1 s1)
    (iter, d, s)

/-- [pingo::latent::direction::draw]: loop body 3:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.draw_loop0_loop1_loop0.body
  (j : Std.Usize) (d : glaze.draw.Draw)
  (points : zeroize.Zeroizing (Array (Array Std.I128 2#usize) 129#usize)) :
  Result (ControlFlow (glaze.draw.Draw × (zeroize.Zeroizing (Array (Array
    Std.I128 2#usize) 129#usize))) (glaze.draw.Draw × (zeroize.Zeroizing (Array
    (Array Std.I128 2#usize) 129#usize))))
  := do
  let (i, d1) ← latent.direction.coordinate d
  let (i1, d2) ← latent.direction.coordinate d1
  let (a, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 129#usize (Array.Insts.ZeroizeZeroize 2#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes))) points
  let a1 ←
    Array.update a j (Array.make 2#usize [ i, i1 ] : Array Std.I128 2#usize)
  let points1 := deref_mut_back a1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      129#usize (Array.Insts.ZeroizeZeroize 2#usize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes))) points1
  let a3 ← Array.index_usize a2 j
  let i2 ← Array.index_usize a3 0#usize
  let a4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      129#usize (Array.Insts.ZeroizeZeroize 2#usize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes))) points1
  let a5 ← Array.index_usize a4 j
  let i3 ← Array.index_usize a5 1#usize
  let (_, b) ← latent.direction.ring i2 i3
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then ok (done (d2, points1))
  else ok (cont (d2, points1))

/-- [pingo::latent::direction::draw]: loop 3:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.draw_loop0_loop1_loop0
  (d : glaze.draw.Draw)
  (points : zeroize.Zeroizing (Array (Array Std.I128 2#usize) 129#usize))
  (j : Std.Usize) :
  Result (glaze.draw.Draw × (zeroize.Zeroizing (Array (Array Std.I128 2#usize)
    129#usize)))
  := do
  loop
    (fun (d1, points1) => latent.direction.draw_loop0_loop1_loop0.body j d1
      points1)
    (d, points)

/-- [pingo::latent::direction::draw]: loop body 2:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.draw_loop0_loop1.body
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (points : zeroize.Zeroizing (Array (Array Std.I128 2#usize) 129#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (Array (Array Std.I128 2#usize) 129#usize)))
    (glaze.draw.Draw × (zeroize.Zeroizing (Array (Array Std.I128 2#usize)
    129#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, points))
  | some j =>
    let (d1, points1) ← latent.direction.draw_loop0_loop1_loop0 d points j
    ok (cont (iter1, d1, points1))

/-- [pingo::latent::direction::draw]: loop 2:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.draw_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (points : zeroize.Zeroizing (Array (Array Std.I128 2#usize) 129#usize)) :
  Result (glaze.draw.Draw × (zeroize.Zeroizing (Array (Array Std.I128 2#usize)
    129#usize)))
  := do
  loop
    (fun (iter1, d1, points1) => latent.direction.draw_loop0_loop1.body iter1
      d1 points1)
    (iter, d, points)

/-- [pingo::latent::direction::draw]: loop body 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop_body]
def _root_.pingo.latent.direction.draw_loop0.body
  (d : glaze.draw.Draw)
  (s : zeroize.Zeroizing (Array (Array Std.U64 3#usize) 128#usize)) :
  Result (ControlFlow (glaze.draw.Draw × (zeroize.Zeroizing (Array (Array
    Std.U64 3#usize) 128#usize))) ((alloc.vec.Vec Std.I128) × glaze.draw.Draw))
  := do
  let i ← latent.direction.PAIRS
  let i1 ← i - 1#usize
  let (d1, s1) ←
    latent.direction.draw_loop0_loop0 { start := 0#usize, «end» := i1 } d s
  let (a, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 128#usize (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) s1
  let a1 ← latent.direction.sort a
  let s2 := deref_mut_back a1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      128#usize (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) s2
  let i2 ← latent.direction.PAIRS
  let i3 ← i2 - 2#usize
  let a3 ← Array.index_usize a2 i3
  let i4 ← Array.index_usize a3 2#usize
  let i5 ← i4 >>> 63#i32
  let b ← ct.open core.core.marker.CopyBool (i5 = 1#u64)
  if b
  then
    let a4 := Array.repeat 2#usize 0#i128
    let a5 := Array.repeat 129#usize a4
    let points ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 129#usize
        (Array.Insts.ZeroizeZeroize 2#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes))) a5
    let i6 ← latent.direction.PAIRS
    let (d2, points1) ←
      latent.direction.draw_loop0_loop1 { start := 0#usize, «end» := i6 } d1
        points
    let a6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (Array.Insts.ZeroizeZeroize
        3#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) s2
    let a7 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 129#usize (Array.Insts.ZeroizeZeroize
        2#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)))
        points1
    let v ← latent.direction.of_coins a6 a7
    ok (done (v, d2))
  else ok (cont (d1, s2))

/-- [pingo::latent::direction::draw]: loop 0:
    Source: 'glaze/shared/src/latent/direction.rs' -/
@[rust_loop]
def _root_.pingo.latent.direction.draw_loop0
  (d : glaze.draw.Draw)
  (s : zeroize.Zeroizing (Array (Array Std.U64 3#usize) 128#usize)) :
  Result ((alloc.vec.Vec Std.I128) × glaze.draw.Draw)
  := do
  loop
    (fun (d1, s1) => latent.direction.draw_loop0.body d1 s1)
    (d, s)

/-- [pingo::latent::direction::draw]:
    Source: 'glaze/shared/src/latent/direction.rs' -/
def _root_.pingo.latent.direction.draw
  (d : glaze.draw.Draw) :
  Result ((alloc.vec.Vec Std.I128) × glaze.draw.Draw)
  := do
  let a := Array.repeat 3#usize 0#u64
  let a1 := Array.repeat 128#usize a
  let s ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) a1
  latent.direction.draw_loop0 d s

end pingo
