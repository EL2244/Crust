-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
import Rust.RimeWider.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

variable [X : Ext]

/-- [rime_wider::wide::magnitude]:
    Source: 'rime-wider/src/wide.rs' -/
def _root_.rime_wider.wide.magnitude (x : Std.I128) : Result (Std.U128 × Std.U64) := do
  let i ← x >>> 127#i32
  let sign ← lift (IScalar.hcast .U128 i)
  let i1 ← lift (IScalar.hcast .U128 x)
  let i2 ← lift (i1 ^^^ sign)
  let i3 ← lift (core.num.U128.wrapping_sub i2 sign)
  let i4 ← lift (UScalar.cast .U64 sign)
  let i5 ← core.hint.black_box i4
  ok (i3, i5)

/-- [rime_wider::wide::WORDS]
    Source: 'rime-wider/src/wide.rs' -/
@[global_simps, irreducible] def _root_.rime_wider.wide.WORDS : Std.Usize := 6#usize

/-- [rime_wider::wide::reaches]: loop body 0:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop_body]
def _root_.rime_wider.wide.reaches_loop.body
  (iter : core.ops.range.Range Std.Usize) (a : wide.Wide) (b : wide.Wide)
  (borrow : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide × wide.Wide
    × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done borrow)
  | some j =>
    let i ← 1#u128 <<< 64#i32
    let i1 ← Array.index_usize a j
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i + i2
    let i4 ← Array.index_usize b j
    let i5 ← lift (UScalar.cast .U128 i4)
    let i6 ← i3 - i5
    let cur ← i6 - borrow
    let i7 ← cur >>> 64#i32
    let borrow1 ← 1#u128 - i7
    ok (cont (iter1, a, b, borrow1))

/-- [rime_wider::wide::reaches]: loop 0:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop]
def _root_.rime_wider.wide.reaches_loop
  (iter : core.ops.range.Range Std.Usize) (a : wide.Wide) (b : wide.Wide)
  (borrow : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, a1, b1, borrow1) => wide.reaches_loop.body iter1 a1 b1
      borrow1)
    (iter, a, b, borrow)

/-- [rime_wider::wide::reaches]:
    Source: 'rime-wider/src/wide.rs' -/
def _root_.rime_wider.wide.reaches (a : wide.Wide) (b : wide.Wide) : Result Std.U64 := do
  let borrow ←
    wide.reaches_loop { start := 0#usize, «end» := wide.WORDS } a b 0#u128
  let i ← lift (UScalar.cast .U64 borrow)
  let i1 ← lift (core.num.U64.wrapping_sub i 1#u64)
  core.hint.black_box i1

/-- [rime_wider::wide::less_one]: loop body 0:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop_body]
def _root_.rime_wider.wide.less_one_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : wide.Wide)
  (out : Array Std.U64 6#usize) (borrow : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide × (Array
    Std.U64 6#usize) × Std.U128) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 1#u128 <<< 64#i32
    let i1 ← Array.index_usize x j
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i + i2
    let cur ← i3 - borrow
    let i4 ← lift (UScalar.cast .U64 cur)
    let a ← Array.update out j i4
    let i5 ← cur >>> 64#i32
    let borrow1 ← 1#u128 - i5
    ok (cont (iter1, x, a, borrow1))

/-- [rime_wider::wide::less_one]: loop 0:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop]
def _root_.rime_wider.wide.less_one_loop
  (iter : core.ops.range.Range Std.Usize) (x : wide.Wide)
  (out : Array Std.U64 6#usize) (borrow : Std.U128) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, x1, out1, borrow1) => wide.less_one_loop.body iter1 x1 out1
      borrow1)
    (iter, x, out, borrow)

/-- [rime_wider::wide::less_one]:
    Source: 'rime-wider/src/wide.rs' -/
def _root_.rime_wider.wide.less_one (x : wide.Wide) (down : Std.U64) : Result wide.Wide := do
  let out := Array.repeat 6#usize 0#u64
  let borrow ← lift (UScalar.cast .U128 down)
  let out1 ←
    wide.less_one_loop { start := 0#usize, «end» := wide.WORDS } x out borrow
  ok out1

/-- [rime_wider::wide::times]: loop body 1:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop_body]
def _root_.rime_wider.wide.times_loop0_loop0.body
  (words : Array Std.U64 2#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : wide.Wide)
  (out : Array Std.U64 6#usize) (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide × (Array
    Std.U64 6#usize) × Std.U128) (wide.Wide × (Array Std.U64 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, out))
  | some j =>
    let i ← j + k
    let i1 ← Array.index_usize out i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← Array.index_usize x j
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← Array.index_usize words k
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← i4 * i6
    let i8 ← i2 + i7
    let cur ← i8 + carry
    let i9 ← j + k
    let i10 ← lift (UScalar.cast .U64 cur)
    let a ← Array.update out i9 i10
    let carry1 ← cur >>> 64#i32
    ok (cont (iter1, x, a, carry1))

/-- [rime_wider::wide::times]: loop 1:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop]
def _root_.rime_wider.wide.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : wide.Wide)
  (words : Array Std.U64 2#usize) (out : Array Std.U64 6#usize) (k : Std.Usize)
  (carry : Std.U128) :
  Result (wide.Wide × (Array Std.U64 6#usize))
  := do
  loop
    (fun (iter1, x1, out1, carry1) => wide.times_loop0_loop0.body words k iter1
      x1 out1 carry1)
    (iter, x, out, carry)

/-- [rime_wider::wide::times]: loop body 0:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop_body]
def _root_.rime_wider.wide.times_loop0.body
  (words : Array Std.U64 2#usize) (iter : core.ops.range.Range Std.Usize)
  (x : wide.Wide) (out : Array Std.U64 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide × (Array
    Std.U64 6#usize)) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← wide.WORDS - k
    let (x1, out1) ←
      wide.times_loop0_loop0 { start := 0#usize, «end» := i } x words out k
        0#u128
    ok (cont (iter1, x1, out1))

/-- [rime_wider::wide::times]: loop 0:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop]
def _root_.rime_wider.wide.times_loop0
  (iter : core.ops.range.Range Std.Usize) (x : wide.Wide)
  (words : Array Std.U64 2#usize) (out : Array Std.U64 6#usize) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, x1, out1) => wide.times_loop0.body words iter1 x1 out1)
    (iter, x, out)

/-- [rime_wider::wide::times]:
    Source: 'rime-wider/src/wide.rs' -/
def _root_.rime_wider.wide.times (x : wide.Wide) (a : Std.U128) : Result wide.Wide := do
  let i ← lift (UScalar.cast .U64 a)
  let i1 ← a >>> 64#i32
  let i2 ← lift (UScalar.cast .U64 i1)
  let out := Array.repeat 6#usize 0#u64
  let out1 ←
    wide.times_loop0 { start := 0#usize, «end» := 2#usize } x
      (Array.make 2#usize [ i, i2 ]) out
  ok out1

/-- [rime_wider::wide::product]:
    Source: 'rime-wider/src/wide.rs' -/
def _root_.rime_wider.wide.product (a : Std.U128) (b : Std.U128) : Result wide.Wide := do
  let x := Array.repeat 6#usize 0#u64
  let i ← lift (UScalar.cast .U64 a)
  let x1 ← Array.update x 0#usize i
  let i1 ← a >>> 64#i32
  let i2 ← lift (UScalar.cast .U64 i1)
  let x2 ← Array.update x1 1#usize i2
  wide.times x2 b

/-- [rime_wider::wide::add]: loop body 0:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop_body]
def _root_.rime_wider.wide.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : wide.Wide) (y : wide.Wide)
  (out : Array Std.U64 6#usize) (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide × wide.Wide
    × (Array Std.U64 6#usize) × Std.U128) (Array Std.U64 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize x j
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← Array.index_usize y j
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← i1 + i3
    let cur ← i4 + carry
    let i5 ← lift (UScalar.cast .U64 cur)
    let a ← Array.update out j i5
    let carry1 ← cur >>> 64#i32
    ok (cont (iter1, x, y, a, carry1))

/-- [rime_wider::wide::add]: loop 0:
    Source: 'rime-wider/src/wide.rs' -/
@[rust_loop]
def _root_.rime_wider.wide.add_loop
  (iter : core.ops.range.Range Std.Usize) (x : wide.Wide) (y : wide.Wide)
  (out : Array Std.U64 6#usize) (carry : Std.U128) :
  Result (Array Std.U64 6#usize)
  := do
  loop
    (fun (iter1, x1, y1, out1, carry1) => wide.add_loop.body iter1 x1 y1 out1
      carry1)
    (iter, x, y, out, carry)

/-- [rime_wider::wide::add]:
    Source: 'rime-wider/src/wide.rs' -/
def _root_.rime_wider.wide.add (x : wide.Wide) (y : wide.Wide) : Result wide.Wide := do
  let out := Array.repeat 6#usize 0#u64
  let out1 ←
    wide.add_loop { start := 0#usize, «end» := wide.WORDS } x y out 0#u128
  ok out1

end rime_wider
