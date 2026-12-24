-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::rule::lt]:
    Source: 'rime/src/rule.rs' -/
def _root_.rime.rule.lt (x : Std.U128) (y : Std.U128) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 x)
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← lift (UScalar.cast .U64 y)
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← lift (core.num.U128.wrapping_sub i1 i3)
  let low ← i4 >>> 127#i32
  let i5 ← x >>> 64#i32
  let i6 ← y >>> 64#i32
  let i7 ← lift (core.num.U128.wrapping_sub i5 i6)
  let i8 ← lift (core.num.U128.wrapping_sub i7 low)
  let i9 ← i8 >>> 127#i32
  let i10 ← lift (UScalar.cast .U64 i9)
  core.hint.black_box i10

/-- [rime::rule::le_shl32]:
    Source: 'rime/src/rule.rs' -/
def _root_.rime.rule.le_shl32 (x : Std.U128) (y : Std.U128) : Result Std.U64 := do
  let i ← y >>> 96#i32
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← y <<< 32#i32
  let i3 ← rule.lt i2 x
  let i4 ← lift (1#u64 ^^^ i3)
  ok (i1 ||| i4)

/-- [rime::rule::mul_shr96]:
    Source: 'rime/src/rule.rs' -/
def _root_.rime.rule.mul_shr96 (x : Std.U128) (y : Std.U128) : Result Std.U128 := do
  let x1 ← x >>> 64#i32
  let i ← lift (UScalar.cast .U64 x)
  let x0 ← lift (UScalar.cast .U128 i)
  let y1 ← y >>> 64#i32
  let i1 ← lift (UScalar.cast .U64 y)
  let y0 ← lift (UScalar.cast .U128 i1)
  let low ← x0 * y0
  let i2 ← x1 * y0
  let i3 ← x0 * y1
  let mid ← i2 + i3
  let i4 ← low >>> 64#i32
  let i5 ← lift (UScalar.cast .U64 mid)
  let i6 ← lift (UScalar.cast .U128 i5)
  let sum ← i4 + i6
  let i7 ← x1 * y1
  let i8 ← mid >>> 64#i32
  let i9 ← i7 + i8
  let i10 ← sum >>> 64#i32
  let high ← i9 + i10
  let i11 ← 1#u128 <<< 32#i32
  let i12 ← high * i11
  let i13 ← lift (UScalar.cast .U64 sum)
  let i14 ← lift (UScalar.cast .U128 i13)
  let i15 ← i14 >>> 32#i32
  i12 + i15

/-- [rime::rule::select]:
    Source: 'rime/src/rule.rs' -/
def _root_.rime.rule.select
  (bit : Std.U64) (x : Std.U128) (y : Std.U128) : Result Std.U128 := do
  let i ← lift (core.num.U64.wrapping_sub 0#u64 bit)
  let m ← core.hint.black_box i
  let i1 ← x >>> 64#i32
  let x1 ← lift (UScalar.cast .U64 i1)
  let x0 ← lift (UScalar.cast .U64 x)
  let i2 ← y >>> 64#i32
  let y1 ← lift (UScalar.cast .U64 i2)
  let y0 ← lift (UScalar.cast .U64 y)
  let i3 ← lift (x1 ^^^ y1)
  let i4 ← lift (m &&& i3)
  let i5 ← lift (y1 ^^^ i4)
  let i6 ← lift (UScalar.cast .U128 i5)
  let i7 ← i6 <<< 64#i32
  let i8 ← lift (x0 ^^^ y0)
  let i9 ← lift (m &&& i8)
  let i10 ← lift (y0 ^^^ i9)
  let i11 ← lift (UScalar.cast .U128 i10)
  ok (i7 ||| i11)

/-- [rime::rule::at_least_zero]:
    Source: 'rime/src/rule.rs' -/
def _root_.rime.rule.at_least_zero (x : Std.I128) : Result Std.U128 := do
  let i ← lift (IScalar.hcast .U128 x)
  let i1 ← i >>> 127#i32
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← lift (IScalar.hcast .U128 x)
  rule.select i2 0#u128 i3

/-- [rime::rule::exp]: loop body 0:
    Source: 'rime/src/rule.rs' -/
@[rust_loop_body]
def _root_.rime.rule.exp_loop.body
  (t : Array Std.U128 80#usize) (x : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (a : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← x >>> j
    let i1 ← lift (i &&& 1#u128)
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← Array.index_usize t j
    let i4 ← rule.mul_shr96 a i3
    let a1 ← rule.select i2 i4 a
    ok (cont (iter1, a1))

/-- [rime::rule::exp]: loop 0:
    Source: 'rime/src/rule.rs' -/
@[rust_loop]
def _root_.rime.rule.exp_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U128 80#usize)
  (x : Std.U128) (a : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, a1) => rule.exp_loop.body t x iter1 a1)
    (iter, a)

/-- [rime::rule::exp]:
    Source: 'rime/src/rule.rs' -/
def _root_.rime.rule.exp
  (t : Array Std.U128 80#usize) (x : Std.I128) : Result Std.U128 := do
  let x1 ← rule.at_least_zero x
  let i ← 1#u128 <<< 80#i32
  let i1 ← rule.lt x1 i
  let i2 ← 1#u128 <<< 80#i32
  let i3 ← i2 - 1#u128
  let x2 ← rule.select i1 x1 i3
  let a ← 1#u128 <<< 96#i32
  rule.exp_loop { start := 0#usize, «end» := 80#usize } t x2 a

/-- [rime::rule::root]: loop body 0:
    Source: 'rime/src/rule.rs' -/
@[rust_loop_body]
def _root_.rime.rule.root_loop.body
  (x : Std.U128) (iter : core.ops.range.Range Std.U32) (r : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done r)
  | some step =>
    let i ← 63#u32 - step
    let i1 ← 1#u128 <<< i
    let c ← r + i1
    let i2 ← c * c
    let i3 ← rule.lt x i2
    let r1 ← rule.select i3 r c
    ok (cont (iter1, r1))

/-- [rime::rule::root]: loop 0:
    Source: 'rime/src/rule.rs' -/
@[rust_loop]
def _root_.rime.rule.root_loop
  (iter : core.ops.range.Range Std.U32) (x : Std.U128) (r : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, r1) => rule.root_loop.body x iter1 r1)
    (iter, r)

/-- [rime::rule::root]:
    Source: 'rime/src/rule.rs' -/
@[reducible]
def _root_.rime.rule.root (x : Std.U128) : Result Std.U128 := do
  rule.root_loop { start := 0#u32, «end» := 64#u32 } x 0#u128

/-- [rime::rule::decide]:
    Source: 'rime/src/rule.rs' -/
def _root_.rime.rule.decide
  (p : params.Place) (z : Std.U64) (t : Array Std.U128 80#usize)
  (eqg : Array Std.I64 3#usize) (u : Std.U64) (v : Std.U64) (halved : Std.U32)
  :
  Result Std.U8
  := do
  let e ← Array.index_usize eqg 0#usize
  let q ← Array.index_usize eqg 1#usize
  let g ← Array.index_usize eqg 2#usize
  let i ← lift (UScalar.hcast .I128 p.ceiling)
  let i1 ← lift (IScalar.cast .I128 q)
  let i2 ← rule.at_least_zero i1
  let i3 ← lift (UScalar.hcast .I128 i2)
  let room ← i - i3
  let level ← lift (UScalar.cast .U128 p.forcing)
  let i4 ← 1#u128 <<< 32#i32
  let floor ← level * i4
  let i5 ← rule.at_least_zero room
  let i6 ← 2#u32 * halved
  let i7 ← 65#u32 - i6
  let i8 ← 1#u128 <<< i7
  let i9 ← i5 * i8
  let i10 ← lift (UScalar.cast .U128 z)
  let i11 ← i9 * i10
  let i12 ← rule.root i11
  let r ← i12 <<< halved
  let i13 ← lift (IScalar.cast .I128 e)
  let i14 ← 1#i128 <<< 32#i32
  let i15 ← i13 * i14
  let a ← rule.exp t i15
  let i16 ← lift (IScalar.cast .I128 e)
  let i17 ← i16 + room
  let i18 ← 1#i128 <<< 32#i32
  let i19 ← i17 * i18
  let i20 ← lift (UScalar.hcast .I128 r)
  let i21 ← lift (IScalar.cast .I128 g)
  let i22 ← i20 * i21
  let i23 ← i22 >>> 28#i32
  let i24 ← i19 + i23
  let i25 ← i24 + 1#i128
  let blurred ← rule.exp t i25
  let i26 ← rule.lt blurred floor
  let least ← rule.select i26 blurred floor
  let i27 ← lift (UScalar.hcast .I128 blurred)
  let i28 ← lift (UScalar.hcast .I128 floor)
  let i29 ← i27 - i28
  let rise ← rule.at_least_zero i29
  let i30 ← rule.lt a floor
  let i31 ← lift (core.num.U128.wrapping_sub a least)
  let gap ← rule.select i30 rise i31
  let i32 ← lift (UScalar.cast .U128 v)
  let v1 ← i32 + 1#u128
  let i33 ← level * v1
  let forced ← rule.le_shl32 i33 blurred
  let i34 ← 1#u128 <<< 64#i32
  let i35 ← i34 - level
  let i36 ← i35 * v1
  let free ← rule.le_shl32 i36 gap
  let i37 ← lift (UScalar.cast .U128 u)
  let i38 ← rule.lt i37 level
  let i39 ← forced <<< 1#i32
  let i40 ← lift (3#u64 ^^^ i39)
  let i41 ← lift (UScalar.cast .U128 i40)
  let i42 ← free * 3#u64
  let i43 ← lift (2#u64 ^^^ i42)
  let i44 ← lift (UScalar.cast .U128 i43)
  let i45 ← rule.select i38 i41 i44
  ok (UScalar.cast .U8 i45)

/-- [rime::rule::rule]:
    Source: 'rime/src/rule.rs' -/
def _root_.rime.rule.rule
  (p : params.Place) (z : Std.U64) (t : Array Std.U128 80#usize) (e : Std.I64)
  (q : Std.I64) (g : Std.I64) (u : Std.U64) (v : Std.U64) :
  Result Std.U8
  := do
  rule.decide p z t (Array.make 3#usize [ e, q, g ]) u v 0#u32

end rime
