-- Written by code/translate.sh from the crate clmul. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Clmul.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace clmul

/-- Trait implementation: [clmul::{impl clmul::Element for T}]
    Source: 'common/clmul/src/lib.rs' -/
@[reducible]
def _root_.clmul.Element.Blanket {T : Type} (coreconvertAsRefTArrayU644Inst :
  core.convert.AsRef T (Array Std.U64 4#usize)) (coreconvertAsMutTArrayU644Inst
  : core.convert.AsMut T (Array Std.U64 4#usize)) : Element T := {
  coreconvertAsRefSelfArrayU644Inst := coreconvertAsRefTArrayU644Inst
  coreconvertAsMutSelfArrayU644Inst := coreconvertAsMutTArrayU644Inst
}

/-- [clmul::{impl core::clone::Clone for clmul::Plain}::clone]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.Plain.Insts.CoreCloneClone.clone (self : Plain) : Result Plain := do
  ok self

/-- Trait implementation: [clmul::{impl core::clone::Clone for clmul::Plain}]
    Source: 'common/clmul/src/lib.rs' -/
@[reducible]
def _root_.clmul.Plain.Insts.CoreCloneClone : core.clone.Clone Plain := {
  clone := Plain.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [clmul::{impl core::marker::Copy for clmul::Plain}]
    Source: 'common/clmul/src/lib.rs' -/
@[reducible]
def _root_.clmul.Plain.Insts.CoreMarkerCopy : core.marker.Copy Plain := {
  cloneInst := Plain.Insts.CoreCloneClone
}

/-- [clmul::{impl core::convert::AsRef<[u64; 4usize]> for clmul::Plain}::as_ref]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.Plain.Insts.CoreConvertAsRefArrayU644.as_ref
  (self : Plain) : Result (Array Std.U64 4#usize) := do
  ok self

/-- Trait implementation: [clmul::{impl core::convert::AsRef<[u64; 4usize]> for clmul::Plain}]
    Source: 'common/clmul/src/lib.rs' -/
@[reducible]
def _root_.clmul.Plain.Insts.CoreConvertAsRefArrayU644 : core.convert.AsRef Plain (Array
  Std.U64 4#usize) := {
  as_ref := Plain.Insts.CoreConvertAsRefArrayU644.as_ref
}

/-- [clmul::soft::M]
    Source: 'common/clmul/src/lib.rs' -/
@[global_simps, irreducible] def _root_.clmul.soft.M : Std.U64 := 1229782938247303441#u64

/-- [clmul::soft::word]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.word_loop0.body
  (a : Std.U64) (b : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U128 4#usize) (y : Array Std.U128 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    4#usize) × (Array Std.U128 8#usize)) ((Array Std.U128 4#usize) × (Array
    Std.U128 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some i =>
    let i1 ← soft.M <<< i
    let i2 ← lift (a &&& i1)
    let i3 ← lift (~~~ 15#u64)
    let i4 ← lift (i2 &&& i3)
    let i5 ← lift (UScalar.cast .U128 i4)
    let a1 ← Array.update x i i5
    let i6 ← soft.M <<< i
    let i7 ← lift (b &&& i6)
    let i8 ← lift (UScalar.cast .U128 i7)
    let y1 ← Array.update y i i8
    let i9 ← Array.index_usize y1 i
    let i10 ← i + 4#usize
    let a2 ← Array.update y1 i10 i9
    ok (cont (iter1, a1, a2))

/-- [clmul::soft::word]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.word_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Std.U64) (b : Std.U64)
  (x : Array Std.U128 4#usize) (y : Array Std.U128 8#usize) :
  Result ((Array Std.U128 4#usize) × (Array Std.U128 8#usize))
  := do
  loop
    (fun (iter1, x1, y1) => soft.word_loop0.body a b iter1 x1 y1)
    (iter, x, y)

/-- [clmul::soft::word]: loop body 2:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.word_loop1_loop0.body
  (x : Array Std.U128 4#usize) (y : Array Std.U128 8#usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← r + 4#usize
    let i3 ← i2 - i
    let i4 ← Array.index_usize y i3
    let i5 ← lift (core.num.U128.wrapping_mul i1 i4)
    let sum1 ← lift (sum ^^^ i5)
    ok (cont (iter1, sum1))

/-- [clmul::soft::word]: loop 2:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.word_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U128 4#usize)
  (y : Array Std.U128 8#usize) (r : Std.Usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => soft.word_loop1_loop0.body x y r iter1 sum1)
    (iter, sum)

/-- [clmul::soft::word]: loop body 1:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.word_loop1.body
  (x : Array Std.U128 4#usize) (y : Array Std.U128 8#usize)
  (iter : core.ops.range.Range Std.Usize) (low : Std.U64) (high : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some r =>
    let sum ←
      soft.word_loop1_loop0 { start := 0#usize, «end» := 4#usize } x y r 0#u128
    let i ← lift (UScalar.cast .U64 sum)
    let i1 ← soft.M <<< r
    let i2 ← lift (i &&& i1)
    let low1 ← lift (low ||| i2)
    let i3 ← sum >>> 64#i32
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← soft.M <<< r
    let i6 ← lift (i4 &&& i5)
    let high1 ← lift (high ||| i6)
    ok (cont (iter1, low1, high1))

/-- [clmul::soft::word]: loop 1:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.word_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U128 4#usize)
  (y : Array Std.U128 8#usize) (low : Std.U64) (high : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, low1, high1) => soft.word_loop1.body x y iter1 low1 high1)
    (iter, low, high)

/-- [clmul::soft::word]: loop body 3:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.word_loop2.body
  (a : Std.U64) (y : Array Std.U128 8#usize)
  (iter : core.ops.range.Range Std.Usize) (low : Std.U64) (high : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← lift (a &&& 15#u64)
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← Array.index_usize y i
    let part ← lift (core.num.U128.wrapping_mul i2 i3)
    let i4 ← lift (UScalar.cast .U64 part)
    let low1 ← lift (low ^^^ i4)
    let i5 ← part >>> 64#i32
    let i6 ← lift (UScalar.cast .U64 i5)
    let high1 ← lift (high ^^^ i6)
    ok (cont (iter1, low1, high1))

/-- [clmul::soft::word]: loop 3:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.word_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Std.U64)
  (y : Array Std.U128 8#usize) (low : Std.U64) (high : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, low1, high1) => soft.word_loop2.body a y iter1 low1 high1)
    (iter, low, high)

/-- [clmul::soft::word]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.word (a : Std.U64) (b : Std.U64) : Result (Std.U64 × Std.U64) := do
  let x := Array.repeat 4#usize 0#u128
  let y := Array.repeat 8#usize 0#u128
  let (x1, y1) ← soft.word_loop0 { start := 0#usize, «end» := 4#usize } a b x y
  let (low, high) ←
    soft.word_loop1 { start := 0#usize, «end» := 4#usize } x1 y1 0#u64 0#u64
  soft.word_loop2 { start := 0#usize, «end» := 4#usize } a y1 low high

/-- [clmul::soft::two]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.two
  (a0 : Std.U64) (a1 : Std.U64) (b0 : Std.U64) (b1 : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let low ← soft.word a0 b0
  let high ← soft.word a1 b1
  let i ← lift (a0 ^^^ a1)
  let i1 ← lift (b0 ^^^ b1)
  let (i2, i3) ← soft.word i i1
  let (i4, i5) := low
  let i6 ← lift (i2 ^^^ i4)
  let (i7, i8) := high
  let m0 ← lift (i6 ^^^ i7)
  let i9 ← lift (i3 ^^^ i5)
  let m1 ← lift (i9 ^^^ i8)
  let i10 ← lift (i5 ^^^ m0)
  let i11 ← lift (i7 ^^^ m1)
  ok (Array.make 4#usize [ i4, i10, i11, i8 ])

/-- [clmul::soft::product]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.product_loop.body
  (low : Array Std.U64 4#usize) (high : Array Std.U64 4#usize)
  (middle : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize low i
    let i2 ← Array.index_usize out i
    let i3 ← lift (i2 ^^^ i1)
    let out1 ← Array.update out i i3
    let i4 ← Array.index_usize middle i
    let i5 ← Array.index_usize low i
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← Array.index_usize high i
    let i8 ← lift (i6 ^^^ i7)
    let i9 ← i + 2#usize
    let i10 ← Array.index_usize out1 i9
    let i11 ← lift (i10 ^^^ i8)
    let out2 ← Array.update out1 i9 i11
    let i12 ← Array.index_usize high i
    let i13 ← i + 4#usize
    let i14 ← Array.index_usize out2 i13
    let i15 ← lift (i14 ^^^ i12)
    let a ← Array.update out2 i13 i15
    ok (cont (iter1, a))

/-- [clmul::soft::product]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.product_loop
  (iter : core.ops.range.Range Std.Usize) (low : Array Std.U64 4#usize)
  (high : Array Std.U64 4#usize) (middle : Array Std.U64 4#usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => soft.product_loop.body low high middle iter1 out1)
    (iter, out)

/-- [clmul::soft::product]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.product
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize a 1#usize
  let i2 ← Array.index_usize b 0#usize
  let i3 ← Array.index_usize b 1#usize
  let low ← soft.two i i1 i2 i3
  let i4 ← Array.index_usize a 2#usize
  let i5 ← Array.index_usize a 3#usize
  let i6 ← Array.index_usize b 2#usize
  let i7 ← Array.index_usize b 3#usize
  let high ← soft.two i4 i5 i6 i7
  let i8 ← Array.index_usize a 0#usize
  let i9 ← Array.index_usize a 2#usize
  let i10 ← lift (i8 ^^^ i9)
  let i11 ← Array.index_usize a 1#usize
  let i12 ← Array.index_usize a 3#usize
  let i13 ← lift (i11 ^^^ i12)
  let i14 ← Array.index_usize b 0#usize
  let i15 ← Array.index_usize b 2#usize
  let i16 ← lift (i14 ^^^ i15)
  let i17 ← Array.index_usize b 1#usize
  let i18 ← Array.index_usize b 3#usize
  let i19 ← lift (i17 ^^^ i18)
  let middle ← soft.two i10 i13 i16 i19
  let out := Array.repeat 8#usize 0#u64
  soft.product_loop { start := 0#usize, «end» := 4#usize } low high middle out

/-- [clmul::reduce]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.reduce_loop.body
  (p : Array Std.U64 8#usize) (high : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize)
  (carry : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × (Array Std.U64 4#usize)) ((Array Std.U64 4#usize) × (Array
    Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, carry))
  | some i =>
    let t ← Array.index_usize high i
    let i1 ← Array.index_usize p i
    let i2 ← lift (i1 ^^^ t)
    let i3 ← t <<< 2#i32
    let i4 ← lift (i2 ^^^ i3)
    let i5 ← t <<< 5#i32
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← t <<< 10#i32
    let i8 ← lift (i6 ^^^ i7)
    let a ← Array.update out i i8
    let i9 ← t >>> 62#i32
    let i10 ← t >>> 59#i32
    let i11 ← lift (i9 ^^^ i10)
    let i12 ← t >>> 54#i32
    let i13 ← lift (i11 ^^^ i12)
    let a1 ← Array.update carry i i13
    ok (cont (iter1, a, a1))

/-- [clmul::reduce]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def reduce_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U64 8#usize)
  (high : Array Std.U64 4#usize) (out : Array Std.U64 4#usize)
  (carry : Array Std.U64 4#usize) :
  Result ((Array Std.U64 4#usize) × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, out1, carry1) => reduce_loop.body p high iter1 out1 carry1)
    (iter, out, carry)

/-- [clmul::reduce]:
    Source: 'common/clmul/src/lib.rs' -/
def reduce (p : Array Std.U64 8#usize) : Result (Array Std.U64 4#usize) := do
  let i ← Array.index_usize p 4#usize
  let i1 ← Array.index_usize p 7#usize
  let i2 ← i1 >>> 62#i32
  let i3 ← lift (i ^^^ i2)
  let i4 ← Array.index_usize p 7#usize
  let i5 ← i4 >>> 59#i32
  let i6 ← lift (i3 ^^^ i5)
  let i7 ← Array.index_usize p 7#usize
  let i8 ← i7 >>> 54#i32
  let i9 ← lift (i6 ^^^ i8)
  let i10 ← Array.index_usize p 5#usize
  let i11 ← Array.index_usize p 6#usize
  let i12 ← Array.index_usize p 7#usize
  let out := Array.repeat 4#usize 0#u64
  let carry := Array.repeat 4#usize 0#u64
  let (out1, carry1) ←
    reduce_loop { start := 0#usize, «end» := 4#usize } p
      (Array.make 4#usize [ i9, i10, i11, i12 ]) out carry
  let i13 ← Array.index_usize out1 0#usize
  let i14 ← Array.index_usize out1 1#usize
  let i15 ← Array.index_usize carry1 0#usize
  let i16 ← lift (i14 ^^^ i15)
  let i17 ← Array.index_usize out1 2#usize
  let i18 ← Array.index_usize carry1 1#usize
  let i19 ← lift (i17 ^^^ i18)
  let i20 ← Array.index_usize out1 3#usize
  let i21 ← Array.index_usize carry1 2#usize
  let i22 ← lift (i20 ^^^ i21)
  ok (Array.make 4#usize [ i13, i16, i19, i22 ])

/-- [clmul::soft::times]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.times
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  let a1 ← soft.product a b
  reduce a1

/-- [clmul::soft::times_into]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.times_into_loop.body
  {T : Type} (ElementInst : Element T) (a : Slice T) (b : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize a i
    let a1 ← ElementInst.coreconvertAsRefSelfArrayU644Inst.as_ref t
    let t1 ← Slice.index_usize b i
    let a2 ← ElementInst.coreconvertAsRefSelfArrayU644Inst.as_ref t1
    let a3 ← soft.times a1 a2
    let (t2, index_mut_back) ← Slice.index_mut_usize out i
    let (_, as_mut_back) ←
      ElementInst.coreconvertAsMutSelfArrayU644Inst.as_mut t2
    let t3 := as_mut_back a3
    let s := index_mut_back t3
    ok (cont (iter1, s))

/-- [clmul::soft::times_into]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.times_into_loop
  {T : Type} (ElementInst : Element T) (iter : core.ops.range.Range Std.Usize)
  (out : Slice T) (a : Slice T) (b : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, out1) => soft.times_into_loop.body ElementInst a b iter1 out1)
    (iter, out)

/-- [clmul::soft::times_into]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.times_into
  {T : Type} (ElementInst : Element T) (out : Slice T) (a : Slice T)
  (b : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len out
  soft.times_into_loop ElementInst { start := 0#usize, «end» := i } out a b

/-- [clmul::times_into]:
    Source: 'common/clmul/src/lib.rs' -/
def times_into
  {T : Type} (ElementInst : Element T) (out : Slice T) (a : Slice T)
  (b : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len out
  let i1 := Slice.len a
  massert (i = i1)
  let i2 := Slice.len out
  let i3 := Slice.len b
  massert (i2 = i3)
  soft.times_into ElementInst out a b

/-- [clmul::soft::times_each]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.times_each_loop.body
  {T : Type} (ElementInst : Element T) (b : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize out i
    let a ← ElementInst.coreconvertAsRefSelfArrayU644Inst.as_ref t
    let t1 ← Slice.index_usize b i
    let a1 ← ElementInst.coreconvertAsRefSelfArrayU644Inst.as_ref t1
    let a2 ← soft.times a a1
    let (t2, index_mut_back) ← Slice.index_mut_usize out i
    let (_, as_mut_back) ←
      ElementInst.coreconvertAsMutSelfArrayU644Inst.as_mut t2
    let t3 := as_mut_back a2
    let s := index_mut_back t3
    ok (cont (iter1, s))

/-- [clmul::soft::times_each]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.times_each_loop
  {T : Type} (ElementInst : Element T) (iter : core.ops.range.Range Std.Usize)
  (out : Slice T) (b : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, out1) => soft.times_each_loop.body ElementInst b iter1 out1)
    (iter, out)

/-- [clmul::soft::times_each]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.times_each
  {T : Type} (ElementInst : Element T) (out : Slice T) (b : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len out
  soft.times_each_loop ElementInst { start := 0#usize, «end» := i } out b

/-- [clmul::times_each]:
    Source: 'common/clmul/src/lib.rs' -/
def times_each
  {T : Type} (ElementInst : Element T) (out : Slice T) (b : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len out
  let i1 := Slice.len b
  massert (i = i1)
  soft.times_each ElementInst out b

/-- [clmul::soft::square]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.square_loop.body
  (a : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 2#usize
    let i2 ← Array.index_usize a i1
    let i3 ← i % 2#usize
    let i4 ← 32#usize * i3
    let i5 ← i2 >>> i4
    let x ← lift (i5 &&& 4294967295#u64)
    let i6 ← x <<< 16#i32
    let i7 ← lift (x ||| i6)
    let x1 ← lift (i7 &&& 281470681808895#u64)
    let i8 ← x1 <<< 8#i32
    let i9 ← lift (x1 ||| i8)
    let x2 ← lift (i9 &&& 71777214294589695#u64)
    let i10 ← x2 <<< 4#i32
    let i11 ← lift (x2 ||| i10)
    let x3 ← lift (i11 &&& 1085102592571150095#u64)
    let i12 ← x3 <<< 2#i32
    let i13 ← lift (x3 ||| i12)
    let x4 ← lift (i13 &&& 3689348814741910323#u64)
    let i14 ← x4 <<< 1#i32
    let i15 ← lift (x4 ||| i14)
    let i16 ← lift (i15 &&& 6148914691236517205#u64)
    let a1 ← Array.update out i i16
    ok (cont (iter1, a1))

/-- [clmul::soft::square]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.square_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 4#usize)
  (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => soft.square_loop.body a iter1 out1)
    (iter, out)

/-- [clmul::soft::square]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.square
  (a : Array Std.U64 4#usize) : Result (Array Std.U64 4#usize) := do
  let out := Array.repeat 8#usize 0#u64
  let out1 ← soft.square_loop { start := 0#usize, «end» := 8#usize } a out
  reduce out1

/-- [clmul::soft::square_into]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.square_into_loop.body
  {T : Type} (ElementInst : Element T) (a : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize a i
    let a1 ← ElementInst.coreconvertAsRefSelfArrayU644Inst.as_ref t
    let a2 ← soft.square a1
    let (t1, index_mut_back) ← Slice.index_mut_usize out i
    let (_, as_mut_back) ←
      ElementInst.coreconvertAsMutSelfArrayU644Inst.as_mut t1
    let t2 := as_mut_back a2
    let s := index_mut_back t2
    ok (cont (iter1, s))

/-- [clmul::soft::square_into]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.square_into_loop
  {T : Type} (ElementInst : Element T) (iter : core.ops.range.Range Std.Usize)
  (out : Slice T) (a : Slice T) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, out1) => soft.square_into_loop.body ElementInst a iter1 out1)
    (iter, out)

/-- [clmul::soft::square_into]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.square_into
  {T : Type} (ElementInst : Element T) (out : Slice T) (a : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len out
  soft.square_into_loop ElementInst { start := 0#usize, «end» := i } out a

/-- [clmul::square_into]:
    Source: 'common/clmul/src/lib.rs' -/
def square_into
  {T : Type} (ElementInst : Element T) (out : Slice T) (a : Slice T) :
  Result (Slice T)
  := do
  let i := Slice.len out
  let i1 := Slice.len a
  massert (i = i1)
  soft.square_into ElementInst out a

/-- [clmul::soft::scale_add]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.scale_add_loop.body
  {T : Type} (ElementInst : Element T) (d : Slice T)
  (s : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize d i
    let a ← ElementInst.coreconvertAsRefSelfArrayU644Inst.as_ref t
    let p ← soft.times a s
    let (t1, index_mut_back) ← Slice.index_mut_usize out i
    let (x, as_mut_back) ←
      ElementInst.coreconvertAsMutSelfArrayU644Inst.as_mut t1
    let i1 ← Array.index_usize x 0#usize
    let i2 ← Array.index_usize p 0#usize
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← Array.index_usize x 1#usize
    let i5 ← Array.index_usize p 1#usize
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← Array.index_usize x 2#usize
    let i8 ← Array.index_usize p 2#usize
    let i9 ← lift (i7 ^^^ i8)
    let i10 ← Array.index_usize x 3#usize
    let i11 ← Array.index_usize p 3#usize
    let i12 ← lift (i10 ^^^ i11)
    let t2 := as_mut_back (Array.make 4#usize [ i3, i6, i9, i12 ])
    let s1 := index_mut_back t2
    ok (cont (iter1, s1))

/-- [clmul::soft::scale_add]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.scale_add_loop
  {T : Type} (ElementInst : Element T) (iter : core.ops.range.Range Std.Usize)
  (out : Slice T) (d : Slice T) (s : Array Std.U64 4#usize) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, out1) => soft.scale_add_loop.body ElementInst d s iter1 out1)
    (iter, out)

/-- [clmul::soft::scale_add]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.scale_add
  {T : Type} (ElementInst : Element T) (out : Slice T) (d : Slice T)
  (s : Array Std.U64 4#usize) :
  Result (Slice T)
  := do
  let i := Slice.len out
  soft.scale_add_loop ElementInst { start := 0#usize, «end» := i } out d s

/-- [clmul::scale_add]:
    Source: 'common/clmul/src/lib.rs' -/
def scale_add
  {T : Type} (ElementInst : Element T) (out : Slice T) (d : Slice T)
  (s : Array Std.U64 4#usize) :
  Result (Slice T)
  := do
  let i := Slice.len out
  let i1 := Slice.len d
  massert (i = i1)
  soft.scale_add ElementInst out d s

/-- [clmul::soft::dot]: loop body 1:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.dot_loop0_loop0.body
  (p : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let i ← Array.index_usize p w
    let i1 ← Array.index_usize out w
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update out w i2
    ok (cont (iter1, a))

/-- [clmul::soft::dot]: loop 1:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.dot_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize)
  (p : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => soft.dot_loop0_loop0.body p iter1 out1)
    (iter, out)

/-- [clmul::soft::dot]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.dot_loop0.body
  {T : Type} (coreconvertAsRefTArrayU644Inst : core.convert.AsRef T (Array
  Std.U64 4#usize)) (a : Slice T) (b : Slice T)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize a i
    let a1 ← coreconvertAsRefTArrayU644Inst.as_ref t
    let t1 ← Slice.index_usize b i
    let a2 ← coreconvertAsRefTArrayU644Inst.as_ref t1
    let p ← soft.product a1 a2
    let out1 ←
      soft.dot_loop0_loop0 { start := 0#usize, «end» := 8#usize } out p
    ok (cont (iter1, out1))

/-- [clmul::soft::dot]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.dot_loop0
  {T : Type} (coreconvertAsRefTArrayU644Inst : core.convert.AsRef T (Array
  Std.U64 4#usize)) (iter : core.ops.range.Range Std.Usize) (a : Slice T)
  (b : Slice T) (out : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, out1) => soft.dot_loop0.body coreconvertAsRefTArrayU644Inst a
      b iter1 out1)
    (iter, out)

/-- [clmul::soft::dot]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.dot
  {T : Type} (coreconvertAsRefTArrayU644Inst : core.convert.AsRef T (Array
  Std.U64 4#usize)) (a : Slice T) (b : Slice T) :
  Result (Array Std.U64 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u64
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← if i < i1
           then ok (Slice.len a)
           else ok (Slice.len b)
  soft.dot_loop0 coreconvertAsRefTArrayU644Inst
    { start := 0#usize, «end» := i2 } a b out

/-- [clmul::soft::inner]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.inner
  {T : Type} (coreconvertAsRefTArrayU644Inst : core.convert.AsRef T (Array
  Std.U64 4#usize)) (a : Slice T) (b : Slice T) :
  Result (Array Std.U64 4#usize)
  := do
  let a1 ← soft.dot coreconvertAsRefTArrayU644Inst a b
  reduce a1

/-- [clmul::soft::mix]: loop body 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.mix_loop0.body
  {T : Type} (ElementInst : Element T) (w : Slice T)
  (iter : core.ops.range.Range Std.Usize) (weights : Array Plain 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Plain
    8#usize)) (Array Plain 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some m =>
    let t ← Slice.index_usize w m
    let a ← ElementInst.coreconvertAsRefSelfArrayU644Inst.as_ref t
    let a1 ← Array.update weights m a
    ok (cont (iter1, a1))

/-- [clmul::soft::mix]: loop 0:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.mix_loop0
  {T : Type} (ElementInst : Element T) (iter : core.ops.range.Range Std.Usize)
  (w : Slice T) (weights : Array Plain 8#usize) :
  Result (Array Plain 8#usize)
  := do
  loop
    (fun (iter1, weights1) => soft.mix_loop0.body ElementInst w iter1 weights1)
    (iter, weights)

/-- [clmul::soft::mix]: loop body 2:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.mix_loop1_loop0.body
  {T : Type} (ElementInst : Element T) (v : Slice T) (size : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (column : Array Plain 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Plain
    8#usize)) (Array Plain 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some m =>
    let i1 ← m * size
    let i2 ← i1 + i
    let t ← Slice.index_usize v i2
    let a ← ElementInst.coreconvertAsRefSelfArrayU644Inst.as_ref t
    let a1 ← Array.update column m a
    ok (cont (iter1, a1))

/-- [clmul::soft::mix]: loop 2:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.mix_loop1_loop0
  {T : Type} (ElementInst : Element T) (iter : core.ops.range.Range Std.Usize)
  (v : Slice T) (size : Std.Usize) (column : Array Plain 8#usize)
  (i : Std.Usize) :
  Result (Array Plain 8#usize)
  := do
  loop
    (fun (iter1, column1) => soft.mix_loop1_loop0.body ElementInst v size i
      iter1 column1)
    (iter, column)

/-- [clmul::soft::mix]: loop body 1:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop_body]
def _root_.clmul.soft.mix_loop1.body
  {T : Type} (ElementInst : Element T) (w : Slice T) (size : Std.Usize)
  (weights : Array Plain 8#usize) (iter : core.ops.range.Range Std.Usize)
  (v : Slice T) (column : Array Plain 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T) × (Array
    Plain 8#usize)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 := Slice.len w
    let column1 ←
      soft.mix_loop1_loop0 ElementInst { start := 0#usize, «end» := i1 } v size
        column i
    let i2 := Slice.len w
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Plain)) weights
        { «end» := i2 }
    let i3 := Slice.len w
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Plain)) column1
        { «end» := i3 }
    let a ← soft.inner Plain.Insts.CoreConvertAsRefArrayU644 s s1
    let (t, index_mut_back) ← Slice.index_mut_usize v i
    let (_, as_mut_back) ←
      ElementInst.coreconvertAsMutSelfArrayU644Inst.as_mut t
    let t1 := as_mut_back a
    let s2 := index_mut_back t1
    ok (cont (iter1, s2, column1))

/-- [clmul::soft::mix]: loop 1:
    Source: 'common/clmul/src/lib.rs' -/
@[rust_loop]
def _root_.clmul.soft.mix_loop1
  {T : Type} (ElementInst : Element T) (iter : core.ops.range.Range Std.Usize)
  (v : Slice T) (w : Slice T) (size : Std.Usize)
  (weights : Array Plain 8#usize) (column : Array Plain 8#usize) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, v1, column1) => soft.mix_loop1.body ElementInst w size weights
      iter1 v1 column1)
    (iter, v, column)

/-- [clmul::soft::mix]:
    Source: 'common/clmul/src/lib.rs' -/
def _root_.clmul.soft.mix
  {T : Type} (ElementInst : Element T) (v : Slice T) (w : Slice T)
  (size : Std.Usize) (count : Std.Usize) :
  Result (Slice T)
  := do
  let a := Array.repeat 4#usize 0#u64
  let weights := Array.repeat 8#usize a
  let a1 := Array.repeat 4#usize 0#u64
  let column := Array.repeat 8#usize a1
  let i := Slice.len w
  let weights1 ←
    soft.mix_loop0 ElementInst { start := 0#usize, «end» := i } w weights
  soft.mix_loop1 ElementInst { start := 0#usize, «end» := count } v w size
    weights1 column

/-- [clmul::mix]:
    Source: 'common/clmul/src/lib.rs' -/
def mix
  {T : Type} (ElementInst : Element T) (v : Slice T) (w : Slice T)
  (size : Std.Usize) (count : Std.Usize) :
  Result (Slice T)
  := do
  let b ← core.slice.Slice.is_empty w
  massert (¬ b)
  let i := Slice.len w
  massert (i <= 8#usize)
  massert (count <= size)
  let i1 := Slice.len w
  let i2 ← i1 - 1#usize
  let i3 ← i2 * size
  let i4 ← i3 + count
  let i5 := Slice.len v
  massert (i4 <= i5)
  soft.mix ElementInst v w size count

/-- [clmul::product]:
    Source: 'common/clmul/src/lib.rs' -/
def product
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 8#usize)
  := do
  soft.product a b

/-- [clmul::dot]:
    Source: 'common/clmul/src/lib.rs' -/
def dot
  {T : Type} (coreconvertAsRefTArrayU644Inst : core.convert.AsRef T (Array
  Std.U64 4#usize)) (a : Slice T) (b : Slice T) :
  Result (Array Std.U64 8#usize)
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  massert (i = i1)
  soft.dot coreconvertAsRefTArrayU644Inst a b

/-- [clmul::inner]:
    Source: 'common/clmul/src/lib.rs' -/
def inner
  {T : Type} (coreconvertAsRefTArrayU644Inst : core.convert.AsRef T (Array
  Std.U64 4#usize)) (a : Slice T) (b : Slice T) :
  Result (Array Std.U64 4#usize)
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  massert (i = i1)
  soft.inner coreconvertAsRefTArrayU644Inst a b

/-- [clmul::times]:
    Source: 'common/clmul/src/lib.rs' -/
def times
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  soft.times a b

/-- [clmul::square]:
    Source: 'common/clmul/src/lib.rs' -/
def square (a : Array Std.U64 4#usize) : Result (Array Std.U64 4#usize) := do
  soft.square a

end clmul
