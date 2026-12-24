-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.ZeroizeSrcLib
import Rust.Std.Extra.IsqrtWords
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::squares::rest]:
    Source: 'glaze/shared/src/squares.rs' -/
def _root_.pingo.squares.rest
  (a : Std.U128) (b : Std.U128) : Result (Array Std.I128 3#usize) := do
  let (high, low) ← glaze.fixed.wide_mul a b
  let y1 ← glaze.fixed.isqrt_wide high low
  let i ← lift (core.num.U128.wrapping_mul y1 y1)
  let left ← lift (core.num.U128.wrapping_sub low i)
  let y2 ← glaze.fixed.isqrt left
  let i1 ← lift (UScalar.hcast .I128 y1)
  let i2 ← lift (UScalar.hcast .I128 y2)
  let i3 ← lift (core.num.U128.wrapping_mul y2 y2)
  let i4 ← lift (core.num.U128.wrapping_sub left i3)
  let i5 ← lift (UScalar.hcast .I128 i4)
  ok (Array.make 3#usize [ i1, i2, i5 ])

/-- [pingo::squares::LANES]
    Source: 'glaze/shared/src/squares.rs' -/
@[global_simps, irreducible] def _root_.pingo.squares.LANES : Std.Usize := 16#usize

/-- [pingo::squares::arcs]: loop body 1:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.arcs_loop0_loop0.body
  (m : Array Std.I32 16#usize) (v : Array Std.I32 16#usize) (bit : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (past : Array Std.I32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    16#usize)) (Array Std.I32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done past)
  | some l =>
    let i ← Array.index_usize v l
    let i1 ← 1#i32 <<< bit
    let t ← lift (i ||| i1)
    let i2 ← Array.index_usize m l
    let i3 ← lift (core.num.I32.wrapping_mul t t)
    let i4 ← lift (core.num.I32.wrapping_sub i2 i3)
    let i5 ← i4 >>> 31#i32
    let a ← Array.update past l i5
    ok (cont (iter1, a))

/-- [pingo::squares::arcs]: loop 1:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.arcs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.I32 16#usize)
  (v : Array Std.I32 16#usize) (bit : Std.I32) (past : Array Std.I32 16#usize)
  :
  Result (Array Std.I32 16#usize)
  := do
  loop
    (fun (iter1, past1) => squares.arcs_loop0_loop0.body m v bit iter1 past1)
    (iter, past)

/-- [pingo::squares::arcs]: loop body 2:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.arcs_loop0_loop1.body
  (bit : Std.I32) (past : Array Std.I32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    16#usize)) (Array Std.I32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let i ← 1#i32 <<< bit
    let i1 ← Array.index_usize past l
    let i2 ← lift (~~~ i1)
    let i3 ← lift (i &&& i2)
    let i4 ← Array.index_usize v l
    let i5 ← lift (i4 ||| i3)
    let a ← Array.update v l i5
    ok (cont (iter1, a))

/-- [pingo::squares::arcs]: loop 2:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.arcs_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Array Std.I32 16#usize)
  (bit : Std.I32) (past : Array Std.I32 16#usize) :
  Result (Array Std.I32 16#usize)
  := do
  loop
    (fun (iter1, v1) => squares.arcs_loop0_loop1.body bit past iter1 v1)
    (iter, v)

/-- [pingo::squares::arcs]: loop body 0:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.arcs_loop0.body
  (m : Array Std.I32 16#usize)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (v : Array Std.I32 16#usize) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.I32)) × (Array Std.I32 16#usize)) (Array Std.I32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      iter
  match o with
  | none => ok (done v)
  | some bit =>
    let past := Array.repeat 16#usize 0#i32
    let past1 ←
      squares.arcs_loop0_loop0 { start := 0#usize, «end» := squares.LANES } m v
        bit past
    let (a, black_box_back) ← core.hint.black_box past1
    let past2 := black_box_back a
    let v1 ←
      squares.arcs_loop0_loop1 { start := 0#usize, «end» := squares.LANES } v
        bit past2
    ok (cont (iter1, v1))

/-- [pingo::squares::arcs]: loop 0:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.arcs_loop0
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (m : Array Std.I32 16#usize) (v : Array Std.I32 16#usize) :
  Result (Array Std.I32 16#usize)
  := do
  loop
    (fun (iter1, v1) => squares.arcs_loop0.body m iter1 v1)
    (iter, v)

/-- [pingo::squares::arcs]: loop body 3:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.arcs_loop1.body
  (m : Array Std.I32 16#usize) (v : Array Std.I32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.I32 16#usize)
  (down : Array Std.I32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    16#usize) × (Array Std.I32 16#usize)) ((Array Std.I32 16#usize) × (Array
    Std.I32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, down))
  | some l =>
    let i ← Array.index_usize v l
    let i1 ← Array.index_usize v l
    let i2 ← lift (core.num.I32.wrapping_mul i i1)
    let i3 ← Array.index_usize m l
    let i4 ← lift (core.num.I32.wrapping_sub i2 i3)
    let a ← Array.update e l i4
    let i5 ← Array.index_usize v l
    let i6 ← lift (core.num.I32.wrapping_sub 1#i32 i5)
    let i7 ← Array.index_usize v l
    let i8 ← lift (core.num.I32.wrapping_sub i6 i7)
    let a1 ← Array.update down l i8
    ok (cont (iter1, a, a1))

/-- [pingo::squares::arcs]: loop 3:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.arcs_loop1
  (iter : core.ops.range.Range Std.Usize) (m : Array Std.I32 16#usize)
  (v : Array Std.I32 16#usize) (e : Array Std.I32 16#usize)
  (down : Array Std.I32 16#usize) :
  Result ((Array Std.I32 16#usize) × (Array Std.I32 16#usize))
  := do
  loop
    (fun (iter1, e1, down1) => squares.arcs_loop1.body m v iter1 e1 down1)
    (iter, e, down)

/-- [pingo::squares::arcs]: loop body 5:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.arcs_loop2_loop0.body
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.I32 16#usize)
  (up : Array Std.I32 16#usize) (down : Array Std.I32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    16#usize) × (Array Std.I32 16#usize) × (Array Std.I32 16#usize)) ((Array
    Std.I32 16#usize) × (Array Std.I32 16#usize) × (Array Std.I32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, up, down))
  | some l =>
    let i ← Array.index_usize e l
    let inside ← i >>> 31#i32
    let i1 ← Array.index_usize e l
    let i2 ← core.num.I32.wrapping_neg i1
    let outside ← i2 >>> 31#i32
    let i3 ← Array.index_usize e l
    let i4 ← Array.index_usize up l
    let i5 ← lift (inside &&& i4)
    let i6 ← lift (core.num.I32.wrapping_add i3 i5)
    let i7 ← Array.index_usize down l
    let i8 ← lift (outside &&& i7)
    let i9 ← lift (core.num.I32.wrapping_add i6 i8)
    let a ← Array.update e l i9
    let i10 ← Array.index_usize up l
    let i11 ← lift (inside &&& 2#i32)
    let i12 ← lift (core.num.I32.wrapping_add i10 i11)
    let a1 ← Array.update up l i12
    let i13 ← Array.index_usize down l
    let i14 ← lift (outside &&& 2#i32)
    let i15 ← lift (core.num.I32.wrapping_add i13 i14)
    let a2 ← Array.update down l i15
    ok (cont (iter1, a, a1, a2))

/-- [pingo::squares::arcs]: loop 5:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.arcs_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.I32 16#usize)
  (up : Array Std.I32 16#usize) (down : Array Std.I32 16#usize) :
  Result ((Array Std.I32 16#usize) × (Array Std.I32 16#usize) × (Array Std.I32
    16#usize))
  := do
  loop
    (fun (iter1, e1, up1, down1) => squares.arcs_loop2_loop0.body iter1 e1 up1
      down1)
    (iter, e, up, down)

/-- [pingo::squares::arcs]: loop body 4:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.arcs_loop2.body
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.I32 16#usize)
  (up : Array Std.I32 16#usize) (down : Array Std.I32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    16#usize) × (Array Std.I32 16#usize) × (Array Std.I32 16#usize)) ((Array
    Std.I32 16#usize) × (Array Std.I32 16#usize) × (Array Std.I32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, up, down))
  | some _ =>
    let (e1, up1, down1) ←
      squares.arcs_loop2_loop0 { start := 0#usize, «end» := squares.LANES } e
        up down
    ok (cont (iter1, e1, up1, down1))

/-- [pingo::squares::arcs]: loop 4:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.arcs_loop2
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.I32 16#usize)
  (up : Array Std.I32 16#usize) (down : Array Std.I32 16#usize) :
  Result ((Array Std.I32 16#usize) × (Array Std.I32 16#usize) × (Array Std.I32
    16#usize))
  := do
  loop
    (fun (iter1, e1, up1, down1) => squares.arcs_loop2.body iter1 e1 up1 down1)
    (iter, e, up, down)

/-- [pingo::squares::arcs]: loop body 6:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.arcs_loop3.body
  (e : Array Std.I32 16#usize) (up : Array Std.I32 16#usize)
  (down : Array Std.I32 16#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.I32 16#usize) 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I32
    16#usize) 3#usize)) (Array (Array Std.I32 16#usize) 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← Array.index_usize up l
    let (a, index_mut_back) ← Array.index_mut_usize out 0#usize
    let i1 ← i >>> 1#i32
    let a1 ← Array.update a l i1
    let i2 ← Array.index_usize down l
    let i3 ← lift (core.num.I32.wrapping_sub 1#i32 i2)
    let out1 := index_mut_back a1
    let (a2, index_mut_back1) ← Array.index_mut_usize out1 1#usize
    let i4 ← i3 >>> 1#i32
    let a3 ← Array.update a2 l i4
    let i5 ← Array.index_usize e l
    let i6 ← Array.index_usize e l
    let i7 ← core.num.I32.wrapping_neg i6
    let i8 ← lift (i5 ||| i7)
    let i9 ← i8 >>> 31#i32
    let out2 := index_mut_back1 a3
    let (a4, index_mut_back2) ← Array.index_mut_usize out2 2#usize
    let i10 ← lift (~~~ i9)
    let a5 ← Array.update a4 l i10
    let a6 := index_mut_back2 a5
    ok (cont (iter1, a6))

/-- [pingo::squares::arcs]: loop 6:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.arcs_loop3
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.I32 16#usize)
  (up : Array Std.I32 16#usize) (down : Array Std.I32 16#usize)
  (out : Array (Array Std.I32 16#usize) 3#usize) :
  Result (Array (Array Std.I32 16#usize) 3#usize)
  := do
  loop
    (fun (iter1, out1) => squares.arcs_loop3.body e up down iter1 out1)
    (iter, out)

/-- [pingo::squares::arcs]:
    Source: 'glaze/shared/src/squares.rs' -/
def _root_.pingo.squares.arcs
  (m : Array Std.I32 16#usize) (steps : Std.Usize) :
  Result (Array (Array Std.I32 16#usize) 3#usize)
  := do
  let v := Array.repeat 16#usize 0#i32
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      { start := 0#i32, «end» := 13#i32 }
  let v1 ← squares.arcs_loop0 iter m v
  let e := Array.repeat 16#usize 0#i32
  let up := Array.repeat 16#usize 1#i32
  let down := Array.repeat 16#usize 0#i32
  let (e1, down1) ←
    squares.arcs_loop1 { start := 0#usize, «end» := squares.LANES } m v1 e down
  let (e2, up1, down2) ←
    squares.arcs_loop2 { start := 0#usize, «end» := steps } e1 up down1
  let a := Array.repeat 16#usize 0#i32
  let out := Array.repeat 3#usize a
  squares.arcs_loop3 { start := 0#usize, «end» := squares.LANES } e2 up1 down2
    out

/-- [pingo::squares::three]: loop body 1:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.three_loop0_loop0.body
  (n : Std.U64) (root : Std.I64) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I64 16#usize)
  (m : Array Std.I32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    16#usize) × (Array Std.I32 16#usize)) ((Array Std.I64 16#usize) × (Array
    Std.I32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (y, m))
  | some l =>
    let i ← «from» + l
    let i1 ← lift (UScalar.hcast .I64 i)
    let lower ← root - i1
    let i2 ← lower >>> 63#i32
    let i3 ← core.hint.black_box i2
    let i4 ← lift (~~~ i3)
    let i5 ← lift (lower &&& i4)
    let y1 ← Array.update y l i5
    let i6 ← lift (UScalar.hcast .I64 n)
    let i7 ← Array.index_usize y1 l
    let i8 ← Array.index_usize y1 l
    let i9 ← lift (core.num.I64.wrapping_mul i7 i8)
    let i10 ← lift (core.num.I64.wrapping_sub i6 i9)
    let i11 ← lift (IScalar.cast .I32 i10)
    let a ← Array.update m l i11
    ok (cont (iter1, y1, a))

/-- [pingo::squares::three]: loop 1:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.three_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.U64) (root : Std.I64)
  («from» : Std.Usize) (y : Array Std.I64 16#usize)
  (m : Array Std.I32 16#usize) :
  Result ((Array Std.I64 16#usize) × (Array Std.I32 16#usize))
  := do
  loop
    (fun (iter1, y1, m1) => squares.three_loop0_loop0.body n root «from» iter1
      y1 m1)
    (iter, y, m)

/-- [pingo::squares::three]: loop body 2:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.three_loop0_loop1.body
  (y : Array Std.I64 16#usize) (found : Array (Array Std.I32 16#usize) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 3#usize)
  (done1 : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    3#usize) × Std.I64) ((Array Std.I64 3#usize) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, done1))
  | some l =>
    let a ← Array.index_usize found 2#usize
    let i ← Array.index_usize a l
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← lift (~~~ done1)
    let i3 ← lift (i1 &&& i2)
    let take ← core.hint.black_box i3
    let i4 ← Array.index_usize y l
    let i5 ← lift (take &&& i4)
    let i6 ← Array.index_usize out 0#usize
    let i7 ← lift (i6 ||| i5)
    let out1 ← Array.update out 0#usize i7
    let a1 ← Array.index_usize found 0#usize
    let i8 ← Array.index_usize a1 l
    let i9 ← lift (IScalar.cast .I64 i8)
    let i10 ← lift (take &&& i9)
    let i11 ← Array.index_usize out1 1#usize
    let i12 ← lift (i11 ||| i10)
    let out2 ← Array.update out1 1#usize i12
    let a2 ← Array.index_usize found 1#usize
    let i13 ← Array.index_usize a2 l
    let i14 ← lift (IScalar.cast .I64 i13)
    let i15 ← lift (take &&& i14)
    let i16 ← Array.index_usize out2 2#usize
    let i17 ← lift (i16 ||| i15)
    let a3 ← Array.update out2 2#usize i17
    let done2 ← lift (done1 ||| take)
    ok (cont (iter1, a3, done2))

/-- [pingo::squares::three]: loop 2:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.three_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 3#usize)
  (done1 : Std.I64) (y : Array Std.I64 16#usize)
  (found : Array (Array Std.I32 16#usize) 3#usize) :
  Result ((Array Std.I64 3#usize) × Std.I64)
  := do
  loop
    (fun (iter1, out1, done2) => squares.three_loop0_loop1.body y found iter1
      out1 done2)
    (iter, out, done1)

/-- [pingo::squares::three]: loop body 0:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop_body]
def _root_.pingo.squares.three_loop0.body
  (i : Std.U32) (i1 : Std.Usize) (n : Std.U64) (root : Std.I64)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (out : Array Std.I64 3#usize) (done1 : Std.I64) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (Array Std.I64 3#usize) × Std.I64) (Array Std.I64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some «from» =>
    let y := Array.repeat 16#usize 0#i64
    let m := Array.repeat 16#usize 0#i32
    let (y1, m1) ←
      squares.three_loop0_loop0 { start := 0#usize, «end» := squares.LANES } n
        root «from» y m
    let i2 ← «from» + squares.LANES
    let last ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
    let i3 ← 2#usize * last
    let i4 ← i / 2#u32
    let i5 ← i3 <<< i4
    let i6 ← core.num.Usize.isqrt i5
    let i7 ← i6 + 1#usize
    let found ← squares.arcs m1 i7
    let i8 ← last - «from»
    let (out1, done2) ←
      squares.three_loop0_loop1 { start := 0#usize, «end» := i8 } out done1 y1
        found
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes) y1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes) m1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 16#usize
        (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) found
    ok (cont (iter1, out1, done2))

/-- [pingo::squares::three]: loop 0:
    Source: 'glaze/shared/src/squares.rs' -/
@[rust_loop]
def _root_.pingo.squares.three_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (i : Std.U32) (i1 : Std.Usize) (n : Std.U64) (root : Std.I64)
  (out : Array Std.I64 3#usize) (done1 : Std.I64) :
  Result (Array Std.I64 3#usize)
  := do
  loop
    (fun (iter1, out1, done2) => squares.three_loop0.body i i1 n root iter1
      out1 done2)
    (iter, out, done1)

/-- [pingo::squares::three]:
    Source: 'glaze/shared/src/squares.rs' -/
def _root_.pingo.squares.three
  (n : Std.U64) (scan : squares.Scan) : Result (Array Std.I128 3#usize) := do
  let i ← 1#u64 <<< scan.bits
  let i1 ← i - 1#u64
  let n1 ← lift (n &&& i1)
  let i2 ← lift (UScalar.cast .U128 n1)
  let i3 ← glaze.fixed.isqrt i2
  let root ← lift (UScalar.hcast .I64 i3)
  let out := Array.repeat 3#usize 0#i64
  let iter ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := 0#usize, «end» := scan.tries } squares.LANES
  let out1 ← squares.three_loop0 iter scan.bits scan.tries n1 root out 0#i64
  let i4 ← Array.index_usize out1 0#usize
  let i5 ← lift (IScalar.cast .I128 i4)
  let i6 ← Array.index_usize out1 1#usize
  let i7 ← lift (IScalar.cast .I128 i6)
  let i8 ← Array.index_usize out1 2#usize
  let i9 ← lift (IScalar.cast .I128 i8)
  ok (Array.make 3#usize [ i5, i7, i9 ])

/-- [pingo::squares::RANK]
    Source: 'glaze/shared/src/squares.rs' -/
@[global_simps, irreducible]
def _root_.pingo.squares.RANK : squares.Scan := { bits := 34#u32, tries := 98#usize }

/-- [pingo::squares::four]:
    Source: 'glaze/shared/src/squares.rs' -/
def _root_.pingo.squares.four (n : Std.U64) : Result (Array Std.I128 4#usize) := do
  let i ← lift (UScalar.cast .U128 n)
  let i1 ← glaze.fixed.isqrt i
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← lift (~~~ 1#u64)
  let y ← lift (i2 &&& i3)
  let i4 ← lift (core.num.U64.wrapping_mul y y)
  let i5 ← lift (core.num.U64.wrapping_sub n i4)
  let t ← squares.three i5 squares.RANK
  let i6 ← lift (UScalar.hcast .I128 y)
  let i7 ← Array.index_usize t 0#usize
  let i8 ← Array.index_usize t 1#usize
  let i9 ← Array.index_usize t 2#usize
  ok (Array.make 4#usize [ i6, i7, i8, i9 ])

/-- [pingo::squares::RADIUS]
    Source: 'glaze/shared/src/squares.rs' -/
@[global_simps, irreducible]
def _root_.pingo.squares.RADIUS : squares.Scan := { bits := 34#u32, tries := 34#usize }

/-- [pingo::squares::PAD]
    Source: 'glaze/shared/src/squares.rs' -/
@[global_simps, irreducible]
def _root_.pingo.squares.PAD : squares.Scan := { bits := 24#u32, tries := 43#usize }

/-- [pingo::squares::NORM]
    Source: 'glaze/shared/src/squares.rs' -/
@[global_simps, irreducible]
def _root_.pingo.squares.NORM : squares.Scan := { bits := 20#u32, tries := 32#usize }

/-- [pingo::squares::{impl core::clone::Clone for pingo::squares::Scan}::clone]:
    Source: 'glaze/shared/src/squares.rs' -/
def _root_.pingo.squares.Scan.Insts.CoreCloneClone.clone
  (self : squares.Scan) : Result squares.Scan := do
  ok self

/-- Trait implementation: [pingo::squares::{impl core::clone::Clone for pingo::squares::Scan}]
    Source: 'glaze/shared/src/squares.rs' -/
@[reducible]
def _root_.pingo.squares.Scan.Insts.CoreCloneClone : core.clone.Clone squares.Scan := {
  clone := squares.Scan.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [pingo::squares::{impl core::marker::Copy for pingo::squares::Scan}]
    Source: 'glaze/shared/src/squares.rs' -/
@[reducible]
def _root_.pingo.squares.Scan.Insts.CoreMarkerCopy : core.marker.Copy squares.Scan := {
  cloneInst := squares.Scan.Insts.CoreCloneClone
}

end pingo
