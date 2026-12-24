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

/-- [rime::narrow::floor_div]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.floor_div (x : Std.I64) (d : Std.I64) : Result Std.I64 := do
  if x >= 0#i64
  then
    let i ← lift (IScalar.hcast .U64 x)
    let i1 ← lift (IScalar.hcast .U64 d)
    let i2 ← i / i1
    ok (UScalar.hcast .I64 i2)
  else
    let i ← (-1)#i64 - x
    let i1 ← lift (IScalar.hcast .U64 i)
    let i2 ← lift (IScalar.hcast .U64 d)
    let i3 ← i1 / i2
    let i4 ← lift (UScalar.hcast .I64 i3)
    (-1)#i64 - i4

/-- [rime::narrow::less]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.less
  (a : Std.I64) (b : Std.I64) (t : Slice (Array Std.I64 2#usize))
  («from» : Std.Usize) («to» : Std.Usize) :
  Result (Slice (Array Std.I64 2#usize))
  := do
  let x ← Slice.index_usize t «from»
  let v ← Slice.index_usize t «to»
  let i ← Array.index_usize v 0#usize
  let i1 ← Array.index_usize x 0#usize
  let i2 ← a * i1
  let i3 ← Array.index_usize x 1#usize
  let i4 ← b * i3
  let i5 ← i2 - i4
  let i6 ← i5 >>> 30#i32
  let i7 ← i - i6
  let i8 ← Array.index_usize v 1#usize
  let i9 ← Array.index_usize x 1#usize
  let i10 ← a * i9
  let i11 ← Array.index_usize x 0#usize
  let i12 ← b * i11
  let i13 ← i10 + i12
  let i14 ← i13 >>> 30#i32
  let i15 ← i8 - i14
  Slice.update t «to» (Array.make 2#usize [ i7, i15 ] : Array Std.I64 2#usize)

/-- [rime::narrow::clear]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.clear_loop.body
  (k : Std.Usize) (p : Std.Usize) (i : Std.Usize) (a : Std.I64) (b : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.I64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    2#usize))) (Slice (Array Std.I64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let i1 ← k * p
    let i2 ← i1 + l
    let i3 ← k * i
    let i4 ← i3 + l
    let t1 ← narrow.less a b t i2 i4
    ok (cont (iter1, t1))

/-- [rime::narrow::clear]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.clear_loop
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (t : Slice (Array Std.I64 2#usize)) (p : Std.Usize) (i : Std.Usize)
  (a : Std.I64) (b : Std.I64) :
  Result (Slice (Array Std.I64 2#usize))
  := do
  loop
    (fun (iter1, t1) => narrow.clear_loop.body k p i a b iter1 t1)
    (iter, t)

/-- [rime::narrow::clear]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.clear
  (k : Std.Usize) (t : Slice (Array Std.I64 2#usize)) (p : Std.Usize)
  (i : Std.Usize) :
  Result (Slice (Array Std.I64 2#usize))
  := do
  let i1 ← k * p
  let i2 ← i1 + p
  let a ← Slice.index_usize t i2
  let d ← Array.index_usize a 0#usize
  let i3 ← k * p
  let i4 ← i3 + i
  let e ← Slice.index_usize t i4
  let i5 ← Array.index_usize e 0#usize
  let i6 ← i5 <<< 30#i32
  let a1 ← narrow.floor_div i6 d
  let i7 ← Array.index_usize e 1#usize
  let i8 ← i7 <<< 30#i32
  let i9 ← -. i8
  let b ← narrow.floor_div i9 d
  narrow.clear_loop { start := i, «end» := k } k t p i a1 b

/-- [rime::narrow::clear_below]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.clear_below_loop.body
  (k : Std.Usize) (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (t : Slice (Array Std.I64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    2#usize))) (Slice (Array Std.I64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i => let t1 ← narrow.clear k t p i
              ok (cont (iter1, t1))

/-- [rime::narrow::clear_below]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.clear_below_loop
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (t : Slice (Array Std.I64 2#usize)) (p : Std.Usize) :
  Result (Slice (Array Std.I64 2#usize))
  := do
  loop
    (fun (iter1, t1) => narrow.clear_below_loop.body k p iter1 t1)
    (iter, t)

/-- [rime::narrow::clear_below]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.clear_below
  (k : Std.Usize) (t : Slice (Array Std.I64 2#usize)) (p : Std.Usize) :
  Result (Slice (Array Std.I64 2#usize))
  := do
  let i ← p + 1#usize
  narrow.clear_below_loop { start := i, «end» := k } k t p

/-- [rime::narrow::fits]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.fits
  (lam : Std.I64) (d : Std.I64) (e : Array Std.I64 2#usize)
  (diagonal : Std.I64) :
  Result Bool
  := do
  let most ← lam <<< 11#i32
  let i ← -. most
  let i1 ← Array.index_usize e 0#usize
  let small : Bool ←
    if i <= i1
    then
      do
      let i2 ← Array.index_usize e 0#usize
      if i2 <= most
      then
        let i3 ← -. most
        let i4 ← Array.index_usize e 1#usize
        if i3 <= i4
        then let i5 ← Array.index_usize e 1#usize
             ok (i5 <= most)
        else ok false
      else ok false
    else ok false
  if diagonal > 0#i64
  then
    if small
    then
      let i2 ← Array.index_usize e 0#usize
      let i3 ← Array.index_usize e 0#usize
      let i4 ← i2 * i3
      let i5 ← Array.index_usize e 1#usize
      let i6 ← Array.index_usize e 1#usize
      let i7 ← i5 * i6
      let i8 ← i4 + i7
      let i9 ← d * diagonal
      ok (i8 <= i9)
    else ok false
  else ok false

/-- [rime::narrow::sound]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.sound_loop.body
  (k : Std.Usize) (lam : Std.I64) (t : Slice (Array Std.I64 2#usize))
  (p : Std.Usize) (d : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some i =>
    if fine
    then
      let i1 ← k * p
      let i2 ← i1 + i
      let a ← Slice.index_usize t i2
      let i3 ← k * i
      let i4 ← i3 + i
      let a1 ← Slice.index_usize t i4
      let i5 ← Array.index_usize a1 0#usize
      let fine1 ← narrow.fits lam d a i5
      ok (cont (iter1, fine1))
    else ok (cont (iter1, false))

/-- [rime::narrow::sound]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.sound_loop
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (lam : Std.I64)
  (t : Slice (Array Std.I64 2#usize)) (p : Std.Usize) (d : Std.I64)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => narrow.sound_loop.body k lam t p d iter1 fine1)
    (iter, fine)

/-- [rime::narrow::sound]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.sound
  (k : Std.Usize) (lam : Std.I64) (t : Slice (Array Std.I64 2#usize))
  (p : Std.Usize) :
  Result Bool
  := do
  let i ← k * p
  let i1 ← i + p
  let a ← Slice.index_usize t i1
  let d ← Array.index_usize a 0#usize
  let i2 ← p + 1#usize
  narrow.sound_loop { start := i2, «end» := k } k lam t p d (d > 0#i64)

/-- [rime::narrow::pivot]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.pivot
  (k : Std.Usize) (lam : Std.I64) (t : Slice (Array Std.I64 2#usize))
  (p : Std.Usize) :
  Result (Bool × (Slice (Array Std.I64 2#usize)))
  := do
  let fine ← narrow.sound k lam t p
  if fine
  then let t1 ← narrow.clear_below k t p
       ok (true, t1)
  else ok (false, t)

/-- [rime::narrow::pivots]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.pivots_loop.body
  (k : Std.Usize) (lam : Std.I64) (t : Slice (Array Std.I64 2#usize))
  (fine : Bool) (p : Std.Usize) :
  Result (ControlFlow ((Slice (Array Std.I64 2#usize)) × Bool × Std.Usize)
    (Bool × (Slice (Array Std.I64 2#usize))))
  := do
  if fine
  then
    if p < k
    then
      let (fine1, t1) ← narrow.pivot k lam t p
      let p1 ← p + 1#usize
      ok (cont (t1, fine1, p1))
    else ok (done (true, t))
  else ok (done (false, t))

/-- [rime::narrow::pivots]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.pivots_loop
  (k : Std.Usize) (lam : Std.I64) (t : Slice (Array Std.I64 2#usize))
  (fine : Bool) (p : Std.Usize) :
  Result (Bool × (Slice (Array Std.I64 2#usize)))
  := do
  loop
    (fun (t1, fine1, p1) => narrow.pivots_loop.body k lam t1 fine1 p1)
    (t, fine, p)

/-- [rime::narrow::pivots]:
    Source: 'rime/src/narrow.rs' -/
@[reducible]
def _root_.rime.narrow.pivots
  (k : Std.Usize) (lam : Std.I64) (t : Slice (Array Std.I64 2#usize)) :
  Result (Bool × (Slice (Array Std.I64 2#usize)))
  := do
  narrow.pivots_loop k lam t true 0#usize

/-- [rime::narrow::dot]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.dot_loop.body
  (a : Slice Std.I32) (b : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let i ← Slice.index_usize a c
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← Slice.index_usize b c
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.I64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [rime::narrow::dot]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.I32)
  (b : Slice Std.I32) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => narrow.dot_loop.body a b iter1 sum1)
    (iter, sum)

/-- [rime::narrow::dot]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.dot (a : Slice Std.I32) (b : Slice Std.I32) : Result Std.I64 := do
  let i := Slice.len a
  narrow.dot_loop { start := 0#usize, «end» := i } a b 0#i64

/-- [rime::narrow::entry]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.entry
  (m : Std.Usize) (lam : Std.I64) (re : Slice Std.I32) (im : Slice Std.I32)
  (i : Std.Usize) (l : Std.Usize) :
  Result (Array Std.I64 2#usize)
  := do
  let i1 ← m * i
  let i2 ← i + 1#usize
  let i3 ← m * i2
  let ri ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I32) re { start := i1, «end» := i3 }
  let i4 ← m * i
  let i5 ← i + 1#usize
  let i6 ← m * i5
  let ii ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I32) im { start := i4, «end» := i6 }
  let i7 ← m * l
  let i8 ← l + 1#usize
  let i9 ← m * i8
  let rl ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I32) re { start := i7, «end» := i9 }
  let i10 ← m * l
  let i11 ← l + 1#usize
  let i12 ← m * i11
  let il ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I32) im { start := i10, «end» := i12 }
  let top ← if i = l
            then lam <<< 28#i32
            else ok 0#i64
  let i13 ← narrow.dot ri rl
  let i14 ← top - i13
  let i15 ← narrow.dot ii il
  let i16 ← i14 - i15
  let i17 ← i16 >>> 17#i32
  let i18 ← narrow.dot ri il
  let i19 ← narrow.dot ii rl
  let i20 ← i18 - i19
  let i21 ← i20 >>> 17#i32
  ok (Array.make 2#usize [ i17, i21 ])

/-- [rime::narrow::lay_line]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.lay_line_loop.body
  (k : Std.Usize) (m : Std.Usize) (lam : Std.I64) (re : Slice Std.I32)
  (im : Slice Std.I32) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (t : Slice (Array Std.I64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    2#usize))) (Slice (Array Std.I64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let a ← narrow.entry m lam re im i l
    let i1 ← k * i
    let i2 ← i1 + l
    let s ← Slice.update t i2 a
    ok (cont (iter1, s))

/-- [rime::narrow::lay_line]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.lay_line_loop
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (m : Std.Usize)
  (lam : Std.I64) (re : Slice Std.I32) (im : Slice Std.I32) (i : Std.Usize)
  (t : Slice (Array Std.I64 2#usize)) :
  Result (Slice (Array Std.I64 2#usize))
  := do
  loop
    (fun (iter1, t1) => narrow.lay_line_loop.body k m lam re im i iter1 t1)
    (iter, t)

/-- [rime::narrow::lay_line]:
    Source: 'rime/src/narrow.rs' -/
@[reducible]
def _root_.rime.narrow.lay_line
  (k : Std.Usize) (m : Std.Usize) (lam : Std.I64) (re : Slice Std.I32)
  (im : Slice Std.I32) (i : Std.Usize) (t : Slice (Array Std.I64 2#usize)) :
  Result (Slice (Array Std.I64 2#usize))
  := do
  narrow.lay_line_loop { start := i, «end» := k } k m lam re im i t

/-- [rime::narrow::gram]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.gram_loop.body
  (k : Std.Usize) (m : Std.Usize) (lam : Std.I64) (re : Slice Std.I32)
  (im : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.I64 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 2#usize))) (alloc.vec.Vec (Array Std.I64 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
    let s1 ← narrow.lay_line k m lam re im i s
    let t1 := deref_mut_back s1
    ok (cont (iter1, t1))

/-- [rime::narrow::gram]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.gram_loop
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (m : Std.Usize)
  (lam : Std.I64) (re : Slice Std.I32) (im : Slice Std.I32)
  (t : alloc.vec.Vec (Array Std.I64 2#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 2#usize))
  := do
  loop
    (fun (iter1, t1) => narrow.gram_loop.body k m lam re im iter1 t1)
    (iter, t)

/-- [rime::narrow::gram]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.gram
  (k : Std.Usize) (m : Std.Usize) (lam : Std.I64) (re : Slice Std.I32)
  (im : Slice Std.I32) :
  Result (alloc.vec.Vec (Array Std.I64 2#usize))
  := do
  let a := Array.repeat 2#usize 0#i64
  let i ← k * k
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 2#usize core.clone.CloneI64) a i
  narrow.gram_loop { start := 0#usize, «end» := k } k m lam re im t

/-- [rime::narrow::values]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.values_loop.body
  (v : Slice (Array Std.I32 4#usize)) («at» : Std.Usize) (a : Std.I32)
  (b : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a1 ← Slice.index_usize v j
    let i ← Array.index_usize a1 «at»
    let i1 ← a * i
    let i2 ← «at» + 1#usize
    let a2 ← Slice.index_usize v j
    let i3 ← Array.index_usize a2 i2
    let i4 ← b * i3
    let i5 ← i1 + i4
    let out1 ← alloc.vec.Vec.push out i5
    ok (cont (iter1, out1))

/-- [rime::narrow::values]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.values_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 4#usize))
  («at» : Std.Usize) (a : Std.I32) (b : Std.I32) (out : alloc.vec.Vec Std.I32)
  :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, out1) => narrow.values_loop.body v «at» a b iter1 out1)
    (iter, out)

/-- [rime::narrow::values]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.values
  (v : Slice (Array Std.I32 4#usize)) («at» : Std.Usize) (a : Std.I32)
  (b : Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  let i := Slice.len v
  let out := alloc.vec.Vec.with_capacity Std.I32 i
  let i1 := Slice.len v
  narrow.values_loop { start := 0#usize, «end» := i1 } v «at» a b out

/-- [rime::narrow::root]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.root
  (k : Std.Usize) (m : Std.Usize) (lam : Std.I64)
  (v : Slice (Array Std.I32 4#usize)) (sign : Std.I32) :
  Result Bool
  := do
  let v1 ← narrow.values v 0#usize 1#i32 sign
  let s := alloc.vec.Vec.deref v1
  let v2 ← narrow.values v 2#usize sign 1#i32
  let s1 := alloc.vec.Vec.deref v2
  let v3 ← narrow.gram k m lam s s1
  let (s2, _) ← lift (alloc.vec.Vec.deref_mut v3)
  let (b, _) ← narrow.pivots k lam s2
  ok b

/-- [rime::narrow::roots]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.roots
  (k : Std.Usize) (m : Std.Usize) (lam : Std.I64)
  (v : Slice (Array Std.I32 4#usize)) :
  Result Bool
  := do
  let b ← narrow.root k m lam v 1#i32
  if b
  then narrow.root k m lam v (-1)#i32
  else ok false

/-- [rime::narrow::part]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.part_loop.body
  (x : Array Std.I16 64#usize) (w : Array Std.I16 64#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← Array.index_usize x p
    let i1 ← lift (IScalar.cast .I32 i)
    let i2 ← Array.index_usize w p
    let i3 ← lift (IScalar.cast .I32 i2)
    let i4 ← lift (core.num.I32.wrapping_mul i1 i3)
    let sum1 ← lift (core.num.I32.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [rime::narrow::part]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.part_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I16 64#usize)
  (w : Array Std.I16 64#usize) (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => narrow.part_loop.body x w iter1 sum1)
    (iter, sum)

/-- [rime::narrow::part]:
    Source: 'rime/src/narrow.rs' -/
@[reducible]
def _root_.rime.narrow.part
  (x : Array Std.I16 64#usize) (w : Array Std.I16 64#usize) :
  Result Std.I32
  := do
  narrow.part_loop { start := 0#usize, «end» := 64#usize } x w 0#i32

/-- [rime::narrow::parts]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.parts_loop.body
  (u : Slice (Array (Array Std.I16 64#usize) 4#usize))
  (w : Array (Array Std.I16 64#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I32 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 4#usize))) (alloc.vec.Vec (Array Std.I32 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize u j
    let a1 ← Array.index_usize a 0#usize
    let a2 ← Array.index_usize w 0#usize
    let i ← narrow.part a1 a2
    let a3 ← Slice.index_usize u j
    let a4 ← Array.index_usize a3 1#usize
    let a5 ← Array.index_usize w 1#usize
    let i1 ← narrow.part a4 a5
    let a6 ← Slice.index_usize u j
    let a7 ← Array.index_usize a6 2#usize
    let a8 ← Array.index_usize w 2#usize
    let i2 ← narrow.part a7 a8
    let a9 ← Slice.index_usize u j
    let a10 ← Array.index_usize a9 3#usize
    let a11 ← Array.index_usize w 3#usize
    let i3 ← narrow.part a10 a11
    let out1 ←
      alloc.vec.Vec.push out (Array.make 4#usize [ i, i1, i2, i3 ] : Array
        Std.I32 4#usize)
    ok (cont (iter1, out1))

/-- [rime::narrow::parts]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.parts_loop
  (iter : core.ops.range.Range Std.Usize)
  (u : Slice (Array (Array Std.I16 64#usize) 4#usize))
  (w : Array (Array Std.I16 64#usize) 4#usize)
  (out : alloc.vec.Vec (Array Std.I32 4#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 4#usize))
  := do
  loop
    (fun (iter1, out1) => narrow.parts_loop.body u w iter1 out1)
    (iter, out)

/-- [rime::narrow::parts]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.parts
  (u : Slice (Array (Array Std.I16 64#usize) 4#usize))
  (w : Array (Array Std.I16 64#usize) 4#usize) :
  Result (alloc.vec.Vec (Array Std.I32 4#usize))
  := do
  let i := Slice.len u
  let out := alloc.vec.Vec.with_capacity (Array Std.I32 4#usize) i
  let i1 := Slice.len u
  narrow.parts_loop { start := 0#usize, «end» := i1 } u w out

/-- [rime::narrow::COSINES]
    Source: 'rime/src/narrow.rs' -/
@[global_simps, irreducible]
def _root_.rime.narrow.COSINES : Array Std.I16 512#usize :=
  Array.make 512#usize [
    16384#i16, 16383#i16, 16379#i16, 16373#i16, 16364#i16, 16353#i16,
    16340#i16, 16324#i16, 16305#i16, 16284#i16, 16261#i16, 16235#i16,
    16207#i16, 16176#i16, 16143#i16, 16107#i16, 16069#i16, 16029#i16,
    15986#i16, 15941#i16, 15893#i16, 15843#i16, 15791#i16, 15736#i16,
    15679#i16, 15619#i16, 15557#i16, 15493#i16, 15426#i16, 15357#i16,
    15286#i16, 15213#i16, 15137#i16, 15059#i16, 14978#i16, 14896#i16,
    14811#i16, 14724#i16, 14635#i16, 14543#i16, 14449#i16, 14354#i16,
    14256#i16, 14155#i16, 14053#i16, 13949#i16, 13842#i16, 13733#i16,
    13623#i16, 13510#i16, 13395#i16, 13279#i16, 13160#i16, 13039#i16,
    12916#i16, 12792#i16, 12665#i16, 12537#i16, 12406#i16, 12274#i16,
    12140#i16, 12004#i16, 11866#i16, 11727#i16, 11585#i16, 11442#i16,
    11297#i16, 11151#i16, 11003#i16, 10853#i16, 10702#i16, 10549#i16,
    10394#i16, 10238#i16, 10080#i16, 9921#i16, 9760#i16, 9598#i16, 9434#i16,
    9269#i16, 9102#i16, 8935#i16, 8765#i16, 8595#i16, 8423#i16, 8250#i16,
    8076#i16, 7900#i16, 7723#i16, 7545#i16, 7366#i16, 7186#i16, 7005#i16,
    6823#i16, 6639#i16, 6455#i16, 6270#i16, 6084#i16, 5897#i16, 5708#i16,
    5520#i16, 5330#i16, 5139#i16, 4948#i16, 4756#i16, 4563#i16, 4370#i16,
    4176#i16, 3981#i16, 3786#i16, 3590#i16, 3393#i16, 3196#i16, 2999#i16,
    2801#i16, 2603#i16, 2404#i16, 2205#i16, 2006#i16, 1806#i16, 1606#i16,
    1406#i16, 1205#i16, 1005#i16, 804#i16, 603#i16, 402#i16, 201#i16, 0#i16,
    (-201)#i16, (-402)#i16, (-603)#i16, (-804)#i16, (-1005)#i16, (-1205)#i16,
    (-1406)#i16, (-1606)#i16, (-1806)#i16, (-2006)#i16, (-2205)#i16,
    (-2404)#i16, (-2603)#i16, (-2801)#i16, (-2999)#i16, (-3196)#i16,
    (-3393)#i16, (-3590)#i16, (-3786)#i16, (-3981)#i16, (-4176)#i16,
    (-4370)#i16, (-4563)#i16, (-4756)#i16, (-4948)#i16, (-5139)#i16,
    (-5330)#i16, (-5520)#i16, (-5708)#i16, (-5897)#i16, (-6084)#i16,
    (-6270)#i16, (-6455)#i16, (-6639)#i16, (-6823)#i16, (-7005)#i16,
    (-7186)#i16, (-7366)#i16, (-7545)#i16, (-7723)#i16, (-7900)#i16,
    (-8076)#i16, (-8250)#i16, (-8423)#i16, (-8595)#i16, (-8765)#i16,
    (-8935)#i16, (-9102)#i16, (-9269)#i16, (-9434)#i16, (-9598)#i16,
    (-9760)#i16, (-9921)#i16, (-10080)#i16, (-10238)#i16, (-10394)#i16,
    (-10549)#i16, (-10702)#i16, (-10853)#i16, (-11003)#i16, (-11151)#i16,
    (-11297)#i16, (-11442)#i16, (-11585)#i16, (-11727)#i16, (-11866)#i16,
    (-12004)#i16, (-12140)#i16, (-12274)#i16, (-12406)#i16, (-12537)#i16,
    (-12665)#i16, (-12792)#i16, (-12916)#i16, (-13039)#i16, (-13160)#i16,
    (-13279)#i16, (-13395)#i16, (-13510)#i16, (-13623)#i16, (-13733)#i16,
    (-13842)#i16, (-13949)#i16, (-14053)#i16, (-14155)#i16, (-14256)#i16,
    (-14354)#i16, (-14449)#i16, (-14543)#i16, (-14635)#i16, (-14724)#i16,
    (-14811)#i16, (-14896)#i16, (-14978)#i16, (-15059)#i16, (-15137)#i16,
    (-15213)#i16, (-15286)#i16, (-15357)#i16, (-15426)#i16, (-15493)#i16,
    (-15557)#i16, (-15619)#i16, (-15679)#i16, (-15736)#i16, (-15791)#i16,
    (-15843)#i16, (-15893)#i16, (-15941)#i16, (-15986)#i16, (-16029)#i16,
    (-16069)#i16, (-16107)#i16, (-16143)#i16, (-16176)#i16, (-16207)#i16,
    (-16235)#i16, (-16261)#i16, (-16284)#i16, (-16305)#i16, (-16324)#i16,
    (-16340)#i16, (-16353)#i16, (-16364)#i16, (-16373)#i16, (-16379)#i16,
    (-16383)#i16, (-16384)#i16, (-16383)#i16, (-16379)#i16, (-16373)#i16,
    (-16364)#i16, (-16353)#i16, (-16340)#i16, (-16324)#i16, (-16305)#i16,
    (-16284)#i16, (-16261)#i16, (-16235)#i16, (-16207)#i16, (-16176)#i16,
    (-16143)#i16, (-16107)#i16, (-16069)#i16, (-16029)#i16, (-15986)#i16,
    (-15941)#i16, (-15893)#i16, (-15843)#i16, (-15791)#i16, (-15736)#i16,
    (-15679)#i16, (-15619)#i16, (-15557)#i16, (-15493)#i16, (-15426)#i16,
    (-15357)#i16, (-15286)#i16, (-15213)#i16, (-15137)#i16, (-15059)#i16,
    (-14978)#i16, (-14896)#i16, (-14811)#i16, (-14724)#i16, (-14635)#i16,
    (-14543)#i16, (-14449)#i16, (-14354)#i16, (-14256)#i16, (-14155)#i16,
    (-14053)#i16, (-13949)#i16, (-13842)#i16, (-13733)#i16, (-13623)#i16,
    (-13510)#i16, (-13395)#i16, (-13279)#i16, (-13160)#i16, (-13039)#i16,
    (-12916)#i16, (-12792)#i16, (-12665)#i16, (-12537)#i16, (-12406)#i16,
    (-12274)#i16, (-12140)#i16, (-12004)#i16, (-11866)#i16, (-11727)#i16,
    (-11585)#i16, (-11442)#i16, (-11297)#i16, (-11151)#i16, (-11003)#i16,
    (-10853)#i16, (-10702)#i16, (-10549)#i16, (-10394)#i16, (-10238)#i16,
    (-10080)#i16, (-9921)#i16, (-9760)#i16, (-9598)#i16, (-9434)#i16,
    (-9269)#i16, (-9102)#i16, (-8935)#i16, (-8765)#i16, (-8595)#i16,
    (-8423)#i16, (-8250)#i16, (-8076)#i16, (-7900)#i16, (-7723)#i16,
    (-7545)#i16, (-7366)#i16, (-7186)#i16, (-7005)#i16, (-6823)#i16,
    (-6639)#i16, (-6455)#i16, (-6270)#i16, (-6084)#i16, (-5897)#i16,
    (-5708)#i16, (-5520)#i16, (-5330)#i16, (-5139)#i16, (-4948)#i16,
    (-4756)#i16, (-4563)#i16, (-4370)#i16, (-4176)#i16, (-3981)#i16,
    (-3786)#i16, (-3590)#i16, (-3393)#i16, (-3196)#i16, (-2999)#i16,
    (-2801)#i16, (-2603)#i16, (-2404)#i16, (-2205)#i16, (-2006)#i16,
    (-1806)#i16, (-1606)#i16, (-1406)#i16, (-1205)#i16, (-1005)#i16,
    (-804)#i16, (-603)#i16, (-402)#i16, (-201)#i16, 0#i16, 201#i16, 402#i16,
    603#i16, 804#i16, 1005#i16, 1205#i16, 1406#i16, 1606#i16, 1806#i16,
    2006#i16, 2205#i16, 2404#i16, 2603#i16, 2801#i16, 2999#i16, 3196#i16,
    3393#i16, 3590#i16, 3786#i16, 3981#i16, 4176#i16, 4370#i16, 4563#i16,
    4756#i16, 4948#i16, 5139#i16, 5330#i16, 5520#i16, 5708#i16, 5897#i16,
    6084#i16, 6270#i16, 6455#i16, 6639#i16, 6823#i16, 7005#i16, 7186#i16,
    7366#i16, 7545#i16, 7723#i16, 7900#i16, 8076#i16, 8250#i16, 8423#i16,
    8595#i16, 8765#i16, 8935#i16, 9102#i16, 9269#i16, 9434#i16, 9598#i16,
    9760#i16, 9921#i16, 10080#i16, 10238#i16, 10394#i16, 10549#i16, 10702#i16,
    10853#i16, 11003#i16, 11151#i16, 11297#i16, 11442#i16, 11585#i16,
    11727#i16, 11866#i16, 12004#i16, 12140#i16, 12274#i16, 12406#i16,
    12537#i16, 12665#i16, 12792#i16, 12916#i16, 13039#i16, 13160#i16,
    13279#i16, 13395#i16, 13510#i16, 13623#i16, 13733#i16, 13842#i16,
    13949#i16, 14053#i16, 14155#i16, 14256#i16, 14354#i16, 14449#i16,
    14543#i16, 14635#i16, 14724#i16, 14811#i16, 14896#i16, 14978#i16,
    15059#i16, 15137#i16, 15213#i16, 15286#i16, 15357#i16, 15426#i16,
    15493#i16, 15557#i16, 15619#i16, 15679#i16, 15736#i16, 15791#i16,
    15843#i16, 15893#i16, 15941#i16, 15986#i16, 16029#i16, 16069#i16,
    16107#i16, 16143#i16, 16176#i16, 16207#i16, 16235#i16, 16261#i16,
    16284#i16, 16305#i16, 16324#i16, 16340#i16, 16353#i16, 16364#i16,
    16373#i16, 16379#i16, 16383#i16
    ]

/-- [rime::narrow::waves]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.waves_loop.body
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.I16 64#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I16
    64#usize) 4#usize)) (Array (Array Std.I16 64#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some p =>
    let i ← 2#usize * s
    let i1 ← i + 1#usize
    let i2 ← p * i1
    let i3 ← i2 % 512#usize
    let i4 ← Array.index_usize narrow.COSINES i3
    let i5 ← p % 2#usize
    let i6 ← p / 2#usize
    let (a, index_mut_back) ← Array.index_mut_usize w i5
    let a1 ← Array.update a i6 i4
    let i7 ← 2#usize * s
    let i8 ← i7 + 1#usize
    let i9 ← p * i8
    let i10 ← i9 + 384#usize
    let i11 ← i10 % 512#usize
    let i12 ← Array.index_usize narrow.COSINES i11
    let i13 ← p % 2#usize
    let i14 ← 2#usize + i13
    let i15 ← p / 2#usize
    let w1 := index_mut_back a1
    let (a2, index_mut_back1) ← Array.index_mut_usize w1 i14
    let a3 ← Array.update a2 i15 i12
    let a4 := index_mut_back1 a3
    ok (cont (iter1, a4))

/-- [rime::narrow::waves]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.waves_loop
  (iter : core.ops.range.Range Std.Usize) (s : Std.Usize)
  (w : Array (Array Std.I16 64#usize) 4#usize) :
  Result (Array (Array Std.I16 64#usize) 4#usize)
  := do
  loop
    (fun (iter1, w1) => narrow.waves_loop.body s iter1 w1)
    (iter, w)

/-- [rime::narrow::waves]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.waves
  (s : Std.Usize) : Result (Array (Array Std.I16 64#usize) 4#usize) := do
  let a := Array.repeat 64#usize 0#i16
  let w := Array.repeat 4#usize a
  let w1 ← narrow.waves_loop { start := 0#usize, «end» := 128#usize } s w
  let i ← 2#usize * s
  let i1 ← i + 1#usize
  let i2 ← 128#usize * i1
  let i3 ← i2 + 384#usize
  let i4 ← i3 % 512#usize
  let i5 ← Array.index_usize narrow.COSINES i4
  let (a1, index_mut_back) ← Array.index_mut_usize w1 2#usize
  let a2 ← Array.update a1 0#usize i5
  ok (index_mut_back a2)

/-- [rime::narrow::fold]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.fold_loop.body
  (x : Array Std.I16 256#usize) (iter : core.ops.range.Range Std.Usize)
  (f : Array (Array Std.I16 64#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I16
    64#usize) 4#usize)) (Array (Array Std.I16 64#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some p =>
    let i ← Array.index_usize x p
    let i1 ← 256#usize - p
    let i2 ← Array.index_usize x i1
    let i3 ← i - i2
    let i4 ← p % 2#usize
    let i5 ← p / 2#usize
    let (a, index_mut_back) ← Array.index_mut_usize f i4
    let a1 ← Array.update a i5 i3
    let i6 ← Array.index_usize x p
    let i7 ← 256#usize - p
    let i8 ← Array.index_usize x i7
    let i9 ← i6 + i8
    let i10 ← p % 2#usize
    let i11 ← 2#usize + i10
    let i12 ← p / 2#usize
    let f1 := index_mut_back a1
    let (a2, index_mut_back1) ← Array.index_mut_usize f1 i11
    let a3 ← Array.update a2 i12 i9
    let a4 := index_mut_back1 a3
    ok (cont (iter1, a4))

/-- [rime::narrow::fold]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.fold_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I16 256#usize)
  (f : Array (Array Std.I16 64#usize) 4#usize) :
  Result (Array (Array Std.I16 64#usize) 4#usize)
  := do
  loop
    (fun (iter1, f1) => narrow.fold_loop.body x iter1 f1)
    (iter, f)

/-- [rime::narrow::fold]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.fold
  (x : Array Std.I16 256#usize) :
  Result (Array (Array Std.I16 64#usize) 4#usize)
  := do
  let a := Array.repeat 64#usize 0#i16
  let f := Array.repeat 4#usize a
  let i ← Array.index_usize x 0#usize
  let i1 ← Array.index_usize x 128#usize
  let (a1, index_mut_back) ← Array.index_mut_usize f 0#usize
  let a2 ← Array.update a1 0#usize i
  let f1 := index_mut_back a2
  let (a3, index_mut_back1) ← Array.index_mut_usize f1 2#usize
  let a4 ← Array.update a3 0#usize i1
  let a5 := index_mut_back1 a4
  narrow.fold_loop { start := 1#usize, «end» := 128#usize } x a5

/-- [rime::narrow::fold_all]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.fold_all_loop.body
  (u : Slice (Array Std.I16 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (Array Std.I16 64#usize) 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (Array Std.I16 64#usize) 4#usize))) (alloc.vec.Vec (Array (Array Std.I16
    64#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize u j
    let a1 ← narrow.fold a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [rime::narrow::fold_all]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.fold_all_loop
  (iter : core.ops.range.Range Std.Usize) (u : Slice (Array Std.I16 256#usize))
  (out : alloc.vec.Vec (Array (Array Std.I16 64#usize) 4#usize)) :
  Result (alloc.vec.Vec (Array (Array Std.I16 64#usize) 4#usize))
  := do
  loop
    (fun (iter1, out1) => narrow.fold_all_loop.body u iter1 out1)
    (iter, out)

/-- [rime::narrow::fold_all]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.fold_all
  (u : Slice (Array Std.I16 256#usize)) :
  Result (alloc.vec.Vec (Array (Array Std.I16 64#usize) 4#usize))
  := do
  let i := Slice.len u
  let out :=
    alloc.vec.Vec.with_capacity (Array (Array Std.I16 64#usize) 4#usize) i
  let i1 := Slice.len u
  narrow.fold_all_loop { start := 0#usize, «end» := i1 } u out

/-- [rime::narrow::narrow]: loop body 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop_body]
def _root_.rime.narrow.narrow_loop.body
  (k : Std.Usize) (m : Std.Usize) (lam : Std.I64)
  (folded : alloc.vec.Vec (Array (Array Std.I16 64#usize) 4#usize))
  (fine : Bool) (s : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  if fine
  then
    if s < 64#usize
    then
      let s1 := alloc.vec.Vec.deref folded
      let a ← narrow.waves s
      let v ← narrow.parts s1 a
      let s2 := alloc.vec.Vec.deref v
      let fine1 ← narrow.roots k m lam s2
      let s3 ← s + 1#usize
      ok (cont (fine1, s3))
    else ok (done true)
  else ok (done false)

/-- [rime::narrow::narrow]: loop 0:
    Source: 'rime/src/narrow.rs' -/
@[rust_loop]
def _root_.rime.narrow.narrow_loop
  (k : Std.Usize) (m : Std.Usize) (lam : Std.I64)
  (folded : alloc.vec.Vec (Array (Array Std.I16 64#usize) 4#usize))
  (fine : Bool) (s : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (fine1, s1) => narrow.narrow_loop.body k m lam folded fine1 s1)
    (fine, s)

/-- [rime::narrow::narrow]:
    Source: 'rime/src/narrow.rs' -/
def _root_.rime.narrow.narrow
  (k : Std.Usize) (m : Std.Usize) (lam : Std.I64)
  (u : Slice (Array Std.I16 256#usize)) :
  Result Bool
  := do
  let folded ← narrow.fold_all u
  narrow.narrow_loop k m lam folded true 0#usize

end rime
