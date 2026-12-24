-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::ahead::fold::SECOND]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.fold.SECOND : Std.Usize := 11#usize

/-- [glaze_helped::ahead::fold::ROWS_OF_A]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.fold.ROWS_OF_A : Std.Usize := 17#usize

/-- [glaze_helped::ahead::SUMMED]
    Source: 'glaze/helped/src/ahead.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.SUMMED : Result Std.Usize := do
  let i ← pingo.params.ENTRIES
  let i1 ← ahead.fold.ROWS_OF_A + i
  let i2 ← i1 - pingo.params.DIM
  let i3 ← i2 + 1#usize
  i3 + ahead.fold.SECOND

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::places]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.places (self : ahead.Sizes) : Result Std.Usize := do
  if self.coin
  then let i ← ahead.SUMMED
       pingo.params.SCORE_BITS + i
  else
    let i ← pingo.params.ENTRIES
    let i1 ← pingo.params.SCORE_BITS + i
    i1 + pingo.params.FOLD

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::of_series]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.of_series (self : ahead.Sizes) : Result Std.Usize := do
  let i ← ahead.Sizes.places self
  let i1 ← i + 1#usize
  self.signers * i1

/-- [glaze_helped::ahead::powers::TOP]
    Source: 'glaze/helped/src/ahead/powers.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.powers.TOP : Std.Usize := 30#usize

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::at]: loop body 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.Basis.at_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))
  (powers : Slice pingo.field.Fe) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some u =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        pingo.field.Fe)) v i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 u
    let f1 ← Slice.index_usize powers u
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let sum1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add sum f2
    ok (cont (iter1, sum1))

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::at]: loop 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.Basis.at_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))
  (powers : Slice pingo.field.Fe) (i : Std.Usize) (sum : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, sum1) => ahead.fold.Basis.at_loop0_loop0.body v powers i iter1
      sum1)
    (iter, sum)

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::at]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.Basis.at_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))
  (powers : Slice pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        pingo.field.Fe)) v i
    let i1 := alloc.vec.Vec.len v1
    let sum ←
      ahead.fold.Basis.at_loop0_loop0 { start := 0#usize, «end» := i1 } v
        powers i pingo.field.Fe.ZERO
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) out
    let v3 ← alloc.vec.Vec.push v2 sum
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::at]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.Basis.at_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))
  (powers : Slice pingo.field.Fe)
  (out : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, out1) => ahead.fold.Basis.at_loop0.body v powers iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::at]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.Basis.at
  (self : ahead.fold.Basis) (powers : Slice pingo.field.Fe) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  let i := alloc.vec.Vec.len self
  let v := alloc.vec.Vec.with_capacity pingo.field.Fe i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v
  let i1 := alloc.vec.Vec.len self
  ahead.fold.Basis.at_loop0 { start := 0#usize, «end» := i1 } self powers out

/-- [glaze_helped::ahead::fold::POINTS]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.fold.POINTS : Std.Usize := 30#usize

/-- [glaze_helped::ahead::{glaze_helped::ahead::Sizes}::folds]:
    Source: 'glaze/helped/src/ahead.rs' -/
def _root_.glaze_helped.ahead.Sizes.folds (self : ahead.Sizes) : Result Std.Usize := do
  if self.coin
  then ahead.fold.POINTS + ahead.fold.SECOND
  else ok pingo.params.FOLD

/-- [glaze_helped::ahead::fold::WIDE]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.fold.WIDE : Std.Usize := 16#usize

/-- [glaze_helped::ahead::fold::BITS]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.fold.BITS : Result Std.Usize := do
  let i ← pingo.params.DIM + pingo.params.KAPPA
  let i1 ← i + 1#usize
  let i2 ← i1 + 19#usize
  i2 + pingo.params.SHELLS

/-- [glaze_helped::ahead::fold::PLACES]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.fold.PLACES : Result Std.Usize := do
  let i ← ahead.fold.BITS
  let i1 ← i + pingo.params.SCORE_BITS
  i1 + 2#usize

/-- [glaze_helped::ahead::fold::place]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.place
  (row : Std.Usize) (column : Std.Usize) : Result (Option Std.Usize) := do
  let i ← ahead.fold.WIDE * row
  let «at» ← i + column
  if row < ahead.fold.ROWS_OF_A
  then if «at» < pingo.params.DIM
       then ok (some «at»)
       else ok none
  else
    let i1 ← ahead.fold.WIDE * ahead.fold.ROWS_OF_A
    let i2 ← «at» - i1
    let i3 ← i2 + pingo.params.DIM
    let i4 ← ahead.fold.PLACES
    if i3 < i4
    then
      let i5 ← ahead.fold.WIDE * ahead.fold.ROWS_OF_A
      let i6 ← «at» - i5
      let i7 ← i6 + pingo.params.DIM
      ok (some i7)
    else ok none

/-- [glaze_helped::ahead::fold::ROWS]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.fold.ROWS : Std.Usize := 29#usize

/-- [glaze_helped::ahead::fold::rows]: loop body 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.rows_loop0_loop0.body
  (v : Slice pingo.field.Fe) (weights : Slice pingo.field.Fe) (row : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some column =>
    let o1 ← ahead.fold.place row column
    match o1 with
    | none => ok (cont (iter1, sum))
    | some «at» =>
      let f ← Slice.index_usize weights column
      let f1 ← Slice.index_usize v «at»
      let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
      let sum1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add sum f2
      ok (cont (iter1, sum1))

/-- [glaze_helped::ahead::fold::rows]: loop 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice pingo.field.Fe)
  (weights : Slice pingo.field.Fe) (row : Std.Usize) (sum : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, sum1) => ahead.fold.rows_loop0_loop0.body v weights row iter1
      sum1)
    (iter, sum)

/-- [glaze_helped::ahead::fold::rows]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.rows_loop0.body
  (v : Slice pingo.field.Fe) (weights : Slice pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pingo.field.Fe)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some row =>
    let sum ←
      ahead.fold.rows_loop0_loop0
        { start := 0#usize, «end» := ahead.fold.WIDE } v weights row
        pingo.field.Fe.ZERO
    let out1 ← alloc.vec.Vec.push out sum
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::fold::rows]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.rows_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice pingo.field.Fe)
  (weights : Slice pingo.field.Fe) (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => ahead.fold.rows_loop0.body v weights iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::fold::rows]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.rows
  (v : Slice pingo.field.Fe) (weights : Slice pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  let out := alloc.vec.Vec.with_capacity pingo.field.Fe 32#usize
  ahead.fold.rows_loop0 { start := 0#usize, «end» := ahead.fold.ROWS } v
    weights out

/-- [glaze_helped::ahead::fold::powers]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.powers_loop.body
  (z : pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let i ← u - 1#usize
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out i
    let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out u
    let out1 := index_mut_back f1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::fold::powers]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.powers_loop
  (iter : core.ops.range.Range Std.Usize) (z : pingo.field.Fe)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => ahead.fold.powers_loop.body z iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::fold::powers]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.powers
  (z : pingo.field.Fe) : Result (alloc.vec.Vec pingo.field.Fe) := do
  let i ← ahead.fold.POINTS + 1#usize
  let out ←
    alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone pingo.field.Fe.ONE
      i
  let i1 ← ahead.fold.POINTS + 1#usize
  ahead.fold.powers_loop { start := 1#usize, «end» := i1 } z out

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::values]: loop body 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.Basis.values_loop0_loop0.body
  (x : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (y : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (iter : core.ops.range.Range Std.Usize) (sum : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some row =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) x
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v row
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) y
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 row
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let sum1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add sum f2
    ok (cont (iter1, sum1))

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::values]: loop 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.Basis.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (y : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) (sum : pingo.field.Fe)
  :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, sum1) => ahead.fold.Basis.values_loop0_loop0.body x y iter1
      sum1)
    (iter, sum)

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::values]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.Basis.values_loop0.body
  (self : ahead.fold.Basis) (c : pingo.relation.Claim)
  (masks : Slice pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← ahead.fold.WIDE - 1#usize
    let m1 ← if m < i
             then ok m
             else m + 1#usize
    let i1 ← lift (UScalar.cast .U64 m1)
    let f ← pingo.field.Fe.small i1
    let v ← ahead.fold.powers f
    let s := alloc.vec.Vec.deref v
    let weights ← ahead.fold.Basis.at self s
    let s1 := alloc.vec.Vec.deref c.x
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) weights
    let s2 := alloc.vec.Vec.deref v1
    let v2 ← ahead.fold.rows s1 s2
    let x ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) v2
    let s3 := alloc.vec.Vec.deref c.y
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) weights
    let s4 := alloc.vec.Vec.deref v3
    let v4 ← ahead.fold.rows s3 s4
    let y ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) v4
    let sum ←
      ahead.fold.Basis.values_loop0_loop0
        { start := 0#usize, «end» := ahead.fold.ROWS } x y pingo.field.Fe.ZERO
    let f1 ← Slice.index_usize masks m
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub sum f1
    let f3 ← ct.open pingo.field.Fe.Insts.CoreMarkerCopy f2
    let out1 ← alloc.vec.Vec.push out f3
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::values]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.Basis.values_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ahead.fold.Basis)
  (c : pingo.relation.Claim) (masks : Slice pingo.field.Fe)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => ahead.fold.Basis.values_loop0.body self c masks iter1
      out1)
    (iter, out)

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::values]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.Basis.values
  (self : ahead.fold.Basis) (c : pingo.relation.Claim)
  (masks : Slice pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  let out := alloc.vec.Vec.with_capacity pingo.field.Fe ahead.fold.POINTS
  ahead.fold.Basis.values_loop0
    { start := 0#usize, «end» := ahead.fold.POINTS } self c masks out

/-- [glaze_helped::ahead::fold::LABEL]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.fold.LABEL : Str := Rust.toStr "pingo/fold"

/-- [glaze_helped::ahead::fold::level]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.level
  (l : Std.Usize) (h : Array Std.U8 64#usize) (low : pingo.field.Fe)
  (high : pingo.field.Fe) :
  Result (pingo.field.Fe × (Array Std.U8 64#usize))
  := do
  let i ← lift (UScalar.cast .U8 l)
  let i1 ← i + 1#u8
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) h ()
  let a ← pingo.field.Fe.encode low
  let s2 ← lift (Array.to_slice a)
  let a1 ← pingo.field.Fe.encode high
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let s5 ← pingo.hash.xof ahead.fold.LABEL s4
  let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut h)
  let (s7, s8) ← mldsa.keccak.Stream.squeeze s5 s6
  let (f, _) ← pingo.hash.field s7
  let h1 := to_slice_mut_back s8
  ok (f, h1)

/-- [glaze_helped::ahead::fold::halve]: loop body 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.halve_loop0_loop0.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec pingo.field.Fe) (v1 : alloc.vec.Vec pingo.field.Fe)
  (at0 : pingo.field.Fe) (at2 : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe) × (alloc.vec.Vec pingo.field.Fe) × pingo.field.Fe ×
    pingo.field.Fe) ((alloc.vec.Vec pingo.field.Fe) × (alloc.vec.Vec
    pingo.field.Fe) × pingo.field.Fe × pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, at0, at2))
  | some i =>
    let i1 ← m + i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i
    let dx ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let i2 ← m + i
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i2
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i
    let dy ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f2 f3
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i
    let f5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i
    let f6 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f4 f5
    let at01 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add at0 f6
    let i3 ← m + i
    let f7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i3
    let f8 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f7 dx
    let i4 ← m + i
    let f9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i4
    let f10 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f9 dy
    let f11 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f8 f10
    let at21 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add at2 f11
    let i5 ← m + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i5
    let i6 ← m + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i6
    let v2 := index_mut_back1 dy
    let v3 := index_mut_back dx
    ok (cont (iter1, v3, v2, at01, at21))

/-- [glaze_helped::ahead::fold::halve]: loop 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.halve_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pingo.field.Fe)
  (v1 : alloc.vec.Vec pingo.field.Fe) (m : Std.Usize) (at0 : pingo.field.Fe)
  (at2 : pingo.field.Fe) :
  Result ((alloc.vec.Vec pingo.field.Fe) × (alloc.vec.Vec pingo.field.Fe) ×
    pingo.field.Fe × pingo.field.Fe)
  := do
  loop
    (fun (iter1, v2, v3, at01, at21) => ahead.fold.halve_loop0_loop0.body m
      iter1 v2 v3 at01 at21)
    (iter, v, v1, at0, at2)

/-- [glaze_helped::ahead::fold::halve]: loop body 2:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.halve_loop0_loop1.body
  (m : Std.Usize) (coin : pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pingo.field.Fe)
  (v1 : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe) × (alloc.vec.Vec pingo.field.Fe)) ((alloc.vec.Vec
    pingo.field.Fe) × (alloc.vec.Vec pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i
    let i1 ← m + i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i1
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul coin f1
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i
    let i2 ← m + i
    let f5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i2
    let f6 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul coin f5
    let f7 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f4 f6
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i
    let v2 := index_mut_back1 f7
    let v3 := index_mut_back f3
    ok (cont (iter1, v3, v2))

/-- [glaze_helped::ahead::fold::halve]: loop 2:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.halve_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pingo.field.Fe)
  (v1 : alloc.vec.Vec pingo.field.Fe) (m : Std.Usize) (coin : pingo.field.Fe) :
  Result ((alloc.vec.Vec pingo.field.Fe) × (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, v2, v3) => ahead.fold.halve_loop0_loop1.body m coin iter1 v2
      v3)
    (iter, v, v1)

/-- [glaze_helped::ahead::fold::halve]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.halve_loop0.body
  (masks : Slice pingo.field.Fe) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pingo.field.Fe)
  (v1 : alloc.vec.Vec pingo.field.Fe) (h : Array Std.U8 64#usize)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe) × (alloc.vec.Vec pingo.field.Fe) × (Array Std.U8 64#usize)
    × (alloc.vec.Vec pingo.field.Fe)) ((alloc.vec.Vec pingo.field.Fe) ×
    (alloc.vec.Vec pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, out))
  | some l =>
    let i ← l + 1#usize
    let m ← width >>> i
    let (v2, v3, at0, at2) ←
      ahead.fold.halve_loop0_loop0 { start := 0#usize, «end» := m } v v1 m
        pingo.field.Fe.ZERO pingo.field.Fe.ZERO
    let i1 ← 2#usize * l
    let f ← Slice.index_usize masks i1
    let f1 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub at0 f
    let f2 ← ct.open pingo.field.Fe.Insts.CoreMarkerCopy f1
    let out1 ← alloc.vec.Vec.push out f2
    let i2 ← 2#usize * l
    let i3 ← i2 + 1#usize
    let f3 ← Slice.index_usize masks i3
    let f4 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub at2 f3
    let f5 ← ct.open pingo.field.Fe.Insts.CoreMarkerCopy f4
    let out2 ← alloc.vec.Vec.push out1 f5
    let i4 ← 2#usize * l
    let f6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out2 i4
    let i5 ← 2#usize * l
    let i6 ← i5 + 1#usize
    let f7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out2 i6
    let (coin, h1) ← ahead.fold.level l h f6 f7
    let (v4, v5) ←
      ahead.fold.halve_loop0_loop1 { start := 0#usize, «end» := m } v2 v3 m
        coin
    ok (cont (iter1, v4, v5, h1, out2))

/-- [glaze_helped::ahead::fold::halve]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.halve_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pingo.field.Fe)
  (v1 : alloc.vec.Vec pingo.field.Fe) (h : Array Std.U8 64#usize)
  (masks : Slice pingo.field.Fe) (width : Std.Usize)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result ((alloc.vec.Vec pingo.field.Fe) × (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, v2, v3, h1, out1) => ahead.fold.halve_loop0.body masks width
      iter1 v2 v3 h1 out1)
    (iter, v, v1, h, out)

/-- [glaze_helped::ahead::fold::halve]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.halve
  (c : pingo.relation.Claim) (h : Array Std.U8 64#usize)
  (masks : Slice pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  let i := Slice.len masks
  let levels ← i / 2#usize
  let width ← 1#usize <<< levels
  let i1 := Slice.len masks
  let i2 ← i1 + 1#usize
  let out := alloc.vec.Vec.with_capacity pingo.field.Fe i2
  let v ←
    alloc.vec.Vec.resize pingo.field.Fe.Insts.CoreCloneClone c.x width
      pingo.field.Fe.ZERO
  let v1 ←
    alloc.vec.Vec.resize pingo.field.Fe.Insts.CoreCloneClone c.y width
      pingo.field.Fe.ZERO
  let (v2, out1) ←
    ahead.fold.halve_loop0 { start := 0#usize, «end» := levels } v v1 h masks
      width out
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      v2 0#usize
  let f1 ← ct.open pingo.field.Fe.Insts.CoreMarkerCopy f
  alloc.vec.Vec.push out1 f1

/-- [glaze_helped::ahead::fold::claim]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.claim_loop.body
  (chi : Std.U16) (c : pingo.relation.Claim)
  (iter : core.ops.range.Range Std.Usize) (moved : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    (pingo.relation.Claim × pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, moved))
  | some l =>
    let i ← chi >>> l
    let i1 ← lift (i &&& 1#u16)
    if i1 = 1#u16
    then
      let i2 ← 1#u64 <<< l
      let f ← pingo.field.Fe.small i2
      let i3 ← ahead.fold.BITS
      let i4 ← i3 + l
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) c.x i4
      let f2 ←
        pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub pingo.field.Fe.ONE f1
      let i5 ← ahead.fold.BITS
      let i6 ← i5 + l
      let f3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) c.x i6
      let f4 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f2 f3
      let f5 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f4
      let moved1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add moved f5
      ok (cont (iter1, moved1))
    else ok (cont (iter1, moved))

/-- [glaze_helped::ahead::fold::claim]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.claim_loop
  (iter : core.ops.range.Range Std.Usize) (chi : Std.U16)
  (c : pingo.relation.Claim) (moved : pingo.field.Fe) :
  Result (pingo.relation.Claim × pingo.field.Fe)
  := do
  loop
    (fun (iter1, moved1) => ahead.fold.claim_loop.body chi c iter1 moved1)
    (iter, moved)

/-- [glaze_helped::ahead::fold::claim]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.claim
  (d : pingo.params.Derived) (st : pingo.relation.Statement)
  (b : Slice pingo.field.Fe) (chi : Std.U16) (x : Slice pingo.field.Fe)
  (kappa : Slice pingo.field.Fe) (sums : Slice pingo.field.Fe)
  (x0 : pingo.field.Fe) :
  Result pingo.relation.Claim
  := do
  let c ← pingo.relation.claim d st b x kappa sums x0
  let (c1, moved) ←
    ahead.fold.claim_loop
      { start := 0#usize, «end» := pingo.params.SCORE_BITS } chi c
      pingo.field.Fe.ZERO
  let f ← Slice.index_usize b pingo.relation.rule.GAP
  let i ← 1#u64 <<< 63#i32
  let f1 ← pingo.field.Fe.small i
  let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
  let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f2 moved
  let f4 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub c1.z f3
  ok { c1 with z := f4 }

/-- [glaze_helped::ahead::fold::begun]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.begun
  (st : pingo.relation.Statement) (masked : Slice Std.I128) :
  Result mldsa.keccak.Stream
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 0#u8 ]))
  let a ← lift (core.num.U16.to_le_bytes st.sent)
  let s1 ← lift (Array.to_slice a)
  let v ← pingo.relation.as_bytes masked
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, st.name, s1, s2 ]))
  pingo.hash.xof ahead.fold.LABEL s3

/-- [glaze_helped::ahead::fold::first]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.first_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (b : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some _ =>
    let (f, s1) ← pingo.hash.field s
    let b1 ← alloc.vec.Vec.push b f
    ok (cont (iter1, s1, b1))

/-- [glaze_helped::ahead::fold::first]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.first_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (b : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, s1, b1) => ahead.fold.first_loop.body iter1 s1 b1)
    (iter, s, b)

/-- [glaze_helped::ahead::fold::first]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.first
  (st : pingo.relation.Statement) (masked : Slice Std.I128) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec pingo.field.Fe))
  := do
  let s ← ahead.fold.begun st masked
  let h := Array.repeat 64#usize 0#u8
  let b := alloc.vec.Vec.with_capacity pingo.field.Fe pingo.relation.EQUATIONS
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut h)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let h1 := to_slice_mut_back s3
  let b1 ←
    ahead.fold.first_loop
      { start := 0#usize, «end» := pingo.relation.EQUATIONS } s2 b
  ok (h1, b1)

/-- [glaze_helped::ahead::fold::START]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.fold.START : Std.U8 := 11#u8

/-- [glaze_helped::ahead::fold::start]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.start
  (first : Array Std.U8 64#usize) (z : pingo.field.Fe) (party : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ ahead.fold.START ]))
  let s1 ← lift (Array.to_slice first)
  let a ← pingo.field.Fe.encode z
  let s2 ← lift (Array.to_slice a)
  let a1 ← pingo.hash.number party
  let s3 ← lift (Array.to_slice a1)
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  pingo.hash.digest ahead.fold.LABEL s4

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::folded]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.Basis.folded
  (c : pingo.relation.Claim) (weights : Slice pingo.field.Fe) :
  Result pingo.relation.Claim
  := do
  let s := alloc.vec.Vec.deref c.x
  let v ← ahead.fold.rows s weights
  let s1 := alloc.vec.Vec.deref c.y
  let v1 ← ahead.fold.rows s1 weights
  let i ← ahead.fold.PLACES
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      c.x i
  let v2 ← alloc.vec.Vec.push v f
  let v3 ← alloc.vec.Vec.push v1 pingo.field.Fe.ZERO
  ok { x := v2, y := v3, z := pingo.field.Fe.ZERO }

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::second]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.Basis.second
  (self : ahead.fold.Basis) (c : pingo.relation.Claim) (z : pingo.field.Fe)
  (h : Array Std.U8 64#usize) (masks : Slice pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  let v ← ahead.fold.powers z
  let s := alloc.vec.Vec.deref v
  let z1 ← ahead.fold.Basis.at self s
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      z1
  let s1 := alloc.vec.Vec.deref v1
  let c1 ← ahead.fold.Basis.folded c s1
  ahead.fold.halve c1 h masks

/-- [glaze_helped::ahead::fold::opening]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.opening
  (p : ahead.fold.Shown) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec pingo.field.Fe))
  := do
  ahead.fold.first p.st p.masked

/-- [glaze_helped::ahead::fold::unmasked]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.unmasked_loop.body
  (masked : Slice Std.I128) («from» : Std.Usize)
  (values : Slice pingo.field.Fe) (one : pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec pingo.field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize masked i
    let i2 ← pingo.params.centre i
    let i3 ← i1 + i2
    let f ← pingo.field.Fe.signed i3
    let sent ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f one
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) x
    if i < «from»
    then
      let v1 ← alloc.vec.Vec.push v sent
      let x1 := deref_mut_back v1
      ok (cont (iter1, x1))
    else
      let i4 ← i - «from»
      let f1 ← Slice.index_usize values i4
      let sent1 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub sent f1
      let v1 ← alloc.vec.Vec.push v sent1
      let x1 := deref_mut_back v1
      ok (cont (iter1, x1))

/-- [glaze_helped::ahead::fold::unmasked]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.unmasked_loop
  (iter : core.ops.range.Range Std.Usize) (masked : Slice Std.I128)
  («from» : Std.Usize) (values : Slice pingo.field.Fe) (one : pingo.field.Fe)
  (x : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, x1) => ahead.fold.unmasked_loop.body masked «from» values one
      iter1 x1)
    (iter, x)

/-- [glaze_helped::ahead::fold::unmasked]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.unmasked
  (masked : Slice Std.I128) («from» : Std.Usize)
  (values : Slice pingo.field.Fe) (one : pingo.field.Fe) :
  Result (zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  := do
  let i ← pingo.params.ENTRIES
  let v := alloc.vec.Vec.with_capacity pingo.field.Fe i
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      pingo.field.Fe.Insts.ZeroizeZeroize) v
  let i1 ← pingo.params.ENTRIES
  ahead.fold.unmasked_loop { start := 0#usize, «end» := i1 } masked «from»
    values one x

/-- [glaze_helped::ahead::fold::LAST]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.ahead.fold.LAST : Std.U8 := 10#u8

/-- [glaze_helped::ahead::fold::check]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.check_loop0.body
  (sent : Slice pingo.field.Fe) (masks : Slice pingo.field.Fe)
  (one : pingo.field.Fe) (half : pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U8 64#usize)
  (coins : alloc.vec.Vec pingo.field.Fe) (z : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × (alloc.vec.Vec pingo.field.Fe) × pingo.field.Fe) ((Array Std.U8
    64#usize) × (alloc.vec.Vec pingo.field.Fe) × pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, coins, z))
  | some l =>
    let i ← 2#usize * l
    let f ← Slice.index_usize sent i
    let i1 ← 2#usize * l
    let i2 ← i1 + 1#usize
    let f1 ← Slice.index_usize sent i2
    let (t, h1) ← ahead.fold.level l h f f1
    let i3 ← 2#usize * l
    let f2 ← Slice.index_usize sent i3
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f2 one
    let i4 ← 2#usize * l
    let f4 ← Slice.index_usize masks i4
    let at0 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f3 f4
    let i5 ← 2#usize * l
    let i6 ← i5 + 1#usize
    let f5 ← Slice.index_usize sent i6
    let f6 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f5 one
    let i7 ← 2#usize * l
    let i8 ← i7 + 1#usize
    let f7 ← Slice.index_usize masks i8
    let at2 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f6 f7
    let t1 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub t pingo.field.Fe.ONE
    let f8 ← pingo.field.Fe.small 2#u64
    let t2 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub t f8
    let f9 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul t1 t2
    let f10 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f9 half
    let f11 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f10 at0
    let f12 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul t t2
    let f13 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub z at0
    let f14 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f12 f13
    let f15 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f11 f14
    let f16 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul t t1
    let f17 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f16 half
    let f18 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f17 at2
    let z1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f15 f18
    let coins1 ← alloc.vec.Vec.push coins t
    ok (cont (iter1, h1, coins1, z1))

/-- [glaze_helped::ahead::fold::check]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.check_loop0
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U8 64#usize)
  (sent : Slice pingo.field.Fe) (masks : Slice pingo.field.Fe)
  (one : pingo.field.Fe) (half : pingo.field.Fe)
  (coins : alloc.vec.Vec pingo.field.Fe) (z : pingo.field.Fe) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec pingo.field.Fe) ×
    pingo.field.Fe)
  := do
  loop
    (fun (iter1, h1, coins1, z1) => ahead.fold.check_loop0.body sent masks one
      half iter1 h1 coins1 z1)
    (iter, h, coins, z)

/-- [glaze_helped::ahead::fold::check]: loop body 2:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.check_loop1_loop0.body
  (levels : Std.Usize) (coins : alloc.vec.Vec pingo.field.Fe) (j : Std.Usize)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) weights i
    let i1 ← levels - 1#usize
    let i2 ← i1 - j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) coins i2
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let i3 ← m + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) weights i3
    let weights1 := index_mut_back f2
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) weights1 i
    let i4 ← m + i
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) weights1 i4
    let f5 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f3 f4
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) weights1 i
    let weights2 := index_mut_back1 f5
    ok (cont (iter1, weights2))

/-- [glaze_helped::ahead::fold::check]: loop 2:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.check_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (levels : Std.Usize)
  (coins : alloc.vec.Vec pingo.field.Fe)
  (weights : alloc.vec.Vec pingo.field.Fe) (j : Std.Usize) (m : Std.Usize) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, weights1) => ahead.fold.check_loop1_loop0.body levels coins j
      m iter1 weights1)
    (iter, weights)

/-- [glaze_helped::ahead::fold::check]: loop body 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.check_loop1.body
  (levels : Std.Usize) (coins : alloc.vec.Vec pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some j =>
    let m ← 1#usize <<< j
    let weights1 ←
      ahead.fold.check_loop1_loop0 { start := 0#usize, «end» := m } levels
        coins weights j m
    ok (cont (iter1, weights1))

/-- [glaze_helped::ahead::fold::check]: loop 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.check_loop1
  (iter : core.ops.range.Range Std.Usize) (levels : Std.Usize)
  (coins : alloc.vec.Vec pingo.field.Fe)
  (weights : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, weights1) => ahead.fold.check_loop1.body levels coins iter1
      weights1)
    (iter, weights)

/-- [glaze_helped::ahead::fold::check]: loop body 3:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.check_loop2.body
  (v : alloc.vec.Vec pingo.field.Fe) (v1 : alloc.vec.Vec pingo.field.Fe)
  (weights : alloc.vec.Vec pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (x : pingo.field.Fe)
  (y : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe ×
    pingo.field.Fe) (pingo.field.Fe × pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) weights p
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v p
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let x1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add x f2
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) weights p
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 p
    let f5 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f3 f4
    let y1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add y f5
    ok (cont (iter1, x1, y1))

/-- [glaze_helped::ahead::fold::check]: loop 3:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.check_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pingo.field.Fe)
  (v1 : alloc.vec.Vec pingo.field.Fe) (weights : alloc.vec.Vec pingo.field.Fe)
  (x : pingo.field.Fe) (y : pingo.field.Fe) :
  Result (pingo.field.Fe × pingo.field.Fe)
  := do
  loop
    (fun (iter1, x1, y1) => ahead.fold.check_loop2.body v v1 weights iter1 x1
      y1)
    (iter, x, y)

/-- [glaze_helped::ahead::fold::check]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.check
  (c : pingo.relation.Claim) (h : Array Std.U8 64#usize)
  (sent : Slice pingo.field.Fe) (masks : Slice pingo.field.Fe)
  (one : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  let f ← pingo.field.Fe.small 2#u64
  let half ← pingo.field.Fe.inverse f
  let i := Slice.len masks
  let levels ← i / 2#usize
  let coins := alloc.vec.Vec.with_capacity pingo.field.Fe levels
  let (h1, coins1, z) ←
    ahead.fold.check_loop0 { start := 0#usize, «end» := levels } h sent masks
      one half coins c.z
  let i1 ← 1#usize <<< levels
  let weights ←
    alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone pingo.field.Fe.ONE
      i1
  let weights1 ←
    ahead.fold.check_loop1 { start := 0#usize, «end» := levels } levels coins1
      weights
  let i2 := alloc.vec.Vec.len c.x
  let (x, y) ←
    ahead.fold.check_loop2 { start := 0#usize, «end» := i2 } c.x c.y weights1
      pingo.field.Fe.ZERO pingo.field.Fe.ZERO
  let i3 ← 2#usize * levels
  let last ← Slice.index_usize sent i3
  let s ← lift (Array.to_slice (Array.make 1#usize [ ahead.fold.LAST ]))
  let s1 ← lift (Array.to_slice h1)
  let a ← pingo.field.Fe.encode last
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← pingo.hash.xof ahead.fold.LABEL s3
  let (gamma, _) ← pingo.hash.field s4
  let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul last one
  let f2 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub x f1
  let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul gamma f2
  let f4 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul last y
  let f5 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f3 f4
  pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f5 z

/-- [glaze_helped::ahead::fold::scaled]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.scaled_loop.body
  (fixed : pingo.relation.Claim) (more : pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec pingo.field.Fe)
  (v1 : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe) × (alloc.vec.Vec pingo.field.Fe)) (pingo.relation.Claim ×
    (alloc.vec.Vec pingo.field.Fe) × (alloc.vec.Vec pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fixed, v, v1))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) fixed.x i
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul more f1
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i
    let f5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) fixed.y i
    let f6 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul more f5
    let f7 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f4 f6
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v1 i
    let v2 := index_mut_back1 f7
    let v3 := index_mut_back f3
    ok (cont (iter1, v3, v2))

/-- [glaze_helped::ahead::fold::scaled]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.scaled_loop
  (iter : core.ops.range.Range Std.Usize) (fixed : pingo.relation.Claim)
  (v : alloc.vec.Vec pingo.field.Fe) (v1 : alloc.vec.Vec pingo.field.Fe)
  (more : pingo.field.Fe) :
  Result (pingo.relation.Claim × (alloc.vec.Vec pingo.field.Fe) ×
    (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, v2, v3) => ahead.fold.scaled_loop.body fixed more iter1 v2 v3)
    (iter, v, v1)

/-- [glaze_helped::ahead::fold::scaled]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.scaled
  (d : pingo.params.Derived) (st : pingo.relation.Statement)
  (b : Slice pingo.field.Fe) (chi : Std.U16) (x : Slice pingo.field.Fe)
  (kappa : Slice pingo.field.Fe) (sums : Slice pingo.field.Fe)
  (x0 : pingo.field.Fe) (one : pingo.field.Fe) :
  Result pingo.relation.Claim
  := do
  let zeros := Array.repeat 311#usize pingo.field.Fe.ZERO
  let s ← lift (Array.to_slice zeros)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice pingo.field.Fe)) zeros
      { «end» := pingo.params.KAPPA }
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice pingo.field.Fe)) zeros
      { «end» := pingo.params.SCORE_BITS }
  let fixed ← ahead.fold.claim d st b chi s s1 s2 pingo.field.Fe.ZERO
  let c ← ahead.fold.claim d st b chi x kappa sums x0
  let more ←
    pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub one pingo.field.Fe.ONE
  let i := alloc.vec.Vec.len c.x
  let (fixed1, v, v1) ←
    ahead.fold.scaled_loop { start := 0#usize, «end» := i } fixed c.x c.y more
  let f ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul more fixed1.z
  let f1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add c.z f
  ok { x := v, y := v1, z := f1 }

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::check]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.Basis.check_loop0.body
  (values : Slice pingo.field.Fe) (norm : pingo.field.Fe)
  (iter : core.ops.range.Range Std.Usize) (next : pingo.relation.Claim) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.relation.Claim)
    pingo.relation.Claim)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some row =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) next.x row
    let f1 ← Slice.index_usize values row
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) next.x row
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) next.y row
    let f4 ← Slice.index_usize values row
    let f5 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul norm f4
    let f6 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f3 f5
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) next.y row
    let v := index_mut_back1 f6
    let v1 := index_mut_back f2
    ok (cont (iter1, { next with x := v1, y := v }))

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::check]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.Basis.check_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice pingo.field.Fe)
  (next : pingo.relation.Claim) (norm : pingo.field.Fe) :
  Result pingo.relation.Claim
  := do
  loop
    (fun (iter1, next1) => ahead.fold.Basis.check_loop0.body values norm iter1
      next1)
    (iter, next)

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::check]: loop body 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.Basis.check_loop1.body
  (s : Slice pingo.field.Fe)
  (weights : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (iter : core.ops.range.Range Std.Usize) (sent : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.field.Fe)
    pingo.field.Fe)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sent)
  | some m =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        pingo.field.Fe.Insts.ZeroizeZeroize) weights
    let i ← ahead.fold.WIDE + m
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) v i
    let f1 ← Slice.index_usize s m
    let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
    let sent1 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add sent f2
    ok (cont (iter1, sent1))

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::check]: loop 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.Basis.check_loop1
  (iter : core.ops.range.Range Std.Usize) (s : Slice pingo.field.Fe)
  (weights : zeroize.Zeroizing (alloc.vec.Vec pingo.field.Fe))
  (sent : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  loop
    (fun (iter1, sent1) => ahead.fold.Basis.check_loop1.body s weights iter1
      sent1)
    (iter, sent)

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::check]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.Basis.check
  (self : ahead.fold.Basis) (d : pingo.params.Derived) (p : ahead.fold.Shown)
  (z : pingo.field.Fe) (h : Array Std.U8 64#usize)
  (second : Slice pingo.field.Fe) (values : Slice pingo.field.Fe)
  (kappa : Slice pingo.field.Fe) (one : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  let (_, b) ← ahead.fold.opening p
  let i ← pingo.params.ENTRIES
  let i1 ← ahead.fold.ROWS_OF_A + i
  let «at» ← i1 - pingo.params.DIM
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice pingo.field.Fe) values
      { start := ahead.fold.ROWS_OF_A }
  let x ← ahead.fold.unmasked p.masked pingo.params.DIM s one
  let i2 ← «at» + 1#usize
  let i3 ← «at» + 1#usize
  let i4 ← i3 + ahead.fold.SECOND
  let later ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      pingo.field.Fe) values { start := i2, «end» := i4 }
  let s1 := alloc.vec.Vec.deref b
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      x
  let s2 := alloc.vec.Vec.deref v
  let i5 ← «at» + 1#usize
  let i6 ← i5 + ahead.fold.SECOND
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice pingo.field.Fe) values
      { start := i6 }
  let i7 ← ahead.fold.SECOND - 1#usize
  let f ← Slice.index_usize later i7
  let c ← ahead.fold.scaled d p.st s1 p.chi s2 kappa s3 f one
  let v1 ← ahead.fold.powers z
  let s4 := alloc.vec.Vec.deref v1
  let weights ← ahead.fold.Basis.at self s4
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      weights
  let s5 := alloc.vec.Vec.deref v2
  let next ← ahead.fold.Basis.folded c s5
  let f1 ← pingo.field.Fe.small 4#u64
  let f2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      b pingo.relation.rule.NORM
  let norm ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 f2
  let next1 ←
    ahead.fold.Basis.check_loop0
      { start := 0#usize, «end» := ahead.fold.ROWS_OF_A } values next norm
  let sent ←
    ahead.fold.Basis.check_loop1
      { start := 0#usize, «end» := ahead.fold.POINTS } p.folding weights
      pingo.field.Fe.ZERO
  let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul sent one
  let f4 ← Slice.index_usize values «at»
  let f5 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f3 f4
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      weights
  let i8 ← ahead.fold.WIDE + ahead.fold.POINTS
  let f6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice pingo.field.Fe)
      v3 i8
  let f7 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f6 c.z
  let f8 ← pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add f5 f7
  let i9 ← ahead.fold.SECOND - 1#usize
  let s6 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      pingo.field.Fe) later { «end» := i9 }
  ahead.fold.check { next1 with z := f8 } h second s6 one

/-- [glaze_helped::ahead::fold::plain]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.plain
  (d : pingo.params.Derived) (p : ahead.fold.Shown)
  (values : Slice pingo.field.Fe) (kappa : Slice pingo.field.Fe)
  (one : pingo.field.Fe) :
  Result pingo.field.Fe
  := do
  let (h, b) ← ahead.fold.opening p
  let x ← ahead.fold.unmasked p.masked 0#usize values one
  let i ← pingo.params.ENTRIES
  let i1 ← i + pingo.params.FOLD
  let i2 ← pingo.params.ENTRIES
  let masks ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      pingo.field.Fe) values { start := i2, «end» := i1 }
  let s := alloc.vec.Vec.deref b
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize pingo.field.Fe.Insts.ZeroizeZeroize)
      x
  let s1 := alloc.vec.Vec.deref v
  let i3 ← pingo.params.ENTRIES
  let i4 ← i3 + pingo.params.FOLD
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice pingo.field.Fe) values
      { start := i4 }
  let i5 ← pingo.params.FOLD - 1#usize
  let f ← Slice.index_usize masks i5
  let c ← ahead.fold.scaled d p.st s p.chi s1 kappa s2 f one
  let i6 ← pingo.params.FOLD - 1#usize
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      pingo.field.Fe) masks { «end» := i6 }
  ahead.fold.check c h p.folding s3 one

/-- [glaze_helped::ahead::fold::node]: loop body 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.node_loop0_loop0.body
  (n : Std.Usize) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← n - j
    let i1 ← i - 1#usize
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out i1
    let i2 ← n - j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out i2
    let i3 ← lift (UScalar.cast .U64 l)
    let f2 ← pingo.field.Fe.small i3
    let f3 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f1 f2
    let f4 ← pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f f3
    let i4 ← n - j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out i4
    let out1 := index_mut_back f4
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::fold::node]: loop 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.node_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (out : alloc.vec.Vec pingo.field.Fe) (l : Std.Usize) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => ahead.fold.node_loop0_loop0.body n l iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::fold::node]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.node_loop0.body
  (i : Std.Usize) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec pingo.field.Fe) (below : pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe) × pingo.field.Fe) ((alloc.vec.Vec pingo.field.Fe) ×
    pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, below))
  | some l =>
    if l != i
    then
      let out1 ←
        ahead.fold.node_loop0_loop0 { start := 1#usize, «end» := n } n out l
      let f ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) out1 0#usize
      let i1 ← lift (UScalar.cast .U64 l)
      let f1 ← pingo.field.Fe.small i1
      let f2 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f f1
      let f3 ← pingo.field.Fe.Insts.CoreOpsArithNegFe.neg f2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) out1 0#usize
      let i2 ← lift (UScalar.hcast .I128 i)
      let i3 ← lift (UScalar.hcast .I128 l)
      let i4 ← i2 - i3
      let f4 ← pingo.field.Fe.signed i4
      let below1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul below f4
      let out2 := index_mut_back f3
      ok (cont (iter1, out2, below1))
    else ok (cont (iter1, out, below))

/-- [glaze_helped::ahead::fold::node]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.node_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (n : Std.Usize)
  (out : alloc.vec.Vec pingo.field.Fe) (below : pingo.field.Fe) :
  Result ((alloc.vec.Vec pingo.field.Fe) × pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1, below1) => ahead.fold.node_loop0.body i n iter1 out1
      below1)
    (iter, out, below)

/-- [glaze_helped::ahead::fold::node]: loop body 2:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.node_loop1.body
  (weight : pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out j
    let f1 ← pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul f weight
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) out j
    let out1 := index_mut_back f1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::fold::node]: loop 2:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.node_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec pingo.field.Fe)
  (weight : pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, out1) => ahead.fold.node_loop1.body weight iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::fold::node]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.node
  (i : Std.Usize) (n : Std.Usize) : Result (alloc.vec.Vec pingo.field.Fe) := do
  let out ←
    alloc.vec.from_elem pingo.field.Fe.Insts.CoreCloneClone pingo.field.Fe.ZERO
      n
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      pingo.field.Fe) out 0#usize
  let out1 := index_mut_back pingo.field.Fe.ONE
  let (out2, below) ←
    ahead.fold.node_loop0 { start := 0#usize, «end» := n } i n out1
      pingo.field.Fe.ONE
  let weight ← pingo.field.Fe.inverse below
  ahead.fold.node_loop1 { start := 0#usize, «end» := n } out2 weight

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::new]: loop body 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.Basis.new_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec pingo.field.Fe))) (alloc.vec.Vec (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← ahead.fold.node i ahead.fold.WIDE
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::new]: loop 0:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.Basis.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe)) :
  Result (alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, out1) => ahead.fold.Basis.new_loop0.body iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::new]: loop body 2:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.Basis.new_loop1_loop0.body
  (last : alloc.vec.Vec pingo.field.Fe) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec pingo.field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    pingo.field.Fe)) (alloc.vec.Vec pingo.field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some u =>
    let i ← ahead.fold.WIDE - 1#usize
    let f ←
      if m < i
      then
        do
        let f1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            pingo.field.Fe) w u
        let f2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            pingo.field.Fe) last u
        pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub f1 f2
      else
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          pingo.field.Fe) w u
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        pingo.field.Fe) w u
    let w1 := index_mut_back f
    ok (cont (iter1, w1))

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::new]: loop 2:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.Basis.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (last : alloc.vec.Vec pingo.field.Fe)
  (m : Std.Usize) (w : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec pingo.field.Fe)
  := do
  loop
    (fun (iter1, w1) => ahead.fold.Basis.new_loop1_loop0.body last m iter1 w1)
    (iter, w)

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::new]: loop body 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.fold.Basis.new_loop1.body
  (last : alloc.vec.Vec pingo.field.Fe) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec pingo.field.Fe))) (alloc.vec.Vec (alloc.vec.Vec
    pingo.field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← ahead.fold.WIDE - 1#usize
    let m1 ← if m < i
             then ok m
             else m + 1#usize
    let i1 ← ahead.fold.POINTS + 1#usize
    let w ← ahead.fold.node m1 i1
    let i2 := alloc.vec.Vec.len w
    let w1 ←
      ahead.fold.Basis.new_loop1_loop0 { start := 0#usize, «end» := i2 } last m
        w
    let out1 ← alloc.vec.Vec.push out w1
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::new]: loop 1:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.fold.Basis.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))
  (last : alloc.vec.Vec pingo.field.Fe) :
  Result (alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))
  := do
  loop
    (fun (iter1, out1) => ahead.fold.Basis.new_loop1.body last iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::fold::{glaze_helped::ahead::fold::Basis}::new]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.Basis.new (coin : Bool) : Result ahead.fold.Basis := do
  if coin
  then
    let i ← ahead.fold.WIDE - 1#usize
    let i1 ← ahead.fold.POINTS + 1#usize
    let last ← ahead.fold.node i i1
    let out ←
      ahead.fold.Basis.new_loop0 { start := 0#usize, «end» := ahead.fold.WIDE }
        (alloc.vec.Vec.new (alloc.vec.Vec pingo.field.Fe))
    let out1 ←
      ahead.fold.Basis.new_loop1
        { start := 0#usize, «end» := ahead.fold.POINTS } out last
    let out2 ← alloc.vec.Vec.push out1 last
    ok out2
  else ok (alloc.vec.Vec.new (alloc.vec.Vec pingo.field.Fe))

/-- [glaze_helped::ahead::fold::{impl core::clone::Clone for glaze_helped::ahead::fold::Shown<'a>}::clone]:
    Source: 'glaze/helped/src/ahead/fold.rs' -/
def _root_.glaze_helped.ahead.fold.Shown.Insts.CoreCloneClone.clone
  (self : ahead.fold.Shown) : Result ahead.fold.Shown := do
  ok self

/-- Trait implementation: [glaze_helped::ahead::fold::{impl core::clone::Clone for glaze_helped::ahead::fold::Shown<'a>}]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.fold.Shown.Insts.CoreCloneClone : core.clone.Clone ahead.fold.Shown
  := {
  clone := ahead.fold.Shown.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::ahead::fold::{impl core::marker::Copy for glaze_helped::ahead::fold::Shown<'a>}]
    Source: 'glaze/helped/src/ahead/fold.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.fold.Shown.Insts.CoreMarkerCopy : core.marker.Copy ahead.fold.Shown
  := {
  cloneInst := ahead.fold.Shown.Insts.CoreCloneClone
}

end glaze_helped
