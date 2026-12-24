-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoKeys.Types
import Rust.PingoKeys.Models
import Rust.PingoKeys.Funs.Memory
import Rust.PingoKeys.Funs.Ramp
import Rust.PingoKeys.Funs.Shape
import Rust.PingoKeys.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::ramp::rests::rounded]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.rounded (y : Std.U64) : Result Std.I64 := do
  let i ← ramp.WEIGHT - 1#u32
  let i1 ← 1#u64 <<< i
  let i2 ← lift (core.num.U64.wrapping_sub i1 y)
  let i3 ← lift (UScalar.hcast .I64 i2)
  let i4 ← i3 >>> ramp.WEIGHT
  core.num.I64.wrapping_neg i4

/-- [pingo::ramp::rests::SIDE]
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[global_simps, irreducible] def _root_.pingo.ramp.rests.SIDE : Std.Usize := 16#usize

/-- [pingo::ramp::rests::add]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.add_loop.body
  («from» : Array Std.U64 16#usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← Array.index_usize «to» i
    let i2 ← Array.index_usize «from» i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let a ← Array.update «to» i i3
    ok (cont (iter1, a))

/-- [pingo::ramp::rests::add]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.add_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Array Std.U64 16#usize)
  («from» : Array Std.U64 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, to1) => ramp.rests.add_loop.body «from» iter1 to1)
    (iter, «to»)

/-- [pingo::ramp::rests::add]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[reducible]
def _root_.pingo.ramp.rests.add
  («to» : Array Std.U64 16#usize) («from» : Array Std.U64 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  ramp.rests.add_loop { start := 0#usize, «end» := ramp.rests.SIDE } «to»
    «from»

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pair]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.pair_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (to_more : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize)) × (Slice (Array Std.U64 16#usize)) × Bool) ((Slice (Array
    Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (more, fewer))
  | some a =>
    if to_more
    then
      let (a1, index_mut_back) ← Slice.index_mut_usize more a
      let a2 ← Slice.index_usize fewer a
      let a3 ← ramp.rests.add a1 a2
      let s := index_mut_back a3
      ok (cont (iter1, s, fewer, true))
    else
      let (a1, index_mut_back) ← Slice.index_mut_usize fewer a
      let a2 ← Slice.index_usize more a
      let a3 ← ramp.rests.add a1 a2
      let s := index_mut_back a3
      ok (cont (iter1, more, s, false))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pair]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.pair_loop0
  (iter : core.ops.range.Range Std.Usize)
  (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (to_more : Bool) :
  Result ((Slice (Array Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize)))
  := do
  loop
    (fun (iter1, more1, fewer1, to_more1) => ramp.rests.Sums.pair_loop0.body
      iter1 more1 fewer1 to_more1)
    (iter, more, fewer, to_more)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pair]: loop body 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.pair_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (to_more : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize)) × (Slice (Array Std.U64 16#usize)) × Bool) ((Slice (Array
    Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (more, fewer))
  | some a =>
    if to_more
    then
      let (a1, index_mut_back) ← Slice.index_mut_usize more a
      let a2 ← Slice.index_usize fewer a
      let a3 ← ramp.rests.add a1 a2
      let s := index_mut_back a3
      ok (cont (iter1, s, fewer, true))
    else
      let (a1, index_mut_back) ← Slice.index_mut_usize fewer a
      let a2 ← Slice.index_usize more a
      let a3 ← ramp.rests.add a1 a2
      let s := index_mut_back a3
      ok (cont (iter1, more, s, false))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pair]: loop 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.pair_loop1
  (iter : core.ops.range.Range Std.Usize)
  (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (to_more : Bool) :
  Result ((Slice (Array Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize)))
  := do
  loop
    (fun (iter1, more1, fewer1, to_more1) => ramp.rests.Sums.pair_loop1.body
      iter1 more1 fewer1 to_more1)
    (iter, more, fewer, to_more)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pair]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Sums.pair
  (self : ramp.rests.Sums) (more : Slice (Array Std.U64 16#usize))
  (fewer : Slice (Array Std.U64 16#usize)) (r : Std.Usize) (m : Std.Usize)
  (to_more : Bool) :
  Result ((Slice (Array Std.U64 16#usize)) × (Slice (Array Std.U64 16#usize)))
  := do
  if m > r
  then
    let i := Slice.len fewer
    ramp.rests.Sums.pair_loop0 { start := 0#usize, «end» := i } more fewer
      to_more
  else
    if m = 1#usize
    then
      let i := Slice.len fewer
      ramp.rests.Sums.pair_loop1 { start := 0#usize, «end» := i } more fewer
        to_more
    else
      let i ← r - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.lines i
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          m
      let ((s, s1), split_at_mut_back) ← core.slice.Slice.split_at_mut more i1
      let i2 ← r - 1#usize
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.lines i2
      let i3 ← m - 1#usize
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v1 i3
      let ((s2, s3), split_at_mut_back1) ←
        core.slice.Slice.split_at_mut fewer i4
      let i5 ← r - 1#usize
      let (s4, s5) ← ramp.rests.Sums.pair self s s2 i5 m to_more
      let i6 ← r - 1#usize
      let i7 ← m - 1#usize
      let (s6, s7) ← ramp.rests.Sums.pair self s1 s3 i6 i7 to_more
      let more1 := split_at_mut_back (s4, s6)
      let fewer1 := split_at_mut_back1 (s5, s7)
      ok (more1, fewer1)
partial_fixpoint

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::spread]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.spread_loop0.body
  (self : ramp.rests.Sums) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize))) (Slice (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some i =>
    let a ← Slice.index_usize table 0#usize
    let i1 ← Array.index_usize a i
    let i2 ← self.idle - m
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.pieces i2
    let i4 ← lift (core.num.U64.wrapping_mul i1 i3)
    let (a1, index_mut_back) ← Slice.index_mut_usize table 0#usize
    let a2 ← Array.update a1 i i4
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::spread]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.spread_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ramp.rests.Sums)
  (table : Slice (Array Std.U64 16#usize)) (m : Std.Usize) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, table1) => ramp.rests.Sums.spread_loop0.body self m iter1
      table1)
    (iter, table)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::spread]: loop body 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.spread_loop1.body
  (self : ramp.rests.Sums) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize))) (Slice (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some i =>
    let a ← Slice.index_usize table 0#usize
    let i1 ← Array.index_usize a i
    let i2 ← self.idle - m
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.pieces i2
    let i4 ← lift (core.num.U64.wrapping_mul i1 i3)
    let (a1, index_mut_back) ← Slice.index_mut_usize table 0#usize
    let a2 ← Array.update a1 i i4
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::spread]: loop 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.spread_loop1
  (iter : core.ops.range.Range Std.Usize) (self : ramp.rests.Sums)
  (table : Slice (Array Std.U64 16#usize)) (m : Std.Usize) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, table1) => ramp.rests.Sums.spread_loop1.body self m iter1
      table1)
    (iter, table)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::spread]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Sums.spread
  (self : ramp.rests.Sums) (table : Slice (Array Std.U64 16#usize))
  (extra : Slice (Array Std.U64 16#usize)) (r : Std.Usize) (m : Std.Usize)
  (e : Std.Usize) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  if r = 0#usize
  then
    let table1 ←
      ramp.rests.Sums.spread_loop0
        { start := 0#usize, «end» := ramp.rests.SIDE } self table m
    let b ← core.slice.Slice.is_empty extra
    if b
    then ok table1
    else
      let (a, index_mut_back) ← Slice.index_mut_usize table1 0#usize
      let a1 ← Slice.index_usize extra 0#usize
      let a2 ← ramp.rests.add a a1
      ok (index_mut_back a2)
  else
    if m = 0#usize
    then
      let table1 ←
        ramp.rests.Sums.spread_loop1
          { start := 0#usize, «end» := ramp.rests.SIDE } self table m
      let b ← core.slice.Slice.is_empty extra
      if b
      then ok table1
      else
        let (a, index_mut_back) ← Slice.index_mut_usize table1 0#usize
        let a1 ← Slice.index_usize extra 0#usize
        let a2 ← ramp.rests.add a a1
        ok (index_mut_back a2)
    else
      let i ← r - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.lines i
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
          m
      let ((without, «with»), split_at_mut_back) ←
        core.slice.Slice.split_at_mut table i1
      let i2 := Slice.len extra
      let i3 ← r - 1#usize
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.Usize)) self.lines i3
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v1 e
      let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i4
      let (s, s1) ← core.slice.Slice.split_at extra i5
      let i6 ← r - 1#usize
      let (without1, with1) ←
        ramp.rests.Sums.pair self without «with» i6 m true
      let i7 ← r - 1#usize
      let without2 ← ramp.rests.Sums.spread self without1 s i7 m e
      let i8 ← r - 1#usize
      let i9 ← m - 1#usize
      let i10 ← lift (core.num.Usize.saturating_sub e 1#usize)
      let with2 ← ramp.rests.Sums.spread self with1 s1 i8 i9 i10
      let i11 ← r - 1#usize
      let (without3, with3) ←
        ramp.rests.Sums.pair self without2 with2 i11 m false
      ok (split_at_mut_back (without3, with3))
partial_fixpoint

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::line]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.line_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (set : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (out : Std.Usize)
  (r : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    if p != i
    then
      let r1 ← r - 1#usize
      let i1 ← set >>> p
      let i2 ← lift (i1 &&& 1#u64)
      if i2 = 1#u64
      then
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) v r1
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v1 m
        let out1 ← out + i3
        let m1 ← m - 1#usize
        ok (cont (iter1, m1, out1, r1))
      else ok (cont (iter1, m, out, r1))
    else ok (cont (iter1, m, out, r))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::line]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.line_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (set : Std.U64) (m : Std.Usize)
  (out : Std.Usize) (r : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, m1, out1, r1) => ramp.rests.Sums.line_loop.body i v set iter1
      m1 out1 r1)
    (iter, m, out, r)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::line]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Sums.line
  (self : ramp.rests.Sums) (set : Std.U64) (m : Std.Usize) :
  Result Std.Usize
  := do
  let r ← self.n - 1#usize
  ramp.rests.Sums.line_loop { start := 0#usize, «end» := self.n } self.party
    self.lines set m 0#usize r

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pass]: loop body 2:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.pass_loop0_loop0_loop0.body
  (noise : Slice Std.I32) («to» : Std.Usize) (term : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U64 16#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U64 16#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done extra)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        extra
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        16#usize)) v «to»
    let i1 ← Array.index_usize a i
    let i2 ← Slice.index_usize noise i
    let i3 ← lift (IScalar.hcast .U64 i2)
    let i4 ← lift (core.num.U64.wrapping_mul term i3)
    let i5 ← lift (core.num.U64.wrapping_add i1 i4)
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        extra
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 16#usize)) v1 «to»
    let a2 ← Array.update a1 i i5
    let v2 := index_mut_back a2
    let z := deref_mut_back v2
    ok (cont (iter1, z))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pass]: loop 2:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.pass_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (noise : Slice Std.I32) («to» : Std.Usize) (term : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  := do
  loop
    (fun (iter1, extra1) => ramp.rests.Sums.pass_loop0_loop0_loop0.body noise
      «to» term iter1 extra1)
    (iter, extra)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pass]: loop body 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.pass_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec Std.U64) (group : Std.U64) (noise : Slice Std.I32)
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (part : Std.U64) (more : Bool) :
  Result (ControlFlow ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
    16#usize))) × Std.U64 × Bool) (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.U64 16#usize))))
  := do
  if more
  then
    let «to» ←
      ramp.rests.Sums.line
        {
          n := i,
          party := i1,
          idle := i2,
          members := i3,
          lines := v,
          pieces := v1,
          noises := v2
        } part i3
    let i4 ← core.num.U64.count_ones part
    let i5 ← lift (UScalar.cast .Usize i4)
    let term ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v2 i5
    let extra1 ←
      ramp.rests.Sums.pass_loop0_loop0_loop0
        { start := 0#usize, «end» := ramp.rests.SIDE } extra noise «to» term
    let i6 ← lift (core.num.U64.wrapping_sub part 1#u64)
    let part1 ← lift (i6 &&& group)
    ok (cont (extra1, part1, part != 0#u64))
  else ok (done extra)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pass]: loop 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.pass_loop0_loop0
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec Std.U64)
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (group : Std.U64) (noise : Slice Std.I32) (part : Std.U64) (more : Bool) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  := do
  loop
    (fun (extra1, part1, more1) => ramp.rests.Sums.pass_loop0_loop0.body i i1
      i2 i3 v v1 v2 group noise extra1 part1 more1)
    (extra, part, more)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pass]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.pass_loop0.body
  (self : ramp.rests.Sums)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (j : Std.Usize) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U64 16#usize)))) (ramp.rests.Sums ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, extra))
  | some a =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        (alloc.vec.Vec (Array Std.I32 256#usize)))) noises a
    let i1 ← 1#u64 <<< self.party
    let i2 ← lift (~~~ i1)
    let group ← lift (i &&& i2)
    let (_, v) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        (alloc.vec.Vec (Array Std.I32 256#usize)))) noises a
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v j
    let i3 ← «from» + ramp.rests.SIDE
    let noise ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I32)) a1
        { start := «from», «end» := i3 }
    let (i4, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
        (alloc.vec.Vec (Array Std.I32 256#usize)))) noises a
    let extra1 ←
      ramp.rests.Sums.pass_loop0_loop0 self.n self.party self.idle self.members
        self.lines self.pieces self.noises extra group noise group (group !=
        i4)
    ok (cont (iter1, extra1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pass]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.pass_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ramp.rests.Sums)
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (j : Std.Usize) («from» : Std.Usize) :
  Result (ramp.rests.Sums × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64
    16#usize))))
  := do
  loop
    (fun (iter1, extra1) => ramp.rests.Sums.pass_loop0.body self noises j
      «from» iter1 extra1)
    (iter, extra)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::pass]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Sums.pass
  (self : ramp.rests.Sums) (table : Slice (Array Std.U64 16#usize))
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (j : Std.Usize) («from» : Std.Usize) :
  Result ((Slice (Array Std.U64 16#usize)) × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U64 16#usize))))
  := do
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) extra
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let a := Array.repeat 16#usize 0#u64
  let s1 ←
    core.slice.Slice.fill (core.clone.CloneArray 16#usize core.clone.CloneU64)
      s a
  let i := alloc.vec.Vec.len noises
  let v1 := deref_mut_back1 s1
  let extra1 := deref_mut_back v1
  let (self1, extra2) ←
    ramp.rests.Sums.pass_loop0 { start := 0#usize, «end» := i } self extra1
      noises j «from»
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 16#usize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) extra2
  let s2 := alloc.vec.Vec.deref v2
  let i1 ← self1.n - 1#usize
  let table1 ←
    ramp.rests.Sums.spread self1 table s2 i1 self1.idle self1.members
  ok (table1, extra2)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop body 2:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop0_loop0.body
  (low : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (line : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done line)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) low
    let i1 ← x + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I16) v i1
    let i3 ← lift (IScalar.hcast .U64 i2)
    let a ← Array.update line i i3
    ok (cont (iter1, a))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop 2:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (low : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (line : Array Std.U64 16#usize) (x : Std.Usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, line1) => ramp.rests.Rests.polynomial_loop0_loop0_loop0.body
      low x iter1 line1)
    (iter, line)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop body 3:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop0_loop1.body
  (high : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) (x : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (line : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done line)
  | some i =>
    let i1 ← Array.index_usize line i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) high
    let i2 ← x + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I16) v i2
    let i4 ← lift (IScalar.hcast .U64 i3)
    let i5 ← i4 <<< 16#i32
    let i6 ← lift (core.num.U64.wrapping_add i1 i5)
    let a ← Array.update line i i6
    ok (cont (iter1, a))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop 3:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (high : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (line : Array Std.U64 16#usize) (x : Std.Usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, line1) => ramp.rests.Rests.polynomial_loop0_loop0_loop1.body
      high x iter1 line1)
    (iter, line)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop body 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop0.body
  (v : alloc.vec.Vec Std.Usize)
  (low : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (high : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (table : Slice (Array Std.U64 16#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    16#usize))) (Slice (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done table)
  | some h =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v h
    let (line, index_mut_back) ← Slice.index_mut_usize table i
    let i1 ← 256#usize * h
    let x ← i1 + «from»
    let line1 ←
      ramp.rests.Rests.polynomial_loop0_loop0_loop0
        { start := 0#usize, «end» := ramp.rests.SIDE } low line x
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) high
    let b ← alloc.vec.Vec.is_empty Global v1
    if b
    then let s := index_mut_back line1
         ok (cont (iter1, s))
    else
      let line2 ←
        ramp.rests.Rests.polynomial_loop0_loop0_loop1
          { start := 0#usize, «end» := ramp.rests.SIDE } high line1 x
      let s := index_mut_back line2
      ok (cont (iter1, s))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (table : Slice (Array Std.U64 16#usize))
  (low : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (high : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) («from» : Std.Usize) :
  Result (Slice (Array Std.U64 16#usize))
  := do
  loop
    (fun (iter1, table1) => ramp.rests.Rests.polynomial_loop0_loop0.body v low
      high «from» iter1 table1)
    (iter, table)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop body 5:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop1_loop0.body
  (v : alloc.vec.Vec Std.Usize) (table : Slice (Array Std.U64 16#usize))
  (most : Std.I64) («from» : Std.Usize) (h : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) (outside : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize)) × Std.I64) ((Slice (Array Std.I32 256#usize)) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, outside))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v h
    let a ← Slice.index_usize table i1
    let i2 ← Array.index_usize a i
    let rest ← ramp.rests.rounded i2
    let i3 ← lift (core.num.I64.wrapping_sub most rest)
    let i4 ← lift (core.num.I64.wrapping_add most rest)
    let i5 ← lift (i3 ||| i4)
    let outside1 ← lift (outside ||| i5)
    let i6 ← «from» + i
    let (a1, index_mut_back) ← Slice.index_mut_usize out h
    let i7 ← lift (IScalar.cast .I32 rest)
    let a2 ← Array.update a1 i6 i7
    let s := index_mut_back a2
    ok (cont (iter1, s, outside1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop 5:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (table : Slice (Array Std.U64 16#usize))
  (out : Slice (Array Std.I32 256#usize)) (most : Std.I64) (outside : Std.I64)
  («from» : Std.Usize) (h : Std.Usize) :
  Result ((Slice (Array Std.I32 256#usize)) × Std.I64)
  := do
  loop
    (fun (iter1, out1, outside1) =>
      ramp.rests.Rests.polynomial_loop0_loop1_loop0.body v table most «from» h
      iter1 out1 outside1)
    (iter, out, outside)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop body 4:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop1.body
  (v : alloc.vec.Vec Std.Usize) (table : Slice (Array Std.U64 16#usize))
  (most : Std.I64) («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I32 256#usize)) (outside : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize)) × Std.I64) ((Slice (Array Std.I32 256#usize)) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, outside))
  | some h =>
    let (out1, outside1) ←
      ramp.rests.Rests.polynomial_loop0_loop1_loop0
        { start := 0#usize, «end» := ramp.rests.SIDE } v table out most outside
        «from» h
    ok (cont (iter1, out1, outside1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop 4:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (table : Slice (Array Std.U64 16#usize))
  (out : Slice (Array Std.I32 256#usize)) (most : Std.I64) (outside : Std.I64)
  («from» : Std.Usize) :
  Result ((Slice (Array Std.I32 256#usize)) × Std.I64)
  := do
  loop
    (fun (iter1, out1, outside1) =>
      ramp.rests.Rests.polynomial_loop0_loop1.body v table most «from» iter1
      out1 outside1)
    (iter, out, outside)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0.body
  (s : ramp.rests.Sums) (v : alloc.vec.Vec Std.Usize) (j : Std.Usize)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (low : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (high : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) (most : Std.I64)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (table : Slice (Array Std.U64 16#usize))
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (out : Slice (Array Std.I32 256#usize)) (outside : Std.I64) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (Slice (Array Std.U64 16#usize)) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U64 16#usize))) × (Slice (Array Std.I32
    256#usize)) × Std.I64) ((Slice (Array Std.U64 16#usize)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize))) × (Slice
    (Array Std.I32 256#usize)) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done (table, extra, out, outside))
  | some «from» =>
    let a := Array.repeat 16#usize 0#u64
    let table1 ←
      core.slice.Slice.fill (core.clone.CloneArray 16#usize
        core.clone.CloneU64) table a
    let i := alloc.vec.Vec.len v
    let table2 ←
      ramp.rests.Rests.polynomial_loop0_loop0 { start := 0#usize, «end» := i }
        v table1 low high «from»
    let (table3, extra1) ← ramp.rests.Sums.pass s table2 extra noises j «from»
    let i1 := alloc.vec.Vec.len v
    let (out1, outside1) ←
      ramp.rests.Rests.polynomial_loop0_loop1 { start := 0#usize, «end» := i1 }
        v table3 out most outside «from»
    ok (cont (iter1, table3, extra1, out1, outside1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.polynomial_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (s : ramp.rests.Sums) (v : alloc.vec.Vec Std.Usize) (j : Std.Usize)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (table : Slice (Array Std.U64 16#usize))
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (out : Slice (Array Std.I32 256#usize))
  (low : zeroize.Zeroizing (alloc.vec.Vec Std.I16))
  (high : zeroize.Zeroizing (alloc.vec.Vec Std.I16)) (most : Std.I64)
  (outside : Std.I64) :
  Result ((Slice (Array Std.U64 16#usize)) × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U64 16#usize))) × (Slice (Array Std.I32 256#usize)) × Std.I64)
  := do
  loop
    (fun (iter1, table1, extra1, out1, outside1) =>
      ramp.rests.Rests.polynomial_loop0.body s v j noises low high most iter1
      table1 extra1 out1 outside1)
    (iter, table, extra, out, outside)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::polynomial]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Rests.polynomial
  (self : ramp.rests.Rests) (j : Std.Usize)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (table : Slice (Array Std.U64 16#usize))
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (out : Slice (Array Std.I32 256#usize)) :
  Result (ramp.rests.Rests × (Slice (Array Std.U64 16#usize)) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize))) × (Slice
    (Array Std.I32 256#usize)))
  := do
  let (z, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) self.low j
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.I16)
  let (low, z2) := core.mem.replace z z1
  let (z3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) self.high j
  let z4 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I16.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.I16)
  let (high, z5) := core.mem.replace z3 z4
  let most ← shape.range j self.scale
  let iter ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := 0#usize, «end» := 256#usize } ramp.rests.SIDE
  let v := index_mut_back1 z5
  let v1 := index_mut_back z2
  let (table1, extra1, out1, outside) ←
    ramp.rests.Rests.polynomial_loop0 iter self.sums self.at j noises table
      extra out low high most 0#i64
  let (i, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) self.outside
  let i1 ← lift (i ||| outside)
  let z6 := deref_mut_back i1
  ok ({ self with low := v1, high := v, outside := z6 }, table1, extra1, out1)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::part]: loop body 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.part_loop0_loop0.body
  (rests : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I128 128#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I128 128#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some h =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        rests
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v h
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I128 128#usize)) v1 h
    let a2 ← shape.add_square a a1
    let v2 := index_mut_back a2
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::part]: loop 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.part_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rests : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize)))
  := do
  loop
    (fun (iter1, out1) => ramp.rests.Rests.part_loop0_loop0.body rests iter1
      out1)
    (iter, out)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::part]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.part_loop0.body
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : ramp.rests.Rests)
  (table : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (rests : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ramp.rests.Rests ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize))) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize))) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) ×
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize))))
    (ramp.rests.Rests × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128
    128#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some j =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        16#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        table
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (v1, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        rests
    let (s1, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v1)
    let (self1, s2, extra1, s3) ←
      ramp.rests.Rests.polynomial self j noises s extra s1
    let v2 := deref_mut_back3 s3
    let rests1 := deref_mut_back2 v2
    let v3 := deref_mut_back1 s2
    let table1 := deref_mut_back v3
    let out1 ←
      ramp.rests.Rests.part_loop0_loop0 { start := 0#usize, «end» := count }
        rests1 out
    ok (cont (iter1, self1, table1, extra1, rests1, out1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::part]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.part_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ramp.rests.Rests)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) (count : Std.Usize)
  (table : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (extra : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U64 16#usize)))
  (rests : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize))) :
  Result (ramp.rests.Rests × (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128
    128#usize))))
  := do
  loop
    (fun (iter1, self1, table1, extra1, rests1, out1) =>
      ramp.rests.Rests.part_loop0.body noises count iter1 self1 table1 extra1
      rests1 out1)
    (iter, self, table, extra, rests, out)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::part]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Rests.part
  (self : ramp.rests.Rests) («from» : Std.Usize) («to» : Std.Usize)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) :
  Result ((core.result.Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128
    128#usize))) Abort) × ramp.rests.Rests)
  := do
  let count := alloc.vec.Vec.len self.at
  let i ← self.sums.n - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.sums.lines i
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
      self.sums.idle
  let a := Array.repeat 16#usize 0#u64
  let r ←
    memory.room (core.clone.CloneArray 16#usize core.clone.CloneU64)
      (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) i1 a
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ← self.sums.n - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.sums.lines i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        self.sums.members
    let a1 := Array.repeat 16#usize 0#u64
    let r1 ←
      memory.room (core.clone.CloneArray 16#usize core.clone.CloneU64)
        (Array.Insts.ZeroizeZeroize 16#usize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) i3 a1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a2 := Array.repeat 256#usize 0#i32
      let r2 ←
        memory.room (core.clone.CloneArray 256#usize core.clone.CloneI32)
          (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes)) count a2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let a3 := Array.repeat 128#usize 0#i128
        let r3 ←
          memory.room (core.clone.CloneArray 128#usize core.clone.CloneI128)
            (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
            I128.Insts.ZeroizeDefaultIsZeroes)) count a3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (self1, out) ←
            ramp.rests.Rests.part_loop0 { start := «from», «end» := «to» } self
              noises count val val1 val2 val3
          ok (core.result.Result.Ok out, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize)))
              (core.convert.FromSame Abort) residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize)))
            (core.convert.FromSame Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize)))
          (core.convert.FromSame Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize)))
        (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::check]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.check_loop.body
  (i : Std.I64) (d : params.Derived)
  (second : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize)))
  (first : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize)))
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some h =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)))
        first
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I128 128#usize)) v h
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        128#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)))
        second
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I128 128#usize)) v1 h
    let r ← shape.check_squares d (Array.make 2#usize [ a, a1 ]) i
    let b ← core.result.Result.is_err r
    if b
    then ok (done false)
    else ok (cont iter1)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::check]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.check_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64) (d : params.Derived)
  (second : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize)))
  (first : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 128#usize))) :
  Result Bool
  := do
  loop
    (fun iter1 => ramp.rests.Rests.check_loop.body i d second first iter1)
    iter

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::check]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Rests.check
  (self : ramp.rests.Rests) (d : params.Derived)
  (noises : alloc.vec.Vec (Std.U64 × (alloc.vec.Vec (Array Std.I32
  256#usize)))) :
  Result (core.result.Result Bool Abort)
  := do
  let i ← params.L
  let i1 ← params.K
  let i2 ← i + i1
  let i3 ← params.L
  let (r, self1) ← ramp.rests.Rests.part self i3 i2 noises
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i4 ← params.L
    let (r1, self2) ← ramp.rests.Rests.part self1 0#usize i4 noises
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)
          self2.outside
      let i6 ← core.hint.black_box i5
      let b ← ct.open core.core.marker.CopyBool (i6 < 0#i64)
      if b
      then ok (core.result.Result.Ok false)
      else
        let i7 := alloc.vec.Vec.len self2.at
        let b1 ←
          ramp.rests.Rests.check_loop { start := 0#usize, «end» := i7 }
            self2.scale d val val1
        ok (core.result.Result.Ok b1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Bool (core.convert.FromSame Abort) residual

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::put]: loop body 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.put_loop0_loop0.body
  (piece : Slice (Array Std.I32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.I16)
  (lost : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.I16) ×
    Std.I32) ((Slice Std.I16) × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, lost))
  | some i =>
    let a ← Slice.index_usize piece j
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I16 i1)
    let low1 ← Slice.update low i i2
    let a1 ← Slice.index_usize piece j
    let i3 ← Array.index_usize a1 i
    let i4 ← Slice.index_usize low1 i
    let i5 ← lift (IScalar.cast .I32 i4)
    let i6 ← lift (i3 ^^^ i5)
    let lost1 ← lift (lost ||| i6)
    ok (cont (iter1, low1, lost1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::put]: loop 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.put_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (piece : Slice (Array Std.I32 256#usize)) (j : Std.Usize)
  (low : Slice Std.I16) (lost : Std.I32) :
  Result ((Slice Std.I16) × Std.I32)
  := do
  loop
    (fun (iter1, low1, lost1) => ramp.rests.Rests.put_loop0_loop0.body piece j
      iter1 low1 lost1)
    (iter, low, lost)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::put]: loop body 2:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.put_loop0_loop1.body
  (h : Std.Usize) (piece : Slice (Array Std.I32 256#usize)) (j : Std.Usize)
  (low : Slice Std.I16) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.I16))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ← Slice.index_usize piece j
    let i1 ← Array.index_usize a i
    let i2 ← Slice.index_usize low i
    let i3 ← lift (IScalar.cast .I32 i2)
    let i4 ← lift (core.num.I32.wrapping_sub i1 i3)
    let i5 ← i4 >>> 16#i32
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) v j
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) z
    let i6 ← 256#usize * h
    let i7 ← i6 + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I16)
        v1 i7
    let i8 ← lift (IScalar.cast .I16 i5)
    let v2 := index_mut_back1 i8
    let z1 := deref_mut_back v2
    let v3 := index_mut_back z1
    ok (cont (iter1, v3))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::put]: loop 2:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.put_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))
  (h : Std.Usize) (piece : Slice (Array Std.I32 256#usize)) (j : Std.Usize)
  (low : Slice Std.I16) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))
  := do
  loop
    (fun (iter1, v1) => ramp.rests.Rests.put_loop0_loop1.body h piece j low
      iter1 v1)
    (iter, v)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::put]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Rests.put_loop0.body
  (h : Std.Usize) (piece : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (self : ramp.rests.Rests) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ramp.rests.Rests)
    ramp.rests.Rests)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let (z, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) self.low j
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← 256#usize * h
    let i1 ← 256#usize * h
    let i2 ← i1 + 256#usize
    let (low, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) v { start := i, «end» := i2 }
    let (low1, lost) ←
      ramp.rests.Rests.put_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        piece j low 0#i32
    let z1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) self.high j
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes)) z1
    let b ← alloc.vec.Vec.is_empty Global v1
    if b
    then
      let i3 ← core.num.I32.wrapping_neg lost
      let i4 ← lift (lost ||| i3)
      let i5 ← lift (IScalar.cast .I64 i4)
      let (i6, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)
          self.outside
      let i7 ← lift (i6 ||| i5)
      let z2 := deref_mut_back1 i7
      let v2 := index_mut_back1 low1
      let z3 := deref_mut_back v2
      let v3 := index_mut_back z3
      ok (cont (iter1, { self with low := v3, outside := z2 }))
    else
      let v2 ←
        ramp.rests.Rests.put_loop0_loop1
          { start := 0#usize, «end» := 256#usize } self.high h piece j low1
      let v3 := index_mut_back1 low1
      let z2 := deref_mut_back v3
      let v4 := index_mut_back z2
      ok (cont (iter1, { self with low := v4, high := v2 }))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::put]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Rests.put_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ramp.rests.Rests)
  (h : Std.Usize) (piece : Slice (Array Std.I32 256#usize)) :
  Result ramp.rests.Rests
  := do
  loop
    (fun (iter1, self1) => ramp.rests.Rests.put_loop0.body h piece iter1 self1)
    (iter, self)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::put]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Rests.put
  (self : ramp.rests.Rests) (h : Std.Usize)
  (piece : Slice (Array Std.I32 256#usize)) :
  Result ramp.rests.Rests
  := do
  let i ← params.L
  let i1 ← params.K
  let i2 ← i + i1
  ramp.rests.Rests.put_loop0 { start := 0#usize, «end» := i2 } self h piece

/-- [pingo::ramp::rests::halves]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.halves_loop.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize) (wide1 : Bool)
  (low : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))
  (high : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))) (core.result.Result
    ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (low, high)))
  | some _ =>
    let i ← 256#usize * count
    let r ←
      memory.room core.clone.CloneI16 (zeroize.Zeroize.Blanket
        I16.Insts.ZeroizeDefaultIsZeroes) i 0#i16
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let low1 ← alloc.vec.Vec.push low val
      if wide1
      then
        let i1 ← 256#usize * count
        let r1 ←
          memory.room core.clone.CloneI16 (zeroize.Zeroize.Blanket
            I16.Insts.ZeroizeDefaultIsZeroes) i1 0#i16
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let high1 ← alloc.vec.Vec.push high val1
          ok (cont (iter1, true, low1, high1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) ×
              (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))))
              (core.convert.FromSame Abort) residual
          ok (done r2)
      else
        let r1 ←
          memory.room core.clone.CloneI16 (zeroize.Zeroize.Blanket
            I16.Insts.ZeroizeDefaultIsZeroes) 0#usize 0#i16
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let high1 ← alloc.vec.Vec.push high val1
          ok (cont (iter1, false, low1, high1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) ×
              (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))))
              (core.convert.FromSame Abort) residual
          ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) ×
          (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))))
          (core.convert.FromSame Abort) residual
      ok (done r1)

/-- [pingo::ramp::rests::halves]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.halves_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) (wide1 : Bool)
  (low : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))
  (high : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))) :
  Result (core.result.Result ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.I16))) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))))
    Abort)
  := do
  loop
    (fun (iter1, wide2, low1, high1) => ramp.rests.halves_loop.body count iter1
      wide2 low1 high1)
    (iter, wide1, low, high)

/-- [pingo::ramp::rests::halves]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.halves
  (count : Std.Usize) (wide1 : Bool) :
  Result (core.result.Result ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.I16))) × (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.I16))))
    Abort)
  := do
  let i ← params.L
  let i1 ← params.K
  let i2 ← i + i1
  ramp.rests.halves_loop { start := 0#usize, «end» := i2 } count wide1
    (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))
    (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.I16)))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::lines_of]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.lines_of_loop.body
  (self : ramp.rests.Sums) (held : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some h =>
    let i ← Slice.index_usize held h
    let i1 ← ramp.rests.Sums.line self i self.idle
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::lines_of]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.lines_of_loop
  (iter : core.ops.range.Range Std.Usize) (self : ramp.rests.Sums)
  (held : Slice Std.U64) (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => ramp.rests.Sums.lines_of_loop.body self held iter1
      out1)
    (iter, out)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::lines_of]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Sums.lines_of
  (self : ramp.rests.Sums) (held : Slice Std.U64) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Abort)
  := do
  let i := Slice.len held
  let r ← memory.space Std.Usize i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len held
    let out ←
      ramp.rests.Sums.lines_of_loop { start := 0#usize, «end» := i1 } self held
        val
    ok (core.result.Result.Ok out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.Usize) (core.convert.FromSame Abort) residual

/-- [pingo::ramp::rests::terms]: loop body 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.terms_loop0_loop0.body
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (weights : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done weights)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        weights j
    let i1 ← j - 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        weights i1
    let i3 ← lift (core.num.U64.wrapping_sub i i2)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        weights j
    let weights1 := index_mut_back i3
    ok (cont (iter1, weights1))

/-- [pingo::ramp::rests::terms]: loop 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.terms_loop0_loop0
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (weights : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, weights1) => ramp.rests.terms_loop0_loop0.body iter1 weights1)
    (iter, weights)

/-- [pingo::ramp::rests::terms]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.terms_loop0.body
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some a =>
    let i := alloc.vec.Vec.len weights
    let iter2 ←
      core.iter.traits.iterator.Iterator.rev.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        (core.ops.range.Range.Insts.DoubleEndedIterator
        core.iter.range.StepUsize) { start := a, «end» := i }
    let weights1 ← ramp.rests.terms_loop0_loop0 iter2 weights
    ok (cont (iter1, weights1))

/-- [pingo::ramp::rests::terms]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.terms_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, weights1) => ramp.rests.terms_loop0.body iter1 weights1)
    (iter, weights)

/-- [pingo::ramp::rests::terms]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.terms
  (weights : alloc.vec.Vec Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := alloc.vec.Vec.len weights
  ramp.rests.terms_loop0 { start := 1#usize, «end» := i } weights

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::new]: loop body 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.new_loop0_loop0.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lines)
  | some m =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) lines r
    let i ← m - 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← if m <= r
             then params.choose r m
             else ok 0#usize
    let count ← i1 + i2
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.Usize)) lines r
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        v1 m
    let v2 := index_mut_back1 count
    let lines1 := index_mut_back v2
    ok (cont (iter1, lines1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::new]: loop 1:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (r : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, lines1) => ramp.rests.Sums.new_loop0_loop0.body r iter1
      lines1)
    (iter, lines)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::new]: loop body 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.new_loop0.body
  (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lines)
  | some r =>
    let lines1 ←
      ramp.rests.Sums.new_loop0_loop0 { start := 1#usize, «end» := g } lines r
    ok (cont (iter1, lines1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::new]: loop 0:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.new_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize)
  (lines : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, lines1) => ramp.rests.Sums.new_loop0.body g iter1 lines1)
    (iter, lines)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::new]: loop body 2:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.new_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U64 11#usize) (i2 : Std.I64)
  (s : gauss.Shape) (s1 : gauss.Shape) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pieces : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pieces)
  | some k =>
    let i3 ← lift (UScalar.hcast .I64 k)
    let i4 ← i2 / i3
    let i5 ← i4 <<< ramp.WEIGHT
    let i6 ←
      ramp.Ramp.weight
        {
          n := i,
          active := i1,
          numbers := a,
          lcm := i2,
          piece := s,
          noise := s1
        } k
    let i7 ← i2 * i6
    let i8 ← i5 - i7
    let i9 ← g - k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        pieces i9
    let i10 ← lift (IScalar.hcast .U64 i8)
    let pieces1 := index_mut_back i10
    ok (cont (iter1, pieces1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::new]: loop 2:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.new_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U64 11#usize) (i2 : Std.I64) (s : gauss.Shape)
  (s1 : gauss.Shape) (g : Std.Usize) (pieces : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, pieces1) => ramp.rests.Sums.new_loop1.body i i1 a i2 s s1 g
      iter1 pieces1)
    (iter, pieces)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::new]: loop body 3:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop_body]
def _root_.pingo.ramp.rests.Sums.new_loop2.body
  (a : Array Std.U64 11#usize) (i : Std.I64) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (noises : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done noises)
  | some j =>
    let i1 ← -. i
    let i2 ← 7#usize + size
    let i3 ← i2 - 1#usize
    let i4 ← i3 - j
    let i5 ← Array.index_usize a i4
    let i6 ← lift (UScalar.hcast .I64 i5)
    let i7 ← i1 * i6
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        noises j
    let i8 ← lift (IScalar.hcast .U64 i7)
    let noises1 := index_mut_back i8
    ok (cont (iter1, noises1))

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::new]: loop 3:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[rust_loop]
def _root_.pingo.ramp.rests.Sums.new_loop2
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 11#usize)
  (i : Std.I64) (size : Std.Usize) (noises : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, noises1) => ramp.rests.Sums.new_loop2.body a i size iter1
      noises1)
    (iter, noises)

/-- [pingo::ramp::rests::{pingo::ramp::rests::Sums}::new]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Sums.new
  (ramp1 : ramp.Ramp) (party : Std.Usize) : Result ramp.rests.Sums := do
  let g ← ramp.Ramp.g ramp1
  let i ← Array.index_usize ramp1.numbers 2#usize
  let size ← lift (UScalar.cast .Usize i)
  let v ← alloc.vec.from_elem core.clone.CloneUsize 1#usize g
  let lines ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneUsize) v
      ramp1.n
  let lines1 ←
    ramp.rests.Sums.new_loop0 { start := 0#usize, «end» := ramp1.n } g lines
  let pieces ← alloc.vec.from_elem core.clone.CloneU64 0#u64 g
  let noises ← alloc.vec.from_elem core.clone.CloneU64 0#u64 size
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize g ramp1.active
  let i2 ← i1 + 1#usize
  let pieces1 ←
    ramp.rests.Sums.new_loop1 { start := 1#usize, «end» := i2 } ramp1.n
      ramp1.active ramp1.numbers ramp1.lcm ramp1.piece ramp1.noise g pieces
  let noises1 ←
    ramp.rests.Sums.new_loop2 { start := 0#usize, «end» := size } ramp1.numbers
      ramp1.lcm size noises
  let pieces2 ← ramp.rests.terms pieces1
  let noises2 ← ramp.rests.terms noises1
  let i3 ← g - 1#usize
  let i4 ← size - 1#usize
  ok
    {
      n := ramp1.n,
      party,
      idle := i3,
      members := i4,
      lines := lines1,
      pieces := pieces2,
      noises := noises2
    }

/-- [pingo::ramp::rests::NARROW]
    Source: 'glaze/shared/src/ramp/rests.rs' -/
@[global_simps, irreducible]
def _root_.pingo.ramp.rests.NARROW : Result Std.U64 := 1#u64 <<< 20#i32

/-- [pingo::ramp::rests::{pingo::ramp::rests::Rests}::new]:
    Source: 'glaze/shared/src/ramp/rests.rs' -/
def _root_.pingo.ramp.rests.Rests.new
  (ramp1 : ramp.Ramp) (party : Std.Usize) (held : Slice Std.U64) :
  Result (core.result.Result ramp.rests.Rests Abort)
  := do
  let sums ← ramp.rests.Sums.new ramp1 party
  let i ← Array.index_usize ramp1.numbers 3#usize
  let i1 ← ramp.rests.NARROW
  let r ← ramp.rests.Sums.lines_of sums held
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 := Slice.len held
    let r1 ← ramp.rests.halves i2 (i > i1)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (low, high) := val1
      let i3 ← ramp.Ramp.scale ramp1
      let z ←
        zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes) 0#i64
      ok (core.result.Result.Ok
        { sums, scale := i3, «at» := val, low, high, outside := z })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ramp.rests.Rests (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ramp.rests.Rests (core.convert.FromSame Abort) residual

end pingo
