-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesScore.Types
import Rust.GlazeSamplesScore.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::relation::values::ROWS]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.values.ROWS : Std.Usize := 59#usize

/-- [glaze_lasting_samples::relation::values::DIM]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.values.DIM : Std.Usize := 257#usize

/-- [glaze_lasting_samples::relation::values::TESTED]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.TESTED : Result Std.Usize := do
  let i ← relation.values.DIM + 128#usize
  i + 6#usize

/-- [glaze_lasting_samples::relation::values::NORM]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.values.NORM : Std.I64 := 4101#i64

/-- [glaze_lasting_samples::relation::values::at::A]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.values.at.A : Std.Usize := 0#usize

/-- [glaze_lasting_samples::relation::values::at::KAPPA]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.at.KAPPA : Std.Usize := 257#usize

/-- [glaze_lasting_samples::relation::values::at::BITS]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.at.BITS : Std.Usize := 385#usize

/-- [glaze_lasting_samples::relation::values::at::E]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.values.at.E : Std.Usize := 395#usize

/-- [glaze_lasting_samples::relation::values::at::MU]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.values.at.MU : Std.Usize := 396#usize

/-- [glaze_lasting_samples::relation::values::at::Y]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.relation.values.at.Y : Std.Usize := 400#usize

/-- [glaze_lasting_samples::relation::values::at::SIGN]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.at.SIGN : Std.Usize := 459#usize

/-- [glaze_lasting_samples::relation::values::at::ROOTS]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.at.ROOTS : Std.Usize := 460#usize

/-- [glaze_lasting_samples::relation::values::at::TOP]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.at.TOP : Std.Usize := 466#usize

/-- [glaze_lasting_samples::relation::values::at::JOINS]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.at.JOINS : Std.Usize := 467#usize

/-- [glaze_lasting_samples::relation::values::at::RADIUS]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.at.RADIUS : Std.Usize := 470#usize

/-- [glaze_lasting_samples::relation::values::at::BETA]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.at.BETA : Std.Usize := 471#usize

/-- [glaze_lasting_samples::relation::values::at::LIMBS]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.at.LIMBS : Std.Usize := 472#usize

/-- [glaze_lasting_samples::relation::values::range::GAP]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.GAP : Std.Usize := 0#usize

/-- [glaze_lasting_samples::relation::values::range::KAPPA]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.KAPPA : Std.Usize := 1#usize

/-- [glaze_lasting_samples::relation::values::range::LOW]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.LOW : Std.Usize := 2#usize

/-- [glaze_lasting_samples::relation::values::range::HIGH]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.HIGH : Std.Usize := 3#usize

/-- [glaze_lasting_samples::relation::values::range::X1]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.X1 : Std.Usize := 4#usize

/-- [glaze_lasting_samples::relation::values::range::OTHER]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.OTHER : Std.Usize := 5#usize

/-- [glaze_lasting_samples::relation::values::range::NA]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.NA : Std.Usize := 6#usize

/-- [glaze_lasting_samples::relation::values::range::EA]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.EA : Std.Usize := 7#usize

/-- [glaze_lasting_samples::relation::values::range::NB]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.NB : Std.Usize := 8#usize

/-- [glaze_lasting_samples::relation::values::range::N0]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.N0 : Std.Usize := 9#usize

/-- [glaze_lasting_samples::relation::values::range::SLACK]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.relation.values.range.SLACK : Std.Usize := 10#usize

/-- [glaze_lasting_samples::relation::values::{impl core::clone::Clone for glaze_lasting_samples::relation::values::Range}::clone]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.Range.Insts.CoreCloneClone.clone
  (self : relation.values.Range) : Result relation.values.Range := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.first)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneI64 self.weights
  let i1 ← lift (core.clone.impls.CloneI64.clone self.least)
  let i2 ← lift (core.clone.impls.CloneI64.clone self.free)
  ok { first := i, weights := v, least := i1, free := i2 }

/-- Trait implementation: [glaze_lasting_samples::relation::values::{impl core::clone::Clone for glaze_lasting_samples::relation::values::Range}]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.values.Range.Insts.CoreCloneClone : core.clone.Clone
  relation.values.Range := {
  clone := relation.values.Range.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting_samples::relation::values::plain]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.plain_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← 1#i64 <<< i1
    let out1 ← alloc.vec.Vec.push out i2
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::relation::values::plain]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.plain_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => relation.values.plain_loop.body iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::values::plain]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.plain
  (n : Std.Usize) : Result (alloc.vec.Vec Std.I64) := do
  let i ← n + 1#usize
  let out := alloc.vec.Vec.with_capacity Std.I64 i
  relation.values.plain_loop { start := 0#usize, «end» := n } out

/-- [glaze_lasting_samples::relation::values::with_free_bit]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.with_free_bit_loop.body
  (top : Std.I64) (n : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← 2#usize * n
  let i1 ← 2#i64 <<< i
  if i1 <= top
  then let n1 ← n + 1#usize
       ok (cont n1)
  else ok (done n)

/-- [glaze_lasting_samples::relation::values::with_free_bit]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.with_free_bit_loop
  (top : Std.I64) (n : Std.Usize) : Result Std.Usize := do
  loop
    (fun n1 => relation.values.with_free_bit_loop.body top n1)
    n

/-- [glaze_lasting_samples::relation::values::with_free_bit]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.with_free_bit
  (top : Std.I64) : Result ((alloc.vec.Vec Std.I64) × Std.I64) := do
  let n ← relation.values.with_free_bit_loop top 1#usize
  let i ← n - 1#usize
  let weights ← relation.values.plain i
  let i1 ← n - 1#usize
  let i2 ← 2#usize * i1
  let last ← 1#i64 <<< i2
  let i3 ← top - last
  let i4 ← i3 + 1#i64
  let third ← i4 / 3#i64
  let w ← if third < last
          then ok third
          else ok last
  let weights1 ← alloc.vec.Vec.push weights w
  let i5 ← top - last
  let i6 ← i5 + 1#i64
  let i7 ← 3#i64 * w
  let i8 ← i6 - i7
  ok (weights1, i8)

/-- [glaze_lasting_samples::relation::values::ranges]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.ranges_loop.body
  (i : Std.I64) (counts : Array Std.Usize 11#usize)
  (least : Array Std.I64 11#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec relation.values.Range) (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    relation.values.Range) × Std.Usize) (alloc.vec.Vec relation.values.Range))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i1 ← Array.index_usize counts r
    let weights ← relation.values.plain i1
    let weights1 ←
      if r = relation.values.range.NA
      then alloc.vec.Vec.push weights 450475#i64
      else ok weights
    let i2 ← Array.index_usize counts r
    let (weights2, free) ←
      if i2 = 0#usize
      then
        do
        let i3 ←
          if r = relation.values.range.KAPPA
          then ok 31#i64
          else 2#i64 * i
        relation.values.with_free_bit i3
      else ok (weights1, 0#i64)
    let count := alloc.vec.Vec.len weights2
    let i3 ← Array.index_usize least r
    let out1 ←
      alloc.vec.Vec.push out ({ first, weights := weights2, least := i3, free }
        : relation.values.Range)
    let first1 ← first + count
    ok (cont (iter1, out1, first1))

/-- [glaze_lasting_samples::relation::values::ranges]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.ranges_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64)
  (counts : Array Std.Usize 11#usize)
  (out : alloc.vec.Vec relation.values.Range) (first : Std.Usize)
  (least : Array Std.I64 11#usize) :
  Result (alloc.vec.Vec relation.values.Range)
  := do
  loop
    (fun (iter1, out1, first1) => relation.values.ranges_loop.body i counts
      least iter1 out1 first1)
    (iter, out, first)

/-- [glaze_lasting_samples::relation::values::ranges]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.ranges
  (numbers : relation.Numbers) :
  Result (alloc.vec.Vec relation.values.Range)
  := do
  let out := alloc.vec.Vec.with_capacity relation.values.Range 11#usize
  let i ← 1#i64 <<< 15#i32
  let i1 ← -. i
  let i2 ← 1#i64 <<< 15#i32
  let i3 ← -. i2
  let i4 ← 1#i64 <<< 19#i32
  let i5 ← -. i4
  let i6 ← -. numbers.slack
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        3#usize, 0#usize, 7#usize, 4#usize, 8#usize, 8#usize, 10#usize,
        8#usize, 8#usize, 10#usize, 0#usize
        ]))
  let i7 := Slice.len s
  relation.values.ranges_loop { start := 0#usize, «end» := i7 } numbers.slack
    (Array.make 11#usize [
      3#usize, 0#usize, 7#usize, 4#usize, 8#usize, 8#usize, 10#usize, 8#usize,
      8#usize, 10#usize, 0#usize
      ]) out relation.values.at.LIMBS
    (Array.make 11#usize [
      0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, (-1200000)#i64, i1, i3, i5, i6
      ])

/-- [glaze_lasting_samples::relation::values::count]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.count (numbers : relation.Numbers) : Result Std.Usize := do
  let ranges ← relation.values.ranges numbers
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      relation.values.Range) ranges relation.values.range.SLACK
  let r1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      relation.values.Range) ranges relation.values.range.SLACK
  let i := alloc.vec.Vec.len r1.weights
  r.first + i

/-- [glaze_lasting_samples::relation::values::residue]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.residue (x : Std.I64) : Result moulin_core.field.Fp := do
  let i ← lift (IScalar.hcast .U64 x)
  let i1 ← moulin_core.field.P
  let i2 ← i1 <<< 18#i32
  let i3 ← lift (core.num.U64.wrapping_add i i2)
  moulin_core.field.Fp.reduce i3

/-- [glaze_lasting_samples::relation::values::above]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.above (a : Std.I64) (b : Std.I64) : Result Std.I64 := do
  let i ← lift (core.num.I64.wrapping_sub b a)
  let i1 ← i >>> 63#i32
  core.hint.black_box i1

/-- [glaze_lasting_samples::relation::values::spell]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.spell_loop0.body
  (v : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (below : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← 3#i64 * i1
    let below1 ← below + i2
    ok (cont (iter1, below1))

/-- [glaze_lasting_samples::relation::values::spell]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.spell_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I64)
  (below : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, below1) => relation.values.spell_loop0.body v iter1 below1)
    (iter, below)

/-- [glaze_lasting_samples::relation::values::spell]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.spell_loop1_loop0.body
  (v : alloc.vec.Vec Std.I64) (v1 : Std.I64) (below : Std.I64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.I64) (limb : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.I64) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI64 iter
  match o with
  | none => ok (done limb)
  | some t =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← t * i1
    let i3 ← below + i2
    let i4 ← relation.values.above v1 i3
    let limb1 ← lift (core.num.I64.wrapping_sub limb i4)
    ok (cont (iter1, limb1))

/-- [glaze_lasting_samples::relation::values::spell]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.spell_loop1_loop0
  (iter : core.ops.range.Range Std.I64) (v : alloc.vec.Vec Std.I64)
  (v1 : Std.I64) (below : Std.I64) (i : Std.Usize) (limb : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, limb1) => relation.values.spell_loop1_loop0.body v v1 below i
      iter1 limb1)
    (iter, limb)

/-- [glaze_lasting_samples::relation::values::spell]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.spell_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.I64)
  (iter : core.ops.range.Range Std.Usize) (w : Slice moulin_core.field.Fp)
  (v1 : Std.I64) (below : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp) × Std.I64 × Std.I64) ((Slice moulin_core.field.Fp) ×
    Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, v1))
  | some step =>
    let i1 := alloc.vec.Vec.len v
    let i2 ← i1 - step
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i2
    let i4 ← 3#i64 * i3
    let below1 ← below - i4
    let limb ←
      relation.values.spell_loop1_loop0 { start := 0#i64, «end» := 3#i64 } v v1
        below1 i2 0#i64
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i2
    let i6 ← lift (core.num.I64.wrapping_mul limb i5)
    let v2 ← lift (core.num.I64.wrapping_sub v1 i6)
    let i7 ← lift (IScalar.hcast .U64 limb)
    let f ← moulin_core.field.Fp.residue i7
    let i8 ← i + i2
    let s ← Slice.update w i8 f
    ok (cont (iter1, s, v2, below1))

/-- [glaze_lasting_samples::relation::values::spell]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.spell_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.I64) (w : Slice moulin_core.field.Fp) (v1 : Std.I64)
  (below : Std.I64) :
  Result ((Slice moulin_core.field.Fp) × Std.I64)
  := do
  loop
    (fun (iter1, w1, v2, below1) => relation.values.spell_loop1.body i v iter1
      w1 v2 below1)
    (iter, w, v1, below)

/-- [glaze_lasting_samples::relation::values::spell]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.spell
  (value : Std.I64) (r : relation.values.Range)
  (w : Slice moulin_core.field.Fp) :
  Result (Std.U64 × (Slice moulin_core.field.Fp))
  := do
  let v ← lift (core.num.I64.wrapping_sub value r.least)
  let i := alloc.vec.Vec.len r.weights
  let below ←
    relation.values.spell_loop0 { start := 0#usize, «end» := i } r.weights
      0#i64
  let i1 ← relation.values.above v below
  let i2 ← lift (i1 &&& r.free)
  let v1 ← lift (core.num.I64.wrapping_sub v i2)
  let i3 := alloc.vec.Vec.len r.weights
  let (w1, v2) ←
    relation.values.spell_loop1 { start := 1#usize, «end» := i3 } r.first
      r.weights w v1 below
  let f ← relation.values.residue v2
  let w2 ← Slice.update w1 r.first f
  let i4 ← v2 >>> 2#i32
  let i5 ← lift (IScalar.hcast .U64 i4)
  ok (i5, w2)

/-- [glaze_lasting_samples::relation::values::root]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.root (left : Std.I64) : Result (Std.I64 × Std.I64) := do
  let i ← left >>> 63#i32
  let i1 ← core.hint.black_box i
  let i2 ← lift (~~~ i1)
  let i3 ← lift (left &&& i2)
  let i4 ← lift (IScalar.hcast .U128 i3)
  let i5 ← glaze.fixed.isqrt i4
  let r ← lift (UScalar.hcast .I64 i5)
  let i6 ← lift (core.num.I64.wrapping_mul r r)
  let left1 ← lift (core.num.I64.wrapping_sub left i6)
  ok (r, left1)

/-- [glaze_lasting_samples::relation::values::whole]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.whole_loop.body
  (kappa : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I64 256#usize))) (zeroize.Zeroizing (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Slice.index_usize kappa t
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) out
    let a1 ← Array.update a t i
    let i1 ← Slice.index_usize kappa t
    let i2 ← core.num.I64.wrapping_neg i1
    let out1 := deref_mut_back a1
    let (a2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) out1
    let i3 ← 256#usize - t
    let a3 ← Array.update a2 i3 i2
    let z := deref_mut_back1 a3
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::relation::values::whole]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.whole_loop
  (iter : core.ops.range.Range Std.Usize) (kappa : Slice Std.I64)
  (out : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (zeroize.Zeroizing (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => relation.values.whole_loop.body kappa iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::values::whole]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.whole
  (kappa : Slice Std.I64) :
  Result (zeroize.Zeroizing (Array Std.I64 256#usize))
  := do
  let a := Array.repeat 256#usize 0#i64
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let i ← Slice.index_usize kappa 0#usize
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) out
  let a2 ← Array.update a1 0#usize i
  let z := deref_mut_back a2
  relation.values.whole_loop { start := 1#usize, «end» := 128#usize } kappa z

/-- [glaze_lasting_samples::relation::values::leaf]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.leaf_loop0.body
  (pre : glaze_lasting.relation.Pre) (iter : core.ops.range.Range Std.Usize)
  (w : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (glaze_lasting.relation.Pre × (Slice
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pre, w))
  | some i =>
    let i1 ← Array.index_usize pre.a i
    let i2 ← lift (IScalar.cast .I64 i1)
    let f ← relation.values.residue i2
    let i3 ← relation.values.at.A + i
    let s ← Slice.update w i3 f
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::values::leaf]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.leaf_loop0
  (iter : core.ops.range.Range Std.Usize) (pre : glaze_lasting.relation.Pre)
  (w : Slice moulin_core.field.Fp) :
  Result (glaze_lasting.relation.Pre × (Slice moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.values.leaf_loop0.body pre iter1 w1)
    (iter, w)

/-- [glaze_lasting_samples::relation::values::leaf]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.leaf_loop1.body
  (kappa : Array Std.I32 128#usize) (iter : core.ops.range.Range Std.Usize)
  (w : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some t =>
    let i ← Array.index_usize kappa t
    let i1 ← lift (IScalar.cast .I64 i)
    let f ← relation.values.residue i1
    let i2 ← relation.values.at.KAPPA + t
    let s ← Slice.update w i2 f
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::values::leaf]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.leaf_loop1
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I32 128#usize)
  (w : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, w1) => relation.values.leaf_loop1.body kappa iter1 w1)
    (iter, w)

/-- [glaze_lasting_samples::relation::values::leaf]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.leaf_loop2.body
  (pre : glaze_lasting.relation.Pre) (iter : core.ops.range.Range Std.Usize)
  (w : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (glaze_lasting.relation.Pre × (Slice
    moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pre, w))
  | some i =>
    let i1 ← i / 5#usize
    let i2 ← Array.index_usize pre.j i1
    let i3 ← i % 5#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u8)
    let i6 ← lift (UScalar.cast .U64 i5)
    let f ← moulin_core.field.Fp.residue i6
    let i7 ← relation.values.at.BITS + i
    let s ← Slice.update w i7 f
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::values::leaf]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.leaf_loop2
  (iter : core.ops.range.Range Std.Usize) (pre : glaze_lasting.relation.Pre)
  (w : Slice moulin_core.field.Fp) :
  Result (glaze_lasting.relation.Pre × (Slice moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.values.leaf_loop2.body pre iter1 w1)
    (iter, w)

/-- [glaze_lasting_samples::relation::values::leaf]: loop body 3:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.leaf_loop3.body
  (a : Array glaze_proof.field.Fp 4#usize)
  (iter : core.ops.range.Range Std.Usize) (w : Slice moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    moulin_core.field.Fp)) (Slice moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    let f ← Array.index_usize a j
    let i ← glaze_proof.field.Fp.to_u64 f
    let f1 ← moulin_core.field.Fp.reduce i
    let i1 ← relation.values.at.MU + j
    let s ← Slice.update w i1 f1
    ok (cont (iter1, s))

/-- [glaze_lasting_samples::relation::values::leaf]: loop 3:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.leaf_loop3
  (iter : core.ops.range.Range Std.Usize)
  (a : Array glaze_proof.field.Fp 4#usize) (w : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, w1) => relation.values.leaf_loop3.body a iter1 w1)
    (iter, w)

/-- [glaze_lasting_samples::relation::values::leaf]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.leaf
  (kappa : Array Std.I32 128#usize) (pre : glaze_lasting.relation.Pre)
  (w : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let (pre1, w1) ←
    relation.values.leaf_loop0
      { start := 0#usize, «end» := relation.values.DIM } pre w
  let w2 ←
    relation.values.leaf_loop1 { start := 0#usize, «end» := 128#usize } kappa
      w1
  let (pre2, w3) ←
    relation.values.leaf_loop2 { start := 0#usize, «end» := 10#usize } pre1 w2
  let i ← glaze_proof.field.Fp.to_u64 pre2.e
  let f ← moulin_core.field.Fp.reduce i
  let s ← Slice.update w3 relation.values.at.E f
  relation.values.leaf_loop3 { start := 0#usize, «end» := 4#usize } pre2.mu s

/-- [glaze_lasting_samples::relation::values::equal]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.equal (x : Std.I64) (y : Std.I64) : Result Std.I64 := do
  let d ← lift (x ^^^ y)
  let i ← core.num.I64.wrapping_neg d
  let i1 ← lift (d ||| i)
  let i2 ← i1 >>> 63#i32
  let i3 ← core.hint.black_box i2
  let i4 ← lift (~~~ i3)
  ok (i4 &&& 1#i64)

/-- [glaze_lasting_samples::relation::values::shell]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.shell_loop.body
  (named : Std.I64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    3#usize)) (Array Std.I64 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i ← lift (UScalar.hcast .I64 s)
    let here ← relation.values.equal i named
    let i1 ← Array.index_usize out 1#usize
    let i2 ← Array.index_usize glaze.tables.LOW s
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← lift (core.num.I64.wrapping_mul here i3)
    let i5 ← lift (core.num.I64.wrapping_add i1 i4)
    let out1 ← Array.update out 1#usize i5
    let i6 ← Array.index_usize out1 2#usize
    let i7 ← Array.index_usize glaze.tables.HIGH s
    let i8 ← lift (UScalar.hcast .I64 i7)
    let i9 ← lift (core.num.I64.wrapping_mul here i8)
    let i10 ← lift (core.num.I64.wrapping_add i6 i9)
    let a ← Array.update out1 2#usize i10
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::relation::values::shell]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.shell_loop
  (iter : core.ops.range.Range Std.Usize) (named : Std.I64)
  (out : Array Std.I64 3#usize) :
  Result (Array Std.I64 3#usize)
  := do
  loop
    (fun (iter1, out1) => relation.values.shell_loop.body named iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::values::shell]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.shell
  (st : relation.Statement) (pre : glaze_lasting.relation.Pre) :
  Result (Array Std.I64 3#usize)
  := do
  let i ← Array.index_usize pre.j 0#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← Array.index_usize st.shifts 0#usize
  let i3 ← lift (UScalar.hcast .I64 i2)
  let i4 ← lift (core.num.I64.wrapping_add i1 i3)
  let first ← lift (i4 &&& 31#i64)
  let i5 ← Array.index_usize pre.j 1#usize
  let i6 ← lift (UScalar.hcast .I64 i5)
  let i7 ← Array.index_usize st.shifts 1#usize
  let i8 ← lift (UScalar.hcast .I64 i7)
  let i9 ← lift (core.num.I64.wrapping_add i6 i8)
  let second ← lift (i9 &&& 31#i64)
  let top ← relation.values.equal first 31#i64
  let i10 ← lift (core.num.I64.wrapping_mul top second)
  let named ← lift (core.num.I64.wrapping_add first i10)
  let s ← lift (Array.to_slice glaze.tables.LOW)
  let i11 := Slice.len s
  relation.values.shell_loop { start := 0#usize, «end» := i11 } named
    (Array.make 3#usize [ top, 0#i64, 0#i64 ])

/-- [glaze_lasting_samples::relation::values::form]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.form_loop0_loop0.body
  (a : Array Std.I32 257#usize) (row : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32) Std.I32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← Array.index_usize a i
    let i4 ← lift (core.num.I32.wrapping_mul i2 i3)
    let sum1 ← lift (core.num.I32.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::relation::values::form]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.form_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I32 257#usize)
  (row : Slice Std.I16) (sum : Std.I32) :
  Result Std.I32
  := do
  loop
    (fun (iter1, sum1) => relation.values.form_loop0_loop0.body a row iter1
      sum1)
    (iter, sum)

/-- [glaze_lasting_samples::relation::values::form]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.form_loop0.body
  (m : Slice Std.I16) (k : Slice Std.I64) (a : Array Std.I32 257#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← t * relation.values.DIM
    let i1 ← t + 1#usize
    let i2 ← i1 * relation.values.DIM
    let row ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I16) m { start := i, «end» := i2 }
    let sum ←
      relation.values.form_loop0_loop0
        { start := 0#usize, «end» := relation.values.DIM } a row 0#i32
    let i3 ← Slice.index_usize k t
    let i4 ← lift (IScalar.cast .I64 sum)
    let i5 ← lift (core.num.I64.wrapping_mul i3 i4)
    let out1 ← lift (core.num.I64.wrapping_add out i5)
    ok (cont (iter1, out1))

/-- [glaze_lasting_samples::relation::values::form]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.form_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Slice Std.I16)
  (k : Slice Std.I64) (a : Array Std.I32 257#usize) (out : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, out1) => relation.values.form_loop0.body m k a iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::relation::values::form]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.values.form
  (m : Slice Std.I16) (k : Slice Std.I64) (a : Array Std.I32 257#usize) :
  Result Std.I64
  := do
  relation.values.form_loop0 { start := 0#usize, «end» := relation.values.DIM }
    m k a 0#i64

/-- [glaze_lasting_samples::relation::values::witness]: loop body 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.witness_loop0.body
  (kappa : Array Std.I32 128#usize) (a : Array Std.I32 257#usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) (off : Std.U64)
  (left : zeroize.Zeroizing (Array Std.I64 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) × Std.U64 ×
    (zeroize.Zeroizing (Array Std.I64 3#usize))) ((moulin_core.secret.Secret
    (alloc.vec.Vec Std.I32)) × Std.U64 × (zeroize.Zeroizing (Array Std.I64
    3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, off, left))
  | some i =>
    let i1 ←
      if i < relation.values.DIM
      then Array.index_usize a i
      else do
           let i2 ← i - relation.values.DIM
           Array.index_usize kappa i2
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32) v
        i
    let v1 := index_mut_back i1
    let x1 := deref_mut_back v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) x1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v2 i
    let v3 ← lift (IScalar.cast .I64 i2)
    let side ← lift (UScalar.cast_fromBool .Usize (i >= relation.values.DIM))
    let i3 ← 1#i64 <<< 13#i32
    let i4 ← lift (core.num.I64.wrapping_add v3 i3)
    let i5 ← i4 >>> 14#i32
    let i6 ← lift (IScalar.hcast .U64 i5)
    let off1 ← lift (off ||| i6)
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) left
    let i7 ← Array.index_usize a1 side
    let i8 ← lift (core.num.I64.wrapping_mul v3 v3)
    let i9 ← lift (IScalar.cast_fromBool .I64 (i > relation.values.DIM))
    let i10 ← 1#i64 + i9
    let i11 ← lift (core.num.I64.wrapping_mul i8 i10)
    let i12 ← lift (core.num.I64.wrapping_sub i7 i11)
    let (a2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) left
    let a3 ← Array.update a2 side i12
    let z := deref_mut_back1 a3
    ok (cont (iter1, x1, off1, z))

/-- [glaze_lasting_samples::relation::values::witness]: loop 0:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.witness_loop0
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I32 128#usize)
  (a : Array Std.I32 257#usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) (off : Std.U64)
  (left : zeroize.Zeroizing (Array Std.I64 3#usize)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) × Std.U64 ×
    (zeroize.Zeroizing (Array Std.I64 3#usize)))
  := do
  loop
    (fun (iter1, x1, off1, left1) => relation.values.witness_loop0.body kappa a
      iter1 x1 off1 left1)
    (iter, x, off, left)

/-- [glaze_lasting_samples::relation::values::witness]: loop body 1:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.witness_loop1.body
  (kappa : Array Std.I32 128#usize) (off : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (wide1 : zeroize.Zeroizing (Array Std.I64 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I64 128#usize))) (zeroize.Zeroizing (Array Std.I64 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide1)
  | some t =>
    let i ← Array.index_usize kappa t
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← core.num.U64.wrapping_neg off
    let i3 ← lift (off ||| i2)
    let i4 ← lift (UScalar.hcast .I64 i3)
    let i5 ← i4 >>> 63#i32
    let i6 ← core.hint.black_box i5
    let i7 ← lift (~~~ i6)
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) wide1
    let i8 ← lift (i1 &&& i7)
    let a1 ← Array.update a t i8
    let z := deref_mut_back a1
    ok (cont (iter1, z))

/-- [glaze_lasting_samples::relation::values::witness]: loop 1:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.witness_loop1
  (iter : core.ops.range.Range Std.Usize) (kappa : Array Std.I32 128#usize)
  (off : Std.U64) (wide1 : zeroize.Zeroizing (Array Std.I64 128#usize)) :
  Result (zeroize.Zeroizing (Array Std.I64 128#usize))
  := do
  loop
    (fun (iter1, wide2) => relation.values.witness_loop1.body kappa off iter1
      wide2)
    (iter, wide1)

/-- [glaze_lasting_samples::relation::values::witness]: loop body 2:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.witness_loop2.body
  (iter : core.ops.range.Range Std.Usize)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (left : zeroize.Zeroizing (Array Std.I64 3#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) × (zeroize.Zeroizing
    (Array Std.I64 3#usize))) ((moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I32)) × (zeroize.Zeroizing (Array Std.I64 3#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, x, left))
  | some g =>
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) left
    let i ←
      Array.index_usize
        (Array.make 6#usize [
          0#usize, 0#usize, 1#usize, 1#usize, 1#usize, 2#usize
          ]) g
    let (i1, index_mut_back) ← Array.index_mut_usize a i
    let (i2, i3) ← relation.values.root i1
    let (v, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) x
    let i4 ← relation.values.DIM + 128#usize
    let i5 ← i4 + g
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32) v
        i5
    let i6 ← lift (IScalar.cast .I32 i2)
    let v1 := index_mut_back1 i6
    let x1 := deref_mut_back1 v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) x1
    let i7 ← relation.values.DIM + 128#usize
    let i8 ← i7 + g
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v2 i8
    let i10 ← lift (IScalar.cast .I64 i9)
    let f ← relation.values.residue i10
    let (v3, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w
    let i11 ← relation.values.at.ROOTS + g
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v3 i11
    let v4 := index_mut_back2 f
    let w1 := deref_mut_back2 v4
    let a1 := index_mut_back i3
    let z := deref_mut_back a1
    ok (cont (iter1, w1, x1, z))

/-- [glaze_lasting_samples::relation::values::witness]: loop 2:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.witness_loop2
  (iter : core.ops.range.Range Std.Usize)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I32))
  (left : zeroize.Zeroizing (Array Std.I64 3#usize)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I32)) × (zeroize.Zeroizing
    (Array Std.I64 3#usize)))
  := do
  loop
    (fun (iter1, w1, x1, left1) => relation.values.witness_loop2.body iter1 w1
      x1 left1)
    (iter, w, x, left)

/-- [glaze_lasting_samples::relation::values::witness]: loop body 3:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.witness_loop3.body
  (kc : zeroize.Zeroizing (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (k : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (room : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Std.I64)
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (k, room))
  | some t =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kc
    let i ← Array.index_usize a t
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) k
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        t
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kc
    let i1 ← Array.index_usize a1 t
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) kc
    let i2 ← Array.index_usize a2 t
    let i3 ← lift (core.num.I64.wrapping_mul i1 i2)
    let room1 ← lift (core.num.I64.wrapping_sub room i3)
    let v1 := index_mut_back i
    let k1 := deref_mut_back v1
    ok (cont (iter1, k1, room1))

/-- [glaze_lasting_samples::relation::values::witness]: loop 3:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.witness_loop3
  (iter : core.ops.range.Range Std.Usize)
  (kc : zeroize.Zeroizing (Array Std.I64 256#usize))
  (k : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (room : Std.I64) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Std.I64)
  := do
  loop
    (fun (iter1, k1, room1) => relation.values.witness_loop3.body kc iter1 k1
      room1)
    (iter, k, room)

/-- [glaze_lasting_samples::relation::values::witness]: loop body 4:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.witness_loop4.body
  (iter : core.ops.range.Range Std.Usize)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some p =>
    let i ←
      Array.index_usize (Array.make 3#usize [ 0#usize, 5#usize, 7#usize ]) p
    let b ← relation.values.at.BITS + i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v b
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w
    let i1 ← b + 1#usize
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 i1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w
    let i2 ← relation.values.at.JOINS + p
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 i2
    let v3 := index_mut_back f2
    let w1 := deref_mut_back v3
    ok (cont (iter1, w1))

/-- [glaze_lasting_samples::relation::values::witness]: loop 4:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.witness_loop4
  (iter : core.ops.range.Range Std.Usize)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, w1) => relation.values.witness_loop4.body iter1 w1)
    (iter, w)

/-- [glaze_lasting_samples::relation::values::witness]: loop body 5:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.witness_loop5.body
  (ranges : alloc.vec.Vec relation.values.Range)
  (values : zeroize.Zeroizing (Array Std.I64 11#usize))
  (iter : core.ops.range.Range Std.Usize)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) × Std.U64)
    ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w, off))
  | some g =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 11#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) values
    let i ← Array.index_usize a g
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        relation.values.Range) ranges g
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let (i1, s1) ← relation.values.spell i r s
    let off1 ← lift (off ||| i1)
    let v1 := deref_mut_back1 s1
    let w1 := deref_mut_back v1
    ok (cont (iter1, w1, off1))

/-- [glaze_lasting_samples::relation::values::witness]: loop 5:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.witness_loop5
  (iter : core.ops.range.Range Std.Usize)
  (ranges : alloc.vec.Vec relation.values.Range)
  (w : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (off : Std.U64) (values : zeroize.Zeroizing (Array Std.I64 11#usize)) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    Std.U64)
  := do
  loop
    (fun (iter1, w1, off1) => relation.values.witness_loop5.body ranges values
      iter1 w1 off1)
    (iter, w, off)

/-- [glaze_lasting_samples::relation::values::witness]: loop body 6:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.relation.values.witness_loop6.body
  (a : Array glaze_proof.field.Fp 4#usize)
  (a1 : Array glaze_proof.field.Fp 4#usize) (f : glaze_proof.field.Fp)
  (a2 : Array glaze_proof.field.Fp 4#usize)
  (iter : core.ops.range.Range Std.Usize) (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done off)
  | some j =>
    let f1 ← Array.index_usize a2 j
    let f2 ← Array.index_usize a j
    let f3 ← glaze_proof.field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 f
    let f4 ← glaze_proof.field.Fp.Insts.CoreOpsArithAddFpFp.add f1 f3
    let f5 ← Array.index_usize a1 j
    let f6 ← glaze_proof.field.Fp.Insts.CoreOpsArithSubFpFp.sub f4 f5
    let i ← glaze_proof.field.Fp.to_u64 f6
    let off1 ← lift (off ||| i)
    ok (cont (iter1, off1))

/-- [glaze_lasting_samples::relation::values::witness]: loop 6:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.relation.values.witness_loop6
  (iter : core.ops.range.Range Std.Usize)
  (a : Array glaze_proof.field.Fp 4#usize)
  (a1 : Array glaze_proof.field.Fp 4#usize) (f : glaze_proof.field.Fp)
  (a2 : Array glaze_proof.field.Fp 4#usize) (off : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, off1) => relation.values.witness_loop6.body a a1 f a2 iter1
      off1)
    (iter, off)

/-- [glaze_lasting_samples::relation::values::witness]:
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
def _root_.glaze_lasting_samples.relation.values.witness
  (st : relation.Statement) (split : Array (alloc.vec.Vec Std.I16) 2#usize)
  (kappa : Array Std.I32 128#usize) (pre : glaze_lasting.relation.Pre)
  (r : Std.I64) :
  Result (relation.values.Witness × Std.U64)
  := do
  let ranges ← relation.values.ranges st.numbers
  let i ← relation.values.count st.numbers
  let v ←
    alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone
      moulin_core.field.Fp.ZERO i
  let w ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let i1 ← relation.values.TESTED
  let v1 ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i1
  let x ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) v1
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let s1 ← relation.values.leaf kappa pre s
  let i2 ← Array.index_usize pre.j 0#usize
  let i3 ← Array.index_usize pre.j 1#usize
  let i4 ← lift (i2 ||| i3)
  let i5 ← i4 >>> 5#i32
  let i6 ← lift (UScalar.cast .U64 i5)
  let i7 ← r >>> 15#i32
  let i8 ← lift (IScalar.hcast .U64 i7)
  let off ← lift (i6 ||| i8)
  let i9 ← relation.values.NORM * relation.values.NORM
  let i10 ← st.numbers.b * st.numbers.b
  let i11 ← i10 / st.numbers.tau
  let left ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 3#usize [ i9, i11, 0#i64 ])
  let a := Array.repeat 128#usize 0#i64
  let wide1 ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
  let i12 ← relation.values.DIM + 128#usize
  let v3 := deref_mut_back1 s1
  let w1 := deref_mut_back v3
  let (x1, off1, left1) ←
    relation.values.witness_loop0 { start := 0#usize, «end» := i12 } kappa
      pre.a x off left
  let wide2 ←
    relation.values.witness_loop1 { start := 0#usize, «end» := 128#usize }
      kappa off1 wide1
  let a1 ← relation.values.shell st pre
  let ends ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 3#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) ends
  let i13 ← Array.index_usize a2 2#usize
  let i14 ← lift (core.num.I64.wrapping_sub i13 r)
  let (a3, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 3#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) left1
  let a4 ← Array.update a3 2#usize i14
  let z := deref_mut_back2 a4
  let (w2, x2, left2) ←
    relation.values.witness_loop2 { start := 0#usize, «end» := 6#usize } w1 x1
      z
  let a5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      128#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      wide2
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.I64)) a5 ()
  let z1 ← relation.values.whole s2
  let a6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) z1
  let a7 ← glaze.ring.mul_sparse st.c a6
  let kc ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a7
  let v4 ← alloc.vec.from_elem core.clone.CloneI64 0#i64 relation.values.DIM
  let k ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v4
  let room ← st.numbers.b * st.numbers.b
  let (k1, room1) ←
    relation.values.witness_loop3 { start := 0#usize, «end» := 256#usize } kc k
      room
  let (i15, room2) ← relation.values.root room1
  let (v5, deref_mut_back3) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) k1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v5
      256#usize
  let v6 ← Array.index_usize split 0#usize
  let s3 := alloc.vec.Vec.deref v6
  let v7 := index_mut_back i15
  let k2 := deref_mut_back3 v7
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) k2
  let s4 := alloc.vec.Vec.deref v8
  let first ← relation.values.form s3 s4 pre.a
  let v9 ← Array.index_usize split 1#usize
  let s5 := alloc.vec.Vec.deref v9
  let v10 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) k2
  let s6 := alloc.vec.Vec.deref v10
  let second ← relation.values.form s5 s6 pre.a
  let i16 ← first <<< 4#i32
  let all ← lift (core.num.I64.wrapping_add i16 second)
  let i17 ← 1#i64 <<< 15#i32
  let i18 ← lift (core.num.I64.wrapping_add first i17)
  let na ← i18 >>> 16#i32
  let i19 ← 1#i64 <<< 19#i32
  let i20 ← lift (core.num.I64.wrapping_add all i19)
  let n1 ← i20 >>> 20#i32
  let a8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) ends
  let i21 ← Array.index_usize a8 0#usize
  let f ← relation.values.residue i21
  let f1 ← relation.values.residue r
  let i22 ← lift (room2 &&& 1#i64)
  let f2 ← relation.values.residue i22
  let (v11, deref_mut_back4) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w2
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v11 relation.values.at.TOP
  let v12 := index_mut_back1 f
  let w3 := deref_mut_back4 v12
  let (v13, deref_mut_back5) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w3
  let (_, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v13 relation.values.at.RADIUS
  let v14 := index_mut_back2 f1
  let w4 := deref_mut_back5 v14
  let (v15, deref_mut_back6) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w4
  let (_, index_mut_back3) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v15 relation.values.at.BETA
  let v16 := index_mut_back3 f2
  let w5 := deref_mut_back6 v16
  let w6 ←
    relation.values.witness_loop4 { start := 0#usize, «end» := 3#usize } w5
  let f3 ← relation.values.residue st.numbers.m0
  let f4 ← relation.values.residue n1
  let f5 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
  let f6 ← relation.values.residue st.numbers.m1
  let v17 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w6
  let f7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v17 relation.values.at.RADIUS
  let f8 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f6 f7
  let scaled ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f5 f8
  let i23 ← glaze_proof.field.Fp.to_u64 st.score
  let f9 ← moulin_core.field.Fp.reduce i23
  let v18 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w6
  let f10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v18 relation.values.at.E
  let f11 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f9 f10
  let f12 ← relation.values.residue st.numbers.constant
  let f13 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f11 f12
  let v19 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) w6
  let f14 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.field.Fp) v19 relation.values.at.RADIUS
  let f15 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f14 scaled
  let slack ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f13 f15
  let a9 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) left2
  let i24 ← Array.index_usize a9 0#usize
  let a10 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) left2
  let i25 ← Array.index_usize a10 1#usize
  let a11 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) ends
  let i26 ← Array.index_usize a11 1#usize
  let i27 ← lift (core.num.I64.wrapping_sub r i26)
  let a12 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      3#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) left2
  let i28 ← Array.index_usize a12 2#usize
  let i29 ← room2 >>> 1#i32
  let v20 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) k2
  let i30 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v20
      256#usize
  let i31 ← room2 >>> 1#i32
  let i32 ← lift (core.num.I64.wrapping_sub i30 i31)
  let i33 ← lift (room2 &&& 1#i64)
  let i34 ← lift (core.num.I64.wrapping_sub i32 i33)
  let i35 ← na <<< 16#i32
  let i36 ← lift (core.num.I64.wrapping_sub first i35)
  let i37 ← lift (core.num.I64.wrapping_sub n1 na)
  let i38 ← n1 <<< 20#i32
  let i39 ← lift (core.num.I64.wrapping_sub all i38)
  let i40 ← moulin_core.field.Fp.centred slack
  let values ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 11#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 11#usize [
        i24, i25, i27, i28, i29, i34, na, i36, i37, i39, i40
        ])
  let i41 := alloc.vec.Vec.len ranges
  let (w7, off2) ←
    relation.values.witness_loop5 { start := 0#usize, «end» := i41 } ranges w6
      off1 values
  let off3 ←
    relation.values.witness_loop6 { start := 0#usize, «end» := 4#usize }
      st.lambda st.link pre.e pre.mu off2
  ok ({ values := w7, x := x2 }, off3)

end glaze_lasting_samples
