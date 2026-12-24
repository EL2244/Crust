-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::roots::roots]: loop body 0:
    Source: 'moulin/majority-full/src/packed/roots.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.roots.roots_loop.body
  (squares : Slice field.Fp) («over» : alloc.vec.Vec field.Fp)
  (iter : core.ops.range.Range Std.Usize) (roots : Slice field.Fp)
  (inverses : Slice field.Fp) (first : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice field.Fp) ×
    (Slice field.Fp) × Std.Usize) ((Slice field.Fp) × (Slice field.Fp) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (roots, inverses, first))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) «over»
        i
    let b ← field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ZERO
    if b
    then
      let (_, index_mut_back) ← Slice.index_mut_usize roots i
      let (_, index_mut_back1) ← Slice.index_mut_usize inverses i
      let i1 := Slice.len squares
      if first = i1
      then
        let s := index_mut_back1 field.Fp.ONE
        let s1 := index_mut_back field.Fp.ONE
        ok (cont (iter1, s1, s, i))
      else
        let s := index_mut_back1 field.Fp.ONE
        let s1 := index_mut_back field.Fp.ONE
        ok (cont (iter1, s1, s, first))
    else
      let f1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
          «over» i
      let f2 ← Slice.index_usize squares i
      let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
      let s ← Slice.update roots i f3
      let f4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
          «over» i
      let s1 ← Slice.update inverses i f4
      ok (cont (iter1, s, s1, first))

/-- [moulin_majority_full::packed::roots::roots]: loop 0:
    Source: 'moulin/majority-full/src/packed/roots.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.roots.roots_loop
  (iter : core.ops.range.Range Std.Usize) (squares : Slice field.Fp)
  (roots : Slice field.Fp) (inverses : Slice field.Fp)
  («over» : alloc.vec.Vec field.Fp) (first : Std.Usize) :
  Result ((Slice field.Fp) × (Slice field.Fp) × Std.Usize)
  := do
  loop
    (fun (iter1, roots1, inverses1, first1) => packed.roots.roots_loop.body
      squares «over» iter1 roots1 inverses1 first1)
    (iter, roots, inverses, first)

/-- [moulin_majority_full::packed::roots::roots]:
    Source: 'moulin/majority-full/src/packed/roots.rs' -/
def _root_.moulin_majority_full.packed.roots.roots
  (squares : Slice field.Fp) (roots : Slice field.Fp)
  (inverses : Slice field.Fp) :
  Result ((core.result.Result Unit Std.Usize) × (Slice field.Fp) × (Slice
    field.Fp))
  := do
  let i := Slice.len roots
  let i1 := Slice.len squares
  massert (i = i1)
  let i2 := Slice.len inverses
  let i3 := Slice.len squares
  massert (i2 = i3)
  let «over» ← field.Fp.inverse_roots squares
  let first := Slice.len squares
  let i4 := Slice.len squares
  let (roots1, inverses1, first1) ←
    packed.roots.roots_loop { start := 0#usize, «end» := i4 } squares roots
      inverses «over» first
  let i5 := Slice.len squares
  if first1 < i5
  then ok (core.result.Result.Err first1, roots1, inverses1)
  else ok (core.result.Result.Ok (), roots1, inverses1)

end moulin_majority_full
