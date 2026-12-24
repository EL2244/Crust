-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Dist
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Ntt
import Rust.MoulinMajorityFull.Funs.Params
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::statistic::ends]:
    Source: 'moulin/majority-full/src/statistic.rs' -/
def _root_.moulin_majority_full.statistic.ends (j : Std.Usize) : Result (Array Std.U64 2#usize) := do
  let i ← lift (UScalar.cast .U64 j)
  let lo ← i <<< dist.CELL_LOG
  let i1 ← 1#u64 <<< dist.CELL_LOG
  let next ← lo + i1
  let i2 ← field.Fp.Insts.Moulin_majority_fullFieldScalar.MODULUS
  let next1 ←
    if next < i2
    then ok next
    else field.Fp.Insts.Moulin_majority_fullFieldScalar.MODULUS
  let i3 ← next1 - 1#u64
  ok (Array.make 2#usize [ lo, i3 ])

/-- [moulin_majority_full::statistic::admitted]: loop body 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.statistic.admitted_loop.body
  (params1 : params.Params) (v : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (admitted : Array Bool 120#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool
    120#usize)) (Array Bool 120#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done admitted)
  | some j =>
    let ends ← statistic.ends j
    let i ← Array.index_usize ends 0#usize
    let i1 ← lift (UScalar.hcast .I64 i)
    let f ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i1
    let f1 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub v f
    let up ← field.Fp.value f1
    let i2 ← Array.index_usize ends 1#usize
    let i3 ← lift (UScalar.hcast .I64 i2)
    let f2 ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i3
    let f3 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub v f2
    let down ← field.Fp.value f3
    let i4 ← Array.index_usize params1.window 0#usize
    let (iter2, b) ←
      if i4 <= down
      then
        do
        let b1 : Bool ←
          if down <= up
          then
            do
            let i5 ← Array.index_usize params1.window 1#usize
            ok (up < i5)
          else ok false
        ok (iter1, b1)
      else ok (iter1, false)
    let a ← Array.update admitted j b
    ok (cont (iter2, a))

/-- [moulin_majority_full::statistic::admitted]: loop 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.statistic.admitted_loop
  (iter : core.ops.range.Range Std.Usize) (params1 : params.Params)
  (v : field.Fp) (admitted : Array Bool 120#usize) :
  Result (Array Bool 120#usize)
  := do
  loop
    (fun (iter1, admitted1) => statistic.admitted_loop.body params1 v iter1
      admitted1)
    (iter, admitted)

/-- [moulin_majority_full::statistic::admitted]:
    Source: 'moulin/majority-full/src/statistic.rs' -/
def _root_.moulin_majority_full.statistic.admitted
  (params1 : params.Params) (v : field.Fp) :
  Result (Array Bool 120#usize)
  := do
  let admitted := Array.repeat 120#usize false
  statistic.admitted_loop { start := 0#usize, «end» := dist.CELLS } params1 v
    admitted

/-- [moulin_majority_full::statistic::WEIGHT]
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.statistic.WEIGHT : Std.I64 := (-12)#i64

/-- [moulin_majority_full::statistic::gram_weight]:
    Source: 'moulin/majority-full/src/statistic.rs' -/
def _root_.moulin_majority_full.statistic.gram_weight
  (cc : Array Std.I64 256#usize) (i : Std.Usize) : Result field.Fp := do
  let i1 ← Array.index_usize cc i
  let i2 ← statistic.WEIGHT * i1
  let i3 ← if i = 0#usize
           then ok 1#i64
           else ok 2#i64
  let i4 ← i2 * i3
  field.Fp.Insts.Moulin_majority_fullFieldScalar.small i4

/-- [moulin_majority_full::statistic::on_gram]: loop body 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.statistic.on_gram_loop.body
  (cc : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← statistic.gram_weight cc i
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [moulin_majority_full::statistic::on_gram]: loop 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.statistic.on_gram_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp)
  (cc : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => statistic.on_gram_loop.body cc iter1 out1)
    (iter, out)

/-- [moulin_majority_full::statistic::on_gram]:
    Source: 'moulin/majority-full/src/statistic.rs' -/
def _root_.moulin_majority_full.statistic.on_gram
  (out : alloc.vec.Vec field.Fp) (cc : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let i ← ntt.N / 2#usize
  statistic.on_gram_loop { start := 0#usize, «end» := i } out cc

/-- [moulin_majority_full::statistic::on_nonce]: loop body 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.statistic.on_nonce_loop.body
  (on_u : Slice field.Fp) (scale : field.Fp) (d : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let f ← Slice.index_usize on_u k
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f scale
    let i ← ntt.N - 1#usize
    let i1 ← i - k
    let f2 ← Slice.index_usize d i1
    let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let out1 ← alloc.vec.Vec.push out f3
    ok (cont (iter1, out1))

/-- [moulin_majority_full::statistic::on_nonce]: loop 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.statistic.on_nonce_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp)
  (on_u : Slice field.Fp) (scale : field.Fp) (d : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => statistic.on_nonce_loop.body on_u scale d iter1 out1)
    (iter, out)

/-- [moulin_majority_full::statistic::on_nonce]:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[reducible]
def _root_.moulin_majority_full.statistic.on_nonce
  (out : alloc.vec.Vec field.Fp) (on_u : Slice field.Fp) (scale : field.Fp)
  (d : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  statistic.on_nonce_loop { start := 0#usize, «end» := ntt.N } out on_u scale d

/-- [moulin_majority_full::statistic::turned]: loop body 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.statistic.turned_loop.body
  (weight : field.Fp) (slots : Slice field.Fp)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← ntt.N - 1#usize
    let i1 ← i - k
    let f ← Slice.index_usize slots i1
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul weight f
    let out1 ← alloc.vec.Vec.push out f1
    ok (cont (iter1, out1))

/-- [moulin_majority_full::statistic::turned]: loop 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.statistic.turned_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp)
  (weight : field.Fp) (slots : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => statistic.turned_loop.body weight slots iter1 out1)
    (iter, out)

/-- [moulin_majority_full::statistic::turned]:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[reducible]
def _root_.moulin_majority_full.statistic.turned
  (out : alloc.vec.Vec field.Fp) (weight : field.Fp) (slots : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  statistic.turned_loop { start := 0#usize, «end» := ntt.N } out weight slots

/-- [moulin_majority_full::statistic::on_cross]: loop body 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.statistic.on_cross_loop.body
  (c : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (slots : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done slots)
  | some i =>
    let i1 ← Array.index_usize c i
    let f ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i1
    let slots1 ← alloc.vec.Vec.push slots f
    ok (cont (iter1, slots1))

/-- [moulin_majority_full::statistic::on_cross]: loop 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.statistic.on_cross_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (slots : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, slots1) => statistic.on_cross_loop.body c iter1 slots1)
    (iter, slots)

/-- [moulin_majority_full::statistic::on_cross]:
    Source: 'moulin/majority-full/src/statistic.rs' -/
def _root_.moulin_majority_full.statistic.on_cross
  (c : Array Std.I64 256#usize) : Result (alloc.vec.Vec field.Fp) := do
  let slots := alloc.vec.Vec.with_capacity field.Fp ntt.N
  let factors := alloc.vec.Vec.with_capacity field.Fp ntt.N
  let slots1 ←
    statistic.on_cross_loop { start := 0#usize, «end» := ntt.N } c slots
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut slots1)
  let s1 ← ntt.forward s
  let f ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small statistic.WEIGHT
  let i ← lift (UScalar.hcast .I64 ntt.N)
  let f1 ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i
  let f2 ← field.Fp.inv f1
  let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2
  let slots2 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref slots2
  statistic.turned factors f3 s2

/-- [moulin_majority_full::statistic::GRAM]
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.statistic.GRAM : Result Std.Usize := dist.COORDINATES + ntt.N

/-- [moulin_majority_full::statistic::MASKED_NOISE]
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.statistic.MASKED_NOISE : Result Std.Usize := do
  let i ← statistic.GRAM
  i + 128#usize

/-- [moulin_majority_full::statistic::factors]: loop body 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.statistic.factors_loop.body
  (params1 : params.Params) (d : Slice field.Fp)
  (on_u : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let s := alloc.vec.Vec.deref on_u
    let i ← params.Params.scale params1 b
    let f ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i
    let i1 ← ntt.N * b
    let i2 ← ntt.N * b
    let i3 ← i2 + ntt.N
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) d { start := i1, «end» := i3 }
    let out1 ← statistic.on_nonce out s f s1
    ok (cont (iter1, out1))

/-- [moulin_majority_full::statistic::factors]: loop 0:
    Source: 'moulin/majority-full/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.statistic.factors_loop
  (iter : core.ops.range.Range Std.Usize) (params1 : params.Params)
  (d : Slice field.Fp) (on_u : alloc.vec.Vec field.Fp)
  (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => statistic.factors_loop.body params1 d on_u iter1
      out1)
    (iter, out)

/-- [moulin_majority_full::statistic::factors]:
    Source: 'moulin/majority-full/src/statistic.rs' -/
def _root_.moulin_majority_full.statistic.factors
  (params1 : params.Params) (c : Array Std.I64 256#usize)
  (cc : Array Std.I64 256#usize) (d : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let i := Slice.len d
  massert (i = dist.COORDINATES)
  let on_u ← statistic.on_cross c
  let i1 ← statistic.MASKED_NOISE
  let i2 ← i1 + 1#usize
  let out := alloc.vec.Vec.with_capacity field.Fp i2
  let out1 ←
    statistic.factors_loop { start := 0#usize, «end» := params.POLYNOMIALS }
      params1 d on_u out
  let s := alloc.vec.Vec.deref on_u
  let out2 ←
    alloc.vec.Vec.extend_from_slice field.Fp.Insts.CoreCloneClone out1 s
  let out3 ← statistic.on_gram out2 cc
  alloc.vec.Vec.push out3 field.Fp.ONE

end moulin_majority_full
