-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Field
import Rust.MoulinMajorityFull.Funs.Hadamard
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::weights::power]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.power_loop.body
  (out : field.Ext field.Fp 8#usize 7#usize)
  (square : field.Ext field.Fp 8#usize 7#usize) (rest : Std.U64) :
  Result (ControlFlow ((field.Ext field.Fp 8#usize 7#usize) × (field.Ext
    field.Fp 8#usize 7#usize) × Std.U64) (field.Ext field.Fp 8#usize 7#usize))
  := do
  if rest > 0#u64
  then
    let i ← lift (rest &&& 1#u64)
    let out1 ←
      if i = 1#u64
      then
        field.Ext.Insts.CoreOpsArithMulExtExt.mul
          field.Fp.Insts.Moulin_majority_fullFieldScalar out square
      else ok out
    let square1 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar square square
    let rest1 ← rest >>> 1#i32
    ok (cont (out1, square1, rest1))
  else ok (done out)

/-- [moulin_majority_full::packed::weights::power]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.power_loop
  (out : field.Ext field.Fp 8#usize 7#usize)
  (square : field.Ext field.Fp 8#usize 7#usize) (rest : Std.U64) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (out1, square1, rest1) => packed.weights.power_loop.body out1 square1
      rest1)
    (out, square, rest)

/-- [moulin_majority_full::packed::weights::power]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.power
  (x : field.Ext field.Fp 8#usize 7#usize) (e : Std.U64) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let out ←
    field.Ext.of 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar
      field.Fp.ONE
  packed.weights.power_loop out x e

/-- [moulin_majority_full::packed::weights::powers_from]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.powers_from_loop.body
  (x : field.Ext field.Fp 8#usize 7#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (next : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.Ext field.Fp 8#usize 7#usize)) × (field.Ext field.Fp 8#usize
    7#usize)) (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out next
    let next1 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar next x
    ok (cont (iter1, out1, next1))

/-- [moulin_majority_full::packed::weights::powers_from]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.powers_from_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : field.Ext field.Fp 8#usize 7#usize)
  (out : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (next : field.Ext field.Fp 8#usize 7#usize) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, out1, next1) => packed.weights.powers_from_loop.body x iter1
      out1 next1)
    (iter, out, next)

/-- [moulin_majority_full::packed::weights::powers_from]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.powers_from
  (x : field.Ext field.Fp 8#usize 7#usize) (first : Std.U64)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  let out :=
    alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) count
  let next ← packed.weights.power x first
  packed.weights.powers_from_loop { start := 0#usize, «end» := count } x out
    next

/-- [moulin_majority_full::packed::weights::slot_factors]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.slot_factors
  (sigma : field.Ext field.Fp 8#usize 7#usize) (k : Std.Usize) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  packed.weights.powers_from sigma 1#u64 k

/-- [moulin_majority_full::packed::weights::at_slots]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.at_slots_loop0.body
  (points : Slice field.Fp) («at» : field.Fp)
  (iter : core.ops.range.Range Std.Usize) (below : field.Fp)
  (participant1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp × Bool)
    (field.Fp × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (below, participant1))
  | some b =>
    let f ← Slice.index_usize points b
    let b1 ← field.Fp.Insts.CoreCmpPartialEqFp.eq f «at»
    if b1
    then ok (cont (iter1, below, true))
    else
      let f1 ← Slice.index_usize points b
      let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub «at» f1
      let below1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul below f2
      ok (cont (iter1, below1, participant1))

/-- [moulin_majority_full::packed::weights::at_slots]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.at_slots_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice field.Fp)
  («at» : field.Fp) (below : field.Fp) (participant1 : Bool) :
  Result (field.Fp × Bool)
  := do
  loop
    (fun (iter1, below1, participant2) => packed.weights.at_slots_loop0.body
      points «at» iter1 below1 participant2)
    (iter, below, participant1)

/-- [moulin_majority_full::packed::weights::at_slots]: loop body 2:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.at_slots_loop1_loop0.body
  (points : Slice field.Fp) («at» : field.Fp) (slots : Slice field.Fp)
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize) (above : field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fp) field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done above)
  | some b =>
    let f ← Slice.index_usize points b
    let b1 ←
      core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp f
        «at»
    if b1
    then
      let f1 ← Slice.index_usize slots s
      let f2 ← Slice.index_usize points b
      let f3 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f1 f2
      let above1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul above f3
      ok (cont (iter1, above1))
    else ok (cont (iter1, above))

/-- [moulin_majority_full::packed::weights::at_slots]: loop 2:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.at_slots_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (points : Slice field.Fp)
  («at» : field.Fp) (slots : Slice field.Fp) (s : Std.Usize) (above : field.Fp)
  :
  Result field.Fp
  := do
  loop
    (fun (iter1, above1) => packed.weights.at_slots_loop1_loop0.body points
      «at» slots s iter1 above1)
    (iter, above)

/-- [moulin_majority_full::packed::weights::at_slots]: loop body 1:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.at_slots_loop1.body
  (points : Slice field.Fp) («at» : field.Fp) (slots : Slice field.Fp)
  («over» : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let i := Slice.len points
    let above ←
      packed.weights.at_slots_loop1_loop0 { start := 0#usize, «end» := i }
        points «at» slots s «over»
    let out1 ← alloc.vec.Vec.push out above
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::weights::at_slots]: loop 1:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.at_slots_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice field.Fp)
  («at» : field.Fp) (slots : Slice field.Fp) («over» : field.Fp)
  (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => packed.weights.at_slots_loop1.body points «at» slots
      «over» iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::weights::at_slots]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.at_slots
  (points : Slice field.Fp) («at» : field.Fp) (slots : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let i := Slice.len points
  let (below, participant1) ←
    packed.weights.at_slots_loop0 { start := 0#usize, «end» := i } points «at»
      field.Fp.ONE false
  let «over» ← if participant1
             then field.Fp.inv below
             else ok field.Fp.ZERO
  let i1 := Slice.len slots
  let out := alloc.vec.Vec.with_capacity field.Fp i1
  let i2 := Slice.len slots
  packed.weights.at_slots_loop1 { start := 0#usize, «end» := i2 } points «at»
    slots «over» out

/-- [moulin_majority_full::packed::weights::at_zero]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.at_zero
  (points : Slice field.Fp) («at» : field.Fp) : Result field.Fp := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ field.Fp.ZERO ]))
  let v ← packed.weights.at_slots points «at» s
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) v
    0#usize

/-- [moulin_majority_full::packed::weights::mu]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.mu_loop.body
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (weights : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (total : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize)) (field.Ext field.Fp 8#usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some s =>
    let e ← Slice.index_usize factors s
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        weights s
    let e1 ← field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar e f
    let total1 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar total e1
    ok (cont (iter1, total1))

/-- [moulin_majority_full::packed::weights::mu]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.mu_loop
  (iter : core.ops.range.Range Std.Usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (weights : alloc.vec.Vec field.Fp)
  (total : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (iter1, total1) => packed.weights.mu_loop.body factors weights iter1
      total1)
    (iter, total)

/-- [moulin_majority_full::packed::weights::mu]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.mu
  (points : Slice field.Fp) («at» : field.Fp) (slots : Slice field.Fp)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let weights ← packed.weights.at_slots points «at» slots
  let total ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let i := Slice.len factors
  packed.weights.mu_loop { start := 0#usize, «end» := i } factors weights total

/-- [moulin_majority_full::packed::weights::layer]: loop body 1:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.layer_loop0_loop0.body
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (field.Ext
    field.Fp 8#usize 7#usize))) (Slice (field.Ext field.Fp 8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let a ← Slice.index_usize x j
    let i ← j + len
    let b ← Slice.index_usize x i
    let e ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar a b
    let x1 ← Slice.update x j e
    let e1 ←
      field.Ext.Insts.CoreOpsArithSubExtExt.sub
        field.Fp.Insts.Moulin_majority_fullFieldScalar a b
    let i1 ← j + len
    let s ← Slice.update x1 i1 e1
    ok (cont (iter1, s))

/-- [moulin_majority_full::packed::weights::layer]: loop 1:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.layer_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (len : Std.Usize) :
  Result (Slice (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, x1) => packed.weights.layer_loop0_loop0.body len iter1 x1)
    (iter, x)

/-- [moulin_majority_full::packed::weights::layer]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.layer_loop0.body
  (len : Std.Usize) (x : Slice (field.Ext field.Fp 8#usize 7#usize))
  (start : Std.Usize) :
  Result (ControlFlow ((Slice (field.Ext field.Fp 8#usize 7#usize)) ×
    Std.Usize) (Slice (field.Ext field.Fp 8#usize 7#usize)))
  := do
  if start < hadamard.SYLVESTER
  then
    let i ← start + len
    let x1 ← packed.weights.layer_loop0_loop0 { start, «end» := i } x len
    let i1 ← 2#usize * len
    let start1 ← start + i1
    ok (cont (x1, start1))
  else ok (done x)

/-- [moulin_majority_full::packed::weights::layer]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.layer_loop0
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (len : Std.Usize)
  (start : Std.Usize) :
  Result (Slice (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (x1, start1) => packed.weights.layer_loop0.body len x1 start1)
    (x, start)

/-- [moulin_majority_full::packed::weights::layer]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[reducible]
def _root_.moulin_majority_full.packed.weights.layer
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (len : Std.Usize) :
  Result (Slice (field.Ext field.Fp 8#usize 7#usize))
  := do
  packed.weights.layer_loop0 x len 0#usize

/-- [moulin_majority_full::packed::weights::sylvester]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.sylvester_loop.body
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (len : Std.Usize) :
  Result (ControlFlow ((Slice (field.Ext field.Fp 8#usize 7#usize)) ×
    Std.Usize) (Slice (field.Ext field.Fp 8#usize 7#usize)))
  := do
  if len < hadamard.SYLVESTER
  then
    let x1 ← packed.weights.layer x len
    let len1 ← len * 2#usize
    ok (cont (x1, len1))
  else ok (done x)

/-- [moulin_majority_full::packed::weights::sylvester]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.sylvester_loop
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) (len : Std.Usize) :
  Result (Slice (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (x1, len1) => packed.weights.sylvester_loop.body x1 len1)
    (x, len)

/-- [moulin_majority_full::packed::weights::sylvester]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[reducible]
def _root_.moulin_majority_full.packed.weights.sylvester
  (x : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (Slice (field.Ext field.Fp 8#usize 7#usize))
  := do
  packed.weights.sylvester_loop x 1#usize

/-- [moulin_majority_full::packed::weights::turned]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.turned_loop.body
  (step : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : field.Ext field.Fp 8#usize 7#usize)
  (out : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize) × (field.Ext field.Fp 8#usize 7#usize)) (field.Ext
    field.Fp 8#usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c / step
    let i1 ← i % 2#usize
    if i1 = 1#usize
    then
      let f ← Array.index_usize x c
      let f1 ← field.Fp.Insts.CoreOpsArithNegFp.neg f
      let a ← Array.update out c f1
      ok (cont (iter1, x, a))
    else ok (cont (iter1, x, out))

/-- [moulin_majority_full::packed::weights::turned]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.turned_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : field.Ext field.Fp 8#usize 7#usize) (step : Std.Usize)
  (out : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (iter1, x1, out1) => packed.weights.turned_loop.body step iter1 x1
      out1)
    (iter, x, out)

/-- [moulin_majority_full::packed::weights::turned]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[reducible]
def _root_.moulin_majority_full.packed.weights.turned
  (x : field.Ext field.Fp 8#usize 7#usize) (step : Std.Usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  packed.weights.turned_loop { start := 0#usize, «end» := 8#usize } x step x

/-- [moulin_majority_full::packed::weights::inverse]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.inverse
  (x : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let first ← packed.weights.turned x 1#usize
  let even ←
    field.Ext.Insts.CoreOpsArithMulExtExt.mul
      field.Fp.Insts.Moulin_majority_fullFieldScalar x first
  let second ← packed.weights.turned even 2#usize
  let fourth ←
    field.Ext.Insts.CoreOpsArithMulExtExt.mul
      field.Fp.Insts.Moulin_majority_fullFieldScalar even second
  let third ← packed.weights.turned fourth 4#usize
  let e ←
    field.Ext.Insts.CoreOpsArithMulExtExt.mul
      field.Fp.Insts.Moulin_majority_fullFieldScalar fourth third
  let norm ← Array.index_usize e 0#usize
  let e1 ←
    field.Ext.Insts.CoreOpsArithMulExtExt.mul
      field.Fp.Insts.Moulin_majority_fullFieldScalar first second
  let e2 ←
    field.Ext.Insts.CoreOpsArithMulExtExt.mul
      field.Fp.Insts.Moulin_majority_fullFieldScalar e1 third
  let f ← field.Fp.inv norm
  field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar e2 f

/-- [moulin_majority_full::packed::weights::omega]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.omega_loop0.body
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize)) (c : Std.Usize)
  (across : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.Ext field.Fp 8#usize 7#usize))) (alloc.vec.Vec (field.Ext field.Fp
    8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some p =>
    let i ← p % c
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) across i
    let i1 ← p / c
    let e1 ← Slice.index_usize factors i1
    let e2 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e e1
    let held1 ← alloc.vec.Vec.push held e2
    ok (cont (iter1, held1))

/-- [moulin_majority_full::packed::weights::omega]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.omega_loop0
  (iter : core.ops.range.Range Std.Usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize)) (c : Std.Usize)
  (across : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (held : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, held1) => packed.weights.omega_loop0.body factors c across
      iter1 held1)
    (iter, held)

/-- [moulin_majority_full::packed::weights::omega]: loop body 1:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.omega_loop1.body
  («over» : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.Ext field.Fp 8#usize 7#usize))) (alloc.vec.Vec (field.Ext field.Fp
    8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done held)
  | some p =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) held p
    let e1 ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar e «over»
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) held p
    let held1 := index_mut_back e1
    ok (cont (iter1, held1))

/-- [moulin_majority_full::packed::weights::omega]: loop 1:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.omega_loop1
  (iter : core.ops.range.Range Std.Usize)
  (held : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) («over» : field.Fp)
  :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, held1) => packed.weights.omega_loop1.body «over» iter1 held1)
    (iter, held)

/-- [moulin_majority_full::packed::weights::omega]: loop body 2:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.omega_loop2.body
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (weights : alloc.vec.Vec field.Fp) (iter : core.ops.range.Range Std.Usize)
  (by_slot : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.Ext field.Fp 8#usize 7#usize))) (alloc.vec.Vec (field.Ext field.Fp
    8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done by_slot)
  | some s =>
    let e ← Slice.index_usize factors s
    let e1 ← packed.weights.inverse e
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp)
        weights s
    let e2 ←
      field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar e1 f
    let by_slot1 ← alloc.vec.Vec.push by_slot e2
    ok (cont (iter1, by_slot1))

/-- [moulin_majority_full::packed::weights::omega]: loop 2:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.omega_loop2
  (iter : core.ops.range.Range Std.Usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (weights : alloc.vec.Vec field.Fp)
  (by_slot : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, by_slot1) => packed.weights.omega_loop2.body factors weights
      iter1 by_slot1)
    (iter, by_slot)

/-- [moulin_majority_full::packed::weights::omega]: loop body 4:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.omega_loop3_loop0.body
  (c : Std.Usize) (held : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (by_slot : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (total : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize)) (field.Ext field.Fp 8#usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some s =>
    let i1 ← c * s
    let i2 ← i1 + i
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) held i2
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (field.Ext
        field.Fp 8#usize 7#usize)) by_slot s
    let e2 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e e1
    let total1 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar total e2
    ok (cont (iter1, total1))

/-- [moulin_majority_full::packed::weights::omega]: loop 4:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.omega_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (c : Std.Usize)
  (held : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (by_slot : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (i : Std.Usize) (total : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (iter1, total1) => packed.weights.omega_loop3_loop0.body c held
      by_slot i iter1 total1)
    (iter, total)

/-- [moulin_majority_full::packed::weights::omega]: loop body 3:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.omega_loop3.body
  (k : Std.Usize) (c : Std.Usize)
  (held : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (by_slot : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.Ext field.Fp 8#usize 7#usize))) (alloc.vec.Vec (field.Ext field.Fp
    8#usize 7#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let total ←
      field.Ext.zero 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar
    let total1 ←
      packed.weights.omega_loop3_loop0 { start := 0#usize, «end» := k } c held
        by_slot i total
    let out1 ← alloc.vec.Vec.push out total1
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::weights::omega]: loop 3:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.omega_loop3
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (c : Std.Usize)
  (held : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (by_slot : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  (out : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  loop
    (fun (iter1, out1) => packed.weights.omega_loop3.body k c held by_slot
      iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::weights::omega]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.omega
  (r : field.Ext field.Fp 8#usize 7#usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (slots : Slice field.Fp) («at» : field.Fp) :
  Result (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  := do
  let k := Slice.len factors
  let c ← core.num.Usize.div_ceil hadamard.SYLVESTER k
  let across ← packed.weights.powers_from r 0#u64 c
  let i ← c * k
  let held :=
    alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) i
  let i1 ← c * k
  let held1 ←
    packed.weights.omega_loop0 { start := 0#usize, «end» := i1 } factors c
      across held
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut held1)
  let s1 ← packed.weights.sylvester s
  let i2 ← lift (UScalar.hcast .I64 hadamard.SYLVESTER)
  let f ← field.Fp.Insts.Moulin_majority_fullFieldScalar.small i2
  let «over» ← field.Fp.inv f
  let held2 := deref_mut_back s1
  let held3 ←
    packed.weights.omega_loop1
      { start := 0#usize, «end» := hadamard.SYLVESTER } held2 «over»
  let weights ←
    shamir.lagrange field.Fp.Insts.Moulin_majority_fullFieldScalar slots «at»
  let by_slot :=
    alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) k
  let by_slot1 ←
    packed.weights.omega_loop2 { start := 0#usize, «end» := k } factors weights
      by_slot
  let out := alloc.vec.Vec.with_capacity (field.Ext field.Fp 8#usize 7#usize) c
  packed.weights.omega_loop3 { start := 0#usize, «end» := c } k c held3
    by_slot1 out

/-- [moulin_majority_full::packed::weights::by_slots]: loop body 1:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.by_slots_loop0_loop0.body
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (values : Slice field.Fp) (k : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (claim : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize)) (field.Ext field.Fp 8#usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done claim)
  | some s =>
    let e ← Slice.index_usize factors s
    let i ← k * j
    let i1 ← i + s
    let f ← Slice.index_usize values i1
    let e1 ← field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar e f
    let claim1 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar claim e1
    ok (cont (iter1, claim1))

/-- [moulin_majority_full::packed::weights::by_slots]: loop 1:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.by_slots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (values : Slice field.Fp) (k : Std.Usize) (j : Std.Usize)
  (claim : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (iter1, claim1) => packed.weights.by_slots_loop0_loop0.body factors
      values k j iter1 claim1)
    (iter, claim)

/-- [moulin_majority_full::packed::weights::by_slots]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.by_slots_loop0.body
  (r : field.Ext field.Fp 8#usize 7#usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (values : Slice field.Fp) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (total : field.Ext field.Fp 8#usize 7#usize)
  (weight : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize) × (field.Ext field.Fp 8#usize 7#usize)) (field.Ext
    field.Fp 8#usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some j =>
    let claim ←
      field.Ext.zero 8#usize 7#usize
        field.Fp.Insts.Moulin_majority_fullFieldScalar
    let claim1 ←
      packed.weights.by_slots_loop0_loop0 { start := 0#usize, «end» := k }
        factors values k j claim
    let e ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar weight claim1
    let total1 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar total e
    let weight1 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar weight r
    ok (cont (iter1, total1, weight1))

/-- [moulin_majority_full::packed::weights::by_slots]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.by_slots_loop0
  (iter : core.ops.range.Range Std.Usize)
  (r : field.Ext field.Fp 8#usize 7#usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (values : Slice field.Fp) (k : Std.Usize)
  (total : field.Ext field.Fp 8#usize 7#usize)
  (weight : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (iter1, total1, weight1) => packed.weights.by_slots_loop0.body r
      factors values k iter1 total1 weight1)
    (iter, total, weight)

/-- [moulin_majority_full::packed::weights::by_slots]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.by_slots
  (r : field.Ext field.Fp 8#usize 7#usize) (first : Std.U64)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (values : Slice field.Fp) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let k := Slice.len factors
  let claims ←
    if k = 0#usize
    then ok 0#usize
    else let i := Slice.len values
         i / k
  let total ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let weight ← packed.weights.power r first
  packed.weights.by_slots_loop0 { start := 0#usize, «end» := claims } r factors
    values k total weight

/-- [moulin_majority_full::packed::weights::over_slots]: loop body 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.weights.over_slots_loop.body
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (items : Slice (field.Ext field.Fp 8#usize 7#usize))
  (iter : core.ops.range.Range Std.Usize)
  (total : field.Ext field.Fp 8#usize 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext field.Fp
    8#usize 7#usize)) (field.Ext field.Fp 8#usize 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done total)
  | some s =>
    let e ← Slice.index_usize factors s
    let e1 ← Slice.index_usize items s
    let e2 ←
      field.Ext.Insts.CoreOpsArithMulExtExt.mul
        field.Fp.Insts.Moulin_majority_fullFieldScalar e e1
    let total1 ←
      field.Ext.Insts.CoreOpsArithAddExtExt.add
        field.Fp.Insts.Moulin_majority_fullFieldScalar total e2
    ok (cont (iter1, total1))

/-- [moulin_majority_full::packed::weights::over_slots]: loop 0:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.weights.over_slots_loop
  (iter : core.ops.range.Range Std.Usize)
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (items : Slice (field.Ext field.Fp 8#usize 7#usize))
  (total : field.Ext field.Fp 8#usize 7#usize) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  loop
    (fun (iter1, total1) => packed.weights.over_slots_loop.body factors items
      iter1 total1)
    (iter, total)

/-- [moulin_majority_full::packed::weights::over_slots]:
    Source: 'moulin/majority-full/src/packed/weights.rs' -/
def _root_.moulin_majority_full.packed.weights.over_slots
  (factors : Slice (field.Ext field.Fp 8#usize 7#usize))
  (items : Slice (field.Ext field.Fp 8#usize 7#usize)) :
  Result (field.Ext field.Fp 8#usize 7#usize)
  := do
  let total ←
    field.Ext.zero 8#usize 7#usize
      field.Fp.Insts.Moulin_majority_fullFieldScalar
  let i := Slice.len factors
  packed.weights.over_slots_loop { start := 0#usize, «end» := i } factors items
    total

end moulin_majority_full
