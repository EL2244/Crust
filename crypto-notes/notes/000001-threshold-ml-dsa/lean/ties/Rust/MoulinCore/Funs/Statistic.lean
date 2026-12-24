-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.Dist
import Rust.MoulinCore.Funs.Field
import Rust.MoulinCore.Funs.Ntt
import Rust.MoulinCore.Funs.Params
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::statistic::GRAM]
    Source: 'moulin/core/src/statistic.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.statistic.GRAM : Result Std.Usize := dist.COORDINATES + ntt.N

/-- [moulin_core::statistic::MASKED_NOISE]
    Source: 'moulin/core/src/statistic.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.statistic.MASKED_NOISE : Result Std.Usize := do
  let i ← statistic.GRAM
  i + 128#usize

/-- [moulin_core::statistic::WEIGHT]
    Source: 'moulin/core/src/statistic.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.statistic.WEIGHT : Std.I64 := (-12)#i64

/-- [moulin_core::statistic::gram_weight]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.gram_weight
  (cc : Array Std.I64 256#usize) (i : Std.Usize) : Result field.Fp := do
  let i1 ← Array.index_usize cc i
  let i2 ← statistic.WEIGHT * i1
  let i3 ← if i = 0#usize
           then ok 1#i64
           else ok 2#i64
  let i4 ← i2 * i3
  field.Fp.Insts.Moulin_coreFieldScalar.small i4

/-- [moulin_core::statistic::turned]: loop body 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_core.statistic.turned_loop.body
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

/-- [moulin_core::statistic::turned]: loop 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_core.statistic.turned_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp)
  (weight : field.Fp) (slots : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => statistic.turned_loop.body weight slots iter1 out1)
    (iter, out)

/-- [moulin_core::statistic::turned]:
    Source: 'moulin/core/src/statistic.rs' -/
@[reducible]
def _root_.moulin_core.statistic.turned
  (out : alloc.vec.Vec field.Fp) (weight : field.Fp) (slots : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  statistic.turned_loop { start := 0#usize, «end» := ntt.N } out weight slots

/-- [moulin_core::statistic::on_cross]: loop body 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_core.statistic.on_cross_loop.body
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
    let f ← field.Fp.Insts.Moulin_coreFieldScalar.small i1
    let slots1 ← alloc.vec.Vec.push slots f
    ok (cont (iter1, slots1))

/-- [moulin_core::statistic::on_cross]: loop 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_core.statistic.on_cross_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (slots : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, slots1) => statistic.on_cross_loop.body c iter1 slots1)
    (iter, slots)

/-- [moulin_core::statistic::on_cross]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.on_cross
  (c : Array Std.I64 256#usize) : Result (alloc.vec.Vec field.Fp) := do
  let slots := alloc.vec.Vec.with_capacity field.Fp ntt.N
  let factors := alloc.vec.Vec.with_capacity field.Fp ntt.N
  let slots1 ←
    statistic.on_cross_loop { start := 0#usize, «end» := ntt.N } c slots
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut slots1)
  let s1 ← ntt.forward s
  let f ← field.Fp.Insts.Moulin_coreFieldScalar.small statistic.WEIGHT
  let i ← lift (UScalar.hcast .I64 ntt.N)
  let f1 ← field.Fp.Insts.Moulin_coreFieldScalar.small i
  let f2 ← field.Fp.inv f1
  let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f2
  let slots2 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref slots2
  statistic.turned factors f3 s2

/-- [moulin_core::statistic::on_nonce]: loop body 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_core.statistic.on_nonce_loop.body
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

/-- [moulin_core::statistic::on_nonce]: loop 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_core.statistic.on_nonce_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp)
  (on_u : Slice field.Fp) (scale : field.Fp) (d : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => statistic.on_nonce_loop.body on_u scale d iter1 out1)
    (iter, out)

/-- [moulin_core::statistic::on_nonce]:
    Source: 'moulin/core/src/statistic.rs' -/
@[reducible]
def _root_.moulin_core.statistic.on_nonce
  (out : alloc.vec.Vec field.Fp) (on_u : Slice field.Fp) (scale : field.Fp)
  (d : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  statistic.on_nonce_loop { start := 0#usize, «end» := ntt.N } out on_u scale d

/-- [moulin_core::statistic::on_gram]: loop body 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_core.statistic.on_gram_loop.body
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

/-- [moulin_core::statistic::on_gram]: loop 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_core.statistic.on_gram_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp)
  (cc : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => statistic.on_gram_loop.body cc iter1 out1)
    (iter, out)

/-- [moulin_core::statistic::on_gram]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.on_gram
  (out : alloc.vec.Vec field.Fp) (cc : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let i ← ntt.N / 2#usize
  statistic.on_gram_loop { start := 0#usize, «end» := i } out cc

/-- [moulin_core::statistic::factors]: loop body 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_core.statistic.factors_loop.body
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
    let f ← field.Fp.Insts.Moulin_coreFieldScalar.small i
    let i1 ← ntt.N * b
    let i2 ← ntt.N * b
    let i3 ← i2 + ntt.N
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        field.Fp) d { start := i1, «end» := i3 }
    let out1 ← statistic.on_nonce out s f s1
    ok (cont (iter1, out1))

/-- [moulin_core::statistic::factors]: loop 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_core.statistic.factors_loop
  (iter : core.ops.range.Range Std.Usize) (params1 : params.Params)
  (d : Slice field.Fp) (on_u : alloc.vec.Vec field.Fp)
  (out : alloc.vec.Vec field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => statistic.factors_loop.body params1 d on_u iter1
      out1)
    (iter, out)

/-- [moulin_core::statistic::factors]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.factors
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

/-- [moulin_core::statistic::ends]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.ends (j : Std.Usize) : Result (Array Std.U64 2#usize) := do
  let i ← lift (UScalar.cast .U64 j)
  let lo ← i <<< dist.CELL_LOG
  let i1 ← 1#u64 <<< dist.CELL_LOG
  let next ← lo + i1
  let i2 ← field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
  let next1 ←
    if next < i2
    then ok next
    else field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
  let i3 ← next1 - 1#u64
  ok (Array.make 2#usize [ lo, i3 ])

/-- [moulin_core::statistic::admitted]: loop body 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_core.statistic.admitted_loop.body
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
    let f ← field.Fp.Insts.Moulin_coreFieldScalar.small i1
    let f1 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub v f
    let up ← field.Fp.value f1
    let i2 ← Array.index_usize ends 1#usize
    let i3 ← lift (UScalar.hcast .I64 i2)
    let f2 ← field.Fp.Insts.Moulin_coreFieldScalar.small i3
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

/-- [moulin_core::statistic::admitted]: loop 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_core.statistic.admitted_loop
  (iter : core.ops.range.Range Std.Usize) (params1 : params.Params)
  (v : field.Fp) (admitted : Array Bool 120#usize) :
  Result (Array Bool 120#usize)
  := do
  loop
    (fun (iter1, admitted1) => statistic.admitted_loop.body params1 v iter1
      admitted1)
    (iter, admitted)

/-- [moulin_core::statistic::admitted]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.admitted
  (params1 : params.Params) (v : field.Fp) :
  Result (Array Bool 120#usize)
  := do
  let admitted := Array.repeat 120#usize false
  statistic.admitted_loop { start := 0#usize, «end» := dist.CELLS } params1 v
    admitted

/-- [moulin_core::statistic::{impl core::clone::Clone for moulin_core::statistic::Gram}::clone]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.Gram.Insts.CoreCloneClone.clone
  (self : statistic.Gram) : Result statistic.Gram := do
  ok self

/-- Trait implementation: [moulin_core::statistic::{impl core::clone::Clone for moulin_core::statistic::Gram}]
    Source: 'moulin/core/src/statistic.rs' -/
@[reducible]
def _root_.moulin_core.statistic.Gram.Insts.CoreCloneClone : core.clone.Clone statistic.Gram := {
  clone := statistic.Gram.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_core::statistic::{impl core::marker::Copy for moulin_core::statistic::Gram}]
    Source: 'moulin/core/src/statistic.rs' -/
@[reducible]
def _root_.moulin_core.statistic.Gram.Insts.CoreMarkerCopy : core.marker.Copy statistic.Gram := {
  cloneInst := statistic.Gram.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_core::statistic::{impl core::marker::StructuralPartialEq for moulin_core::statistic::Gram}]
    Source: 'moulin/core/src/statistic.rs' -/
@[reducible]
def _root_.moulin_core.statistic.Gram.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq statistic.Gram := {
}

/-- [moulin_core::statistic::{impl core::cmp::PartialEq<moulin_core::statistic::Gram> for moulin_core::statistic::Gram}::eq]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.Gram.Insts.CoreCmpPartialEqGram.eq
  (self : statistic.Gram) (other : statistic.Gram) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [moulin_core::statistic::{impl core::cmp::PartialEq<moulin_core::statistic::Gram> for moulin_core::statistic::Gram}]
    Source: 'moulin/core/src/statistic.rs' -/
@[reducible]
impl_def statistic.Gram.Insts.CoreCmpPartialEqGram : core.cmp.PartialEq
  statistic.Gram statistic.Gram := {
  eq := statistic.Gram.Insts.CoreCmpPartialEqGram.eq
  ne := core.cmp.PartialEq.ne.trait_default
    statistic.Gram.Insts.CoreCmpPartialEqGram
}

/-- [moulin_core::statistic::{impl core::cmp::Eq for moulin_core::statistic::Gram}::assert_fields_are_eq]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.Gram.Insts.CoreCmpEq.assert_fields_are_eq
  (self : statistic.Gram) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::statistic::{impl core::cmp::Eq for moulin_core::statistic::Gram}]
    Source: 'moulin/core/src/statistic.rs' -/
@[reducible]
def _root_.moulin_core.statistic.Gram.Insts.CoreCmpEq : core.cmp.Eq statistic.Gram := {
  partialEqInst := statistic.Gram.Insts.CoreCmpPartialEqGram
  assert_fields_are_eq := statistic.Gram.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_core::statistic::{moulin_core::statistic::Gram}::weights]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.Gram.weights
  (self : statistic.Gram) (params1 : params.Params) :
  Result (Array Std.I64 2#usize)
  := do
  let first ← Array.index_usize params1.scales 0#usize
  let second ← Array.index_usize params1.scales 1#usize
  let i ← lift (IScalar.hcast .U64 second)
  let i1 ← lift (IScalar.hcast .U64 first)
  let i2 ← i / i1
  let ratio ← lift (UScalar.hcast .I64 i2)
  match self with
  | statistic.Gram.Scaled =>
    let i3 ← first * first
    let i4 ← second * second
    ok (Array.make 2#usize [ i3, i4 ])
  | statistic.Gram.ScaleFree =>
    let i3 ← ratio * ratio
    ok (Array.make 2#usize [ 1#i64, i3 ])

/-- [moulin_core::statistic::{moulin_core::statistic::Gram}::to_scaled]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.Gram.to_scaled
  (self : statistic.Gram) (params1 : params.Params) : Result field.Fp := do
  match self with
  | statistic.Gram.Scaled => ok field.Fp.ONE
  | statistic.Gram.ScaleFree =>
    let i ← Array.index_usize params1.scales 0#usize
    let i1 ← Array.index_usize params1.scales 0#usize
    let i2 ← i * i1
    field.Fp.Insts.Moulin_coreFieldScalar.small i2

/-- [moulin_core::statistic::{moulin_core::statistic::Gram}::to_scale_free]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.Gram.to_scale_free
  (self : statistic.Gram) (params1 : params.Params) : Result field.Fp := do
  match self with
  | statistic.Gram.Scaled =>
    let i ← Array.index_usize params1.scales 0#usize
    let i1 ← Array.index_usize params1.scales 0#usize
    let i2 ← i * i1
    let f ← field.Fp.Insts.Moulin_coreFieldScalar.small i2
    field.Fp.inv f
  | statistic.Gram.ScaleFree => ok field.Fp.ONE

/-- [moulin_core::statistic::factors_on]: loop body 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop_body]
def _root_.moulin_core.statistic.factors_on_loop.body
  (scale : field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fp)) (alloc.vec.Vec field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fp) out
        i
    let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f scale
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fp)
        out i
    let out1 := index_mut_back f1
    ok (cont (iter1, out1))

/-- [moulin_core::statistic::factors_on]: loop 0:
    Source: 'moulin/core/src/statistic.rs' -/
@[rust_loop]
def _root_.moulin_core.statistic.factors_on_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fp)
  (scale : field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (iter1, out1) => statistic.factors_on_loop.body scale iter1 out1)
    (iter, out)

/-- [moulin_core::statistic::factors_on]:
    Source: 'moulin/core/src/statistic.rs' -/
def _root_.moulin_core.statistic.factors_on
  (gram : statistic.Gram) (params1 : params.Params)
  (c : Array Std.I64 256#usize) (cc : Array Std.I64 256#usize)
  (d : Slice field.Fp) :
  Result (alloc.vec.Vec field.Fp)
  := do
  let out ← statistic.factors params1 c cc d
  let scale ← statistic.Gram.to_scaled gram params1
  let i ← statistic.GRAM
  let i1 ← statistic.MASKED_NOISE
  statistic.factors_on_loop { start := i, «end» := i1 } out scale

end moulin_core
