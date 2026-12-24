-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.CoreSrcIterAdaptersMap
import Rust.AggregateVerify.Funs.CoreSrcOption
import Rust.AggregateVerify.Funs.OuterEmbed
import Rust.AggregateVerify.Funs.Subfield
import Rust.AggregateVerify.Funs.SystemsPinned
import Rust.AggregateVerify.Funs.TableEval
import Rust.AggregateVerify.Funs.TableRegroup
import Rust.AggregateVerify.Funs.TableTerms
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OuterEmbed
import Rust.AggregateVerify.Types.Subfield
import Rust.AggregateVerify.Types.TableOwn
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::planning]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.planning
  (list : table.terms.Terms 4#usize)
  (lanes : Option (Std.U32 × (table.terms.Terms 4#usize))) :
  Result table.own.Own
  := do
  ok { list, lanes }

/-- [aggregate_verify::table::own::of_type_zero]: loop body 0:
    Source: 'aggregate/verify/src/table/own.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.own.of_type_zero_loop.body
  (i : Std.U32) (i1 : Std.U32) (i2 : Std.U32)
  (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template 4#usize))
  (v2 : alloc.vec.Vec (table.terms.Term 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (place : alloc.vec.Vec (Option Std.U32))
  (templates : alloc.vec.Vec (table.terms.Template 4#usize))
  (terms : alloc.vec.Vec (table.terms.Term 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option Std.U32)) × (alloc.vec.Vec (table.terms.Template 4#usize)) ×
    (alloc.vec.Vec (table.terms.Term 4#usize))) (core.result.Result
    (table.terms.Terms 4#usize) base.Error))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let v3 ←
      alloc.vec.CloneVec.clone table.terms.TypeDims.Insts.CoreCloneClone v
    ok (done (core.result.Result.Ok
      { mu_max := i, m_max := i1, lty := i2, types := v3, templates, terms }))
  | some i3 =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (table.terms.Term 4#usize)) v2 i3
    if t.ty = 0#u32
    then
      let old ← lift (UScalar.cast .Usize t.tpl)
      let i4 := alloc.vec.Vec.len place
      if old >= i4
      then ok (done (core.result.Result.Err base.Error.Encoding))
      else
        let o1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
            Std.U32)) place old
        let (templates1, tpl) ←
          match o1 with
          | none =>
            do
            let i5 := alloc.vec.Vec.len templates
            let next ← lift (UScalar.cast .U32 i5)
            let t1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (table.terms.Template 4#usize)) v1 old
            let t2 ← table.terms.Template.Insts.CoreCloneClone.clone t1
            let templates2 ← alloc.vec.Vec.push templates t2
            ok (templates2, next)
          | some tpl1 => ok (templates, tpl1)
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option Std.U32)) place old
        let terms1 ← alloc.vec.Vec.push terms { t with ty := 0#u32, tpl }
        let place1 := index_mut_back (some tpl)
        ok (cont (iter1, place1, templates1, terms1))
    else ok (cont (iter1, place, templates, terms))

/-- [aggregate_verify::table::own::of_type_zero]: loop 0:
    Source: 'aggregate/verify/src/table/own.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.own.of_type_zero_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32) (i1 : Std.U32)
  (i2 : Std.U32) (v : alloc.vec.Vec table.terms.TypeDims)
  (v1 : alloc.vec.Vec (table.terms.Template 4#usize))
  (v2 : alloc.vec.Vec (table.terms.Term 4#usize))
  (place : alloc.vec.Vec (Option Std.U32))
  (templates : alloc.vec.Vec (table.terms.Template 4#usize))
  (terms : alloc.vec.Vec (table.terms.Term 4#usize)) :
  Result (core.result.Result (table.terms.Terms 4#usize) base.Error)
  := do
  loop
    (fun (iter1, place1, templates1, terms1) =>
      table.own.of_type_zero_loop.body i i1 i2 v v1 v2 iter1 place1 templates1
      terms1)
    (iter, place, templates, terms)

/-- [aggregate_verify::table::own::of_type_zero]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.of_type_zero
  (whole : table.terms.Terms 4#usize) :
  Result (core.result.Result (table.terms.Terms 4#usize) base.Error)
  := do
  let i := alloc.vec.Vec.len whole.templates
  let place ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneU32) none i
  let i1 := alloc.vec.Vec.len whole.terms
  table.own.of_type_zero_loop { start := 0#usize, «end» := i1 } whole.mu_max
    whole.m_max whole.lty whole.types whole.templates whole.terms place
    (alloc.vec.Vec.new (table.terms.Template 4#usize)) (alloc.vec.Vec.new
    (table.terms.Term 4#usize))

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::made]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.made
  (whole : table.terms.Terms 4#usize) (regroup : Bool) :
  Result (core.result.Result table.own.Own base.Error)
  := do
  let r ← table.own.of_type_zero whole
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if regroup
    then
      let r1 ← table.terms.Terms.check_form val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b ← table.regroup.bits val
        let regrouped ←
          if b > 0#u32
          then table.regroup.regrouped val b
          else ok none
        let lanes ←
          match regrouped with
          | none => ok none
          | some t => ok (some (b, t))
        let o ← table.own.Own.planning val lanes
        ok (core.result.Result.Ok o)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          table.own.Own (core.convert.FromSame base.Error) residual
    else let o ← table.own.Own.planning val none
         ok (core.result.Result.Ok o)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      table.own.Own (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::side_by_side]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.side_by_side
  (whole : table.terms.Terms 4#usize) :
  Result (core.result.Result table.own.Own base.Error)
  := do
  table.own.Own.made whole true

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::new]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.new
  (whole : table.terms.Terms 4#usize) :
  Result (core.result.Result table.own.Own base.Error)
  := do
  table.own.Own.made whole false

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::at]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.at
  (self : table.own.Own) (p : Slice subfield.S2) :
  Result (core.result.Result ((table.terms.Terms 4#usize) × (alloc.vec.Vec
    subfield.S2)) base.Error)
  := do
  let i := Slice.len p
  let i1 ← self.list.mu_max + self.list.m_max
  let i2 ← i1 + 2#u32
  let i3 ← i2 + self.list.lty
  let i4 ← lift (UScalar.cast .Usize i3)
  if i != i4
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    match self.lanes with
    | none =>
      let v ← alloc.slice.Slice.to_vec subfield.S2.Insts.CoreCloneClone p
      ok (core.result.Result.Ok (self.list, v))
    | some p1 =>
      let (b, regrouped) := p1
      let v ←
        table.regroup.point subfield.S2.Insts.CoreMarkerCopy self.list b p
      ok (core.result.Result.Ok (regrouped, v))

/-- [aggregate_verify::table::own::lifted::{impl core::ops::function::FnMut<(&'_ aggregate_verify::subfield::S2,), aggregate_verify::field::E<4usize>> for aggregate_verify::table::own::lifted::{closure}}::call_mut]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.lifted.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2E4.call_mut
  (c : table.own.lifted.closure) (tupled_args : subfield.S2) :
  Result ((field.E 4#usize) × table.own.lifted.closure)
  := do
  let e ← outer.embed.iota tupled_args
  ok (e, c)

/-- [aggregate_verify::table::own::lifted::{impl core::ops::function::FnOnce<(&'_ aggregate_verify::subfield::S2,), aggregate_verify::field::E<4usize>> for aggregate_verify::table::own::lifted::{closure}}::call_once]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.lifted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedS2E4.call_once
  (c : table.own.lifted.closure) (s : subfield.S2) :
  Result (field.E 4#usize)
  := do
  let (e, _) ←
    table.own.lifted.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2E4.call_mut
      c s
  ok e

/-- Trait implementation: [aggregate_verify::table::own::lifted::{impl core::ops::function::FnOnce<(&'_ aggregate_verify::subfield::S2,), aggregate_verify::field::E<4usize>> for aggregate_verify::table::own::lifted::{closure}}]
    Source: 'aggregate/verify/src/table/own.rs' -/
@[reducible]
def _root_.aggregate_verify.table.own.lifted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedS2E4 :
  core.ops.function.FnOnce table.own.lifted.closure subfield.S2 (field.E
  4#usize) := {
  call_once :=
    table.own.lifted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedS2E4.call_once
}

/-- Trait implementation: [aggregate_verify::table::own::lifted::{impl core::ops::function::FnMut<(&'_ aggregate_verify::subfield::S2,), aggregate_verify::field::E<4usize>> for aggregate_verify::table::own::lifted::{closure}}]
    Source: 'aggregate/verify/src/table/own.rs' -/
@[reducible]
def _root_.aggregate_verify.table.own.lifted.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2E4 :
  core.ops.function.FnMut table.own.lifted.closure subfield.S2 (field.E
  4#usize) := {
  FnOnceInst :=
    table.own.lifted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedS2E4
  call_mut :=
    table.own.lifted.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2E4.call_mut
}

/-- [aggregate_verify::table::own::lifted]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.lifted
  (p : Slice subfield.S2) : Result (alloc.vec.Vec (field.E 4#usize)) := do
  let i ← core.slice.Slice.iter p
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorSliceIter subfield.S2)
      table.own.lifted.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2E4 i ()
  core.iter.traits.iterator.Iterator.collect.default
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter subfield.S2)
    table.own.lifted.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2E4)
    (core.iter.traits.collect.FromIteratorVec (field.E 4#usize)) m

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::listed]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.listed
  (self : table.own.Own) (p : Slice subfield.S2) (lam : outer.embed.Lam) :
  Result (core.result.Result subfield.S2 base.Error)
  := do
  let r ← table.own.Own.at self p
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p1 =>
    let (list, p2) := p1
    let s := alloc.vec.Vec.deref p2
    let v ← table.own.lifted s
    let s1 := alloc.vec.Vec.deref v
    let r1 ← table.eval.Terms.eval list s1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v1 ← outer.embed.Lam.of lam val
      ok (core.result.Result.Ok v1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        subfield.S2 (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      subfield.S2 (core.convert.FromSame base.Error) residual

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::planned]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.planned
  (self : table.own.Own) (s : Slice subfield.S2) (l : outer.embed.Lam) :
  Result (Option subfield.S2)
  := do
  ok none

/-- [aggregate_verify::table::own::drawn_point]: loop body 0:
    Source: 'aggregate/verify/src/table/own.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.table.own.drawn_point_loop.body
  (words : Slice Std.U64) (free : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (p : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let limbs ←
      if i < free
      then
        do
        let i1 ← 2#usize * i
        let i2 ← Slice.index_usize words i1
        let i3 ← 2#usize * i
        let i4 ← i3 + 1#usize
        let i5 ← Slice.index_usize words i4
        ok (Array.make 2#usize [ i2, i5 ] : Array Std.U64 2#usize)
      else ok (Array.repeat 2#usize 0#u64)
    let p1 ← alloc.vec.Vec.push p limbs
    ok (cont (iter1, p1))

/-- [aggregate_verify::table::own::drawn_point]: loop 0:
    Source: 'aggregate/verify/src/table/own.rs' -/
@[rust_loop]
def _root_.aggregate_verify.table.own.drawn_point_loop
  (iter : core.ops.range.Range Std.Usize) (words : Slice Std.U64)
  (free : Std.Usize) (p : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, p1) => table.own.drawn_point_loop.body words free iter1 p1)
    (iter, p)

/-- [aggregate_verify::table::own::drawn_point]:
    Source: 'aggregate/verify/src/table/own.rs' -/
@[reducible]
def _root_.aggregate_verify.table.own.drawn_point
  (words : Slice Std.U64) (free : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  table.own.drawn_point_loop { start := 0#usize, «end» := n } words free
    (alloc.vec.Vec.new subfield.S2)

/-- [aggregate_verify::table::own::TAG]
    Source: 'aggregate/verify/src/table/own.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.table.own.TAG : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 116#u8, 97#u8, 98#u8, 108#u8, 101#u8, 45#u8, 119#u8, 101#u8,
      105#u8, 103#u8, 104#u8, 116#u8
      ])

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::test]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.test
  (self : table.own.Own) (key : Slice Std.U64)
  (whole : table.terms.Terms 4#usize) :
  Result (Option Unit)
  := do
  let i ← whole.mu_max + whole.m_max
  let i1 ← lift (UScalar.cast .Usize i)
  let free ← i1 + 2#usize
  let i2 ← free + 1#usize
  let i3 ← 2#usize * i2
  let words ← systems.pinned.drawn_words key table.own.TAG i3
  let s := alloc.vec.Vec.deref words
  let i4 ← lift (UScalar.cast .Usize whole.lty)
  let i5 ← free + i4
  let p ← table.own.drawn_point s free i5
  let i6 ← 2#usize * free
  let i7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) words
      i6
  let i8 ← 2#usize * free
  let i9 ← i8 + 1#usize
  let i10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) words
      i9
  let lam ← outer.embed.Lam.new (Array.make 2#usize [ i7, i10 ])
  let s1 := alloc.vec.Vec.deref p
  let v ← table.own.lifted s1
  let s2 := alloc.vec.Vec.deref v
  let r ← table.eval.Terms.eval whole s2
  let o ← core.result.Result.ok r
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let want ← outer.embed.Lam.of lam val
    let s3 := alloc.vec.Vec.deref p
    let r1 ← table.own.Own.listed self s3 lam
    let o1 ← core.result.Result.ok r1
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ←
        core.cmp.PartialEq.ne.trait_default
          subfield.S2.Insts.CoreCmpPartialEqS2 val1 want
      if b
      then ok none
      else
        let s4 := alloc.vec.Vec.deref p
        let o2 ← table.own.Own.planned self s4 lam
        match o2 with
        | none => ok (some ())
        | some v1 =>
          let b1 ←
            core.cmp.PartialEq.ne.trait_default
              subfield.S2.Insts.CoreCmpPartialEqS2 v1 want
          if b1
          then ok none
          else ok (some ())
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Unit residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Unit residual

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value::{impl core::ops::function::FnMut<(&'_ aggregate_verify::subfield::S2,), bool> for aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value::{closure}}::call_mut]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.value.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2Bool.call_mut
  (c : table.own.Own.value.closure) (tupled_args : subfield.S2) :
  Result (Bool × table.own.Own.value.closure)
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default subfield.S2.Insts.CoreCmpPartialEqS2
      tupled_args subfield.S2.ZERO
  ok (b, c)

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value::{impl core::ops::function::FnOnce<(&'_ aggregate_verify::subfield::S2,), bool> for aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value::{closure}}::call_once]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.value.closure.Insts.CoreOpsFunctionFnOnceTupleSharedS2Bool.call_once
  (c : table.own.Own.value.closure) (s : subfield.S2) : Result Bool := do
  let (b, _) ←
    table.own.Own.value.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2Bool.call_mut
      c s
  ok b

/-- Trait implementation: [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value::{impl core::ops::function::FnOnce<(&'_ aggregate_verify::subfield::S2,), bool> for aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value::{closure}}]
    Source: 'aggregate/verify/src/table/own.rs' -/
@[reducible]
def _root_.aggregate_verify.table.own.Own.value.closure.Insts.CoreOpsFunctionFnOnceTupleSharedS2Bool :
  core.ops.function.FnOnce table.own.Own.value.closure subfield.S2 Bool := {
  call_once :=
    table.own.Own.value.closure.Insts.CoreOpsFunctionFnOnceTupleSharedS2Bool.call_once
}

/-- Trait implementation: [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value::{impl core::ops::function::FnMut<(&'_ aggregate_verify::subfield::S2,), bool> for aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value::{closure}}]
    Source: 'aggregate/verify/src/table/own.rs' -/
@[reducible]
def _root_.aggregate_verify.table.own.Own.value.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2Bool :
  core.ops.function.FnMut table.own.Own.value.closure subfield.S2 Bool := {
  FnOnceInst :=
    table.own.Own.value.closure.Insts.CoreOpsFunctionFnOnceTupleSharedS2Bool
  call_mut :=
    table.own.Own.value.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2Bool.call_mut
}

end aggregate_verify
