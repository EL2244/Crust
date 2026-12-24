-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
import Rust.SeedEngineAccount.Funs.FirmAccount
import Rust.SeedEngineAccount.Funs.FirmAccountForms
import Rust.SeedEngineAccount.Funs.FirmMirror
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.SliceDefault
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::account::record::{impl core::clone::Clone for seed_engine::firm::account::record::Record}::clone]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.Insts.CoreCloneClone.clone
  (self : firm.account.record.Record) : Result firm.account.record.Record := do
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize
      core.clone.CloneU8) self.views
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.opened
  ok { views := v, opened := v1 }

/-- Trait implementation: [seed_engine::firm::account::record::{impl core::clone::Clone for seed_engine::firm::account::record::Record}]
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.record.Record.Insts.CoreCloneClone : core.clone.Clone
  firm.account.record.Record := {
  clone := firm.account.record.Record.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::account::record::{impl core::marker::StructuralPartialEq for seed_engine::firm::account::record::Record}]
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.record.Record.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.account.record.Record := {
}

/-- [seed_engine::firm::account::record::{impl core::cmp::PartialEq<seed_engine::firm::account::record::Record> for seed_engine::firm::account::record::Record}::eq]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.Insts.CoreCmpPartialEqRecord.eq
  (self : firm.account.record.Record) (other : firm.account.record.Record) :
  Result Bool
  := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq (Array.Insts.CoreCmpPartialEqArray
      64#usize core.cmp.PartialEqU8) self.views other.views
  if b
  then
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.opened
      other.opened
  else ok false

/-- Trait implementation: [seed_engine::firm::account::record::{impl core::cmp::PartialEq<seed_engine::firm::account::record::Record> for seed_engine::firm::account::record::Record}]
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[reducible]
impl_def firm.account.record.Record.Insts.CoreCmpPartialEqRecord :
  core.cmp.PartialEq firm.account.record.Record firm.account.record.Record := {
  eq := firm.account.record.Record.Insts.CoreCmpPartialEqRecord.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.account.record.Record.Insts.CoreCmpPartialEqRecord
}

/-- [seed_engine::firm::account::record::{impl core::cmp::Eq for seed_engine::firm::account::record::Record}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.account.record.Record) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::account::record::{impl core::cmp::Eq for seed_engine::firm::account::record::Record}]
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.record.Record.Insts.CoreCmpEq : core.cmp.Eq
  firm.account.record.Record := {
  partialEqInst := firm.account.record.Record.Insts.CoreCmpPartialEqRecord
  assert_fields_are_eq :=
    firm.account.record.Record.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::account::record::opens_of]: loop body 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.record.opens_of_loop.body
  (plan : program.Plan) (lasts : Slice program.firm.Last) (c : Std.Usize)
  (done1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × program.Place)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × program.Place))) (alloc.vec.Vec (Std.Usize × program.Place)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize lasts i
    let i1 ← program.Plan.round plan l.place
    if i1 <= done1
    then let out1 ← alloc.vec.Vec.push out (c, l.place)
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::firm::account::record::opens_of]: loop 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.record.opens_of_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (lasts : Slice program.firm.Last) (c : Std.Usize) (done1 : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × program.Place)) :
  Result (alloc.vec.Vec (Std.Usize × program.Place))
  := do
  loop
    (fun (iter1, out1) => firm.account.record.opens_of_loop.body plan lasts c
      done1 iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::record::opens_of]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.opens_of
  (plan : program.Plan) (lasts : Slice program.firm.Last) (c : Std.Usize)
  (done1 : Std.Usize) (out : alloc.vec.Vec (Std.Usize × program.Place)) :
  Result (alloc.vec.Vec (Std.Usize × program.Place))
  := do
  let i := Slice.len lasts
  firm.account.record.opens_of_loop { start := 0#usize, «end» := i } plan lasts
    c done1 out

/-- [seed_engine::firm::account::record::opens_in]: loop body 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.record.opens_in_loop.body
  (plan : program.Plan) (tests : Slice program.firm.Test) (c : Std.Usize)
  (done1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × program.Place)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × program.Place))) (alloc.vec.Vec (Std.Usize × program.Place)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let t1 ← Slice.index_usize tests t
    let s := alloc.vec.Vec.deref t1.lasts
    let out1 ← firm.account.record.opens_of plan s c done1 out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::record::opens_in]: loop 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.record.opens_in_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (tests : Slice program.firm.Test) (c : Std.Usize) (done1 : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × program.Place)) :
  Result (alloc.vec.Vec (Std.Usize × program.Place))
  := do
  loop
    (fun (iter1, out1) => firm.account.record.opens_in_loop.body plan tests c
      done1 iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::record::opens_in]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.opens_in
  (plan : program.Plan) (tests : Slice program.firm.Test) (c : Std.Usize)
  (done1 : Std.Usize) (out : alloc.vec.Vec (Std.Usize × program.Place)) :
  Result (alloc.vec.Vec (Std.Usize × program.Place))
  := do
  let i := Slice.len tests
  firm.account.record.opens_in_loop { start := 0#usize, «end» := i } plan tests
    c done1 out

/-- [seed_engine::firm::account::record::opens]: loop body 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.record.opens_loop.body
  (plan : program.Plan) (done1 : Std.Usize) (all : Slice program.firm.Tallied)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × program.Place)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × program.Place))) (alloc.vec.Vec (Std.Usize × program.Place)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let t ← Slice.index_usize all c
    let s := alloc.vec.Vec.deref t.tests
    let out1 ← firm.account.record.opens_in plan s c done1 out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::record::opens]: loop 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.record.opens_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (done1 : Std.Usize) (all : Slice program.firm.Tallied)
  (out : alloc.vec.Vec (Std.Usize × program.Place)) :
  Result (alloc.vec.Vec (Std.Usize × program.Place))
  := do
  loop
    (fun (iter1, out1) => firm.account.record.opens_loop.body plan done1 all
      iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::record::opens]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.opens
  (plan : program.Plan) (done1 : Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × program.Place))
  := do
  let all ← program.firm.Plan.tallies plan
  let i := Slice.len all
  firm.account.record.opens_loop { start := 0#usize, «end» := i } plan done1
    all (alloc.vec.Vec.new (Std.Usize × program.Place))

/-- [seed_engine::firm::account::record::put_reply]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.put_reply
  (out : alloc.vec.Vec Std.U8) (step : program.Step)
  (publics : Slice store.Data) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match step.public with
  | none => ok out
  | some p =>
    let d ← Slice.index_usize publics p
    firm.account.forms.put out step.ring d

/-- [seed_engine::firm::account::record::put_replies]: loop body 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.record.put_replies_loop.body
  (plan : program.Plan) (all : Slice (Std.Usize × program.Place))
  (publics : Slice store.Data) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, p) ← Slice.index_usize all i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps p
    let out1 ← firm.account.record.put_reply out s publics
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::record::put_replies]: loop 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.record.put_replies_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (all : Slice (Std.Usize × program.Place)) (publics : Slice store.Data)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.account.record.put_replies_loop.body plan all
      publics iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::record::put_replies]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.put_replies
  (plan : program.Plan) (all : Slice (Std.Usize × program.Place))
  (publics : Slice store.Data) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len all
  firm.account.record.put_replies_loop { start := 0#usize, «end» := i } plan
    all publics (alloc.vec.Vec.new Std.U8)

/-- [seed_engine::firm::account::record::element]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.element
  (ring : program.Ring) (b : Slice Std.U8) («at» : Std.Usize) :
  Result (core.result.Result store.Data Abort)
  := do
  let i := Slice.len b
  let i1 ← program.Ring.bytes ring 1#usize
  let i2 ← «at» + i1
  if i < i2
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i3 ← program.Ring.bytes ring 1#usize
    let i4 ← «at» + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «at», «end» := i4 }
    store.Data.decode ring 1#usize s

/-- [seed_engine::firm::account::record::replied]: loop body 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.record.replied_loop.body
  (plan : program.Plan) (all : Slice (Std.Usize × program.Place))
  (b : Slice Std.U8) (check1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data) × Std.Usize) (core.result.Result ((alloc.vec.Vec store.Data) ×
    Std.Usize) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (out, «at»)))
  | some i =>
    let (c, p) ← Slice.index_usize all i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps p
    let r ← firm.account.record.element s.ring b «at»
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← if c = check1
                 then alloc.vec.Vec.push out val
                 else ok out
      let i1 ← program.Ring.bytes s.ring 1#usize
      let at1 ← «at» + i1
      ok (cont (iter1, out1, at1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec store.Data) × Std.Usize) (core.convert.FromSame
          Abort) residual
      ok (done r1)

/-- [seed_engine::firm::account::record::replied]: loop 0:
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.record.replied_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (all : Slice (Std.Usize × program.Place)) (b : Slice Std.U8)
  (check1 : Std.Usize) (out : alloc.vec.Vec store.Data) («at» : Std.Usize) :
  Result (core.result.Result ((alloc.vec.Vec store.Data) × Std.Usize) Abort)
  := do
  loop
    (fun (iter1, out1, at1) => firm.account.record.replied_loop.body plan all b
      check1 iter1 out1 at1)
    (iter, out, «at»)

/-- [seed_engine::firm::account::record::replied]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.replied
  (plan : program.Plan) (all : Slice (Std.Usize × program.Place))
  (b : Slice Std.U8) (check1 : Std.Usize) :
  Result (core.result.Result ((alloc.vec.Vec store.Data) × Std.Usize) Abort)
  := do
  let i := Slice.len all
  firm.account.record.replied_loop { start := 0#usize, «end» := i } plan all b
    check1 (alloc.vec.Vec.new store.Data) 0#usize

/-- [seed_engine::firm::account::record::{seed_engine::firm::account::record::Record}::of]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.of
  (plan : program.Plan) (views : Slice (Array Std.U8 64#usize))
  (publics : Slice store.Data) (done1 : Std.Usize) :
  Result (core.result.Result firm.account.record.Record Abort)
  := do
  let i := Slice.len views
  if done1 >= i
  then ok (core.result.Result.Err Abort.Order)
  else
    let v ← firm.account.record.opens plan done1
    let s := alloc.vec.Vec.deref v
    let opened ← firm.account.record.put_replies plan s publics
    let i1 := alloc.vec.Vec.len opened
    if i1 > 65535#usize
    then ok (core.result.Result.Err Abort.Order)
    else
      let i2 ← done1 + 1#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8
          64#usize)) views { «end» := i2 }
      let v1 ←
        alloc.slice.Slice.to_vec (core.clone.CloneArray 64#usize
          core.clone.CloneU8) s1
      ok (core.result.Result.Ok { views := v1, opened })

/-- [seed_engine::firm::account::record::{seed_engine::firm::account::record::Record}::of_run]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.of_run
  (run1 : run.Run) (done1 : Std.Usize) :
  Result (core.result.Result firm.account.record.Record Abort)
  := do
  let s ← run.firm.Run.views run1
  let s1 := alloc.vec.Vec.deref run1.store.publics
  firm.account.record.Record.of run1.plan s s1 done1

/-- [seed_engine::firm::account::record::{seed_engine::firm::account::record::Record}::of_relay]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.of_relay
  (relay1 : relay.Relay) (done1 : Std.Usize) :
  Result (core.result.Result firm.account.record.Record Abort)
  := do
  let p ← relay.Relay.impl.plan relay1
  let s ← relay.firm.Relay.views relay1
  let s1 ← relay.Relay.impl.publics relay1
  firm.account.record.Record.of p s s1 done1

/-- [seed_engine::firm::account::record::{seed_engine::firm::account::record::Record}::done]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.done
  (self : firm.account.record.Record) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.views
  i - 1#usize

/-- [seed_engine::firm::account::record::{seed_engine::firm::account::record::Record}::encode]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.encode
  (self : firm.account.record.Record) : Result (alloc.vec.Vec Std.U8) := do
  let i := alloc.vec.Vec.len self.views
  let i1 ← lift (UScalar.cast .U16 i)
  let a ← lift (core.num.U16.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i2 := alloc.vec.Vec.len self.opened
  let i3 ← lift (UScalar.cast .U16 i2)
  let a1 ← lift (core.num.U16.to_le_bytes i3)
  let s1 ← lift (Array.to_slice a1)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 := alloc.vec.Vec.deref self.views
  let s3 ← core.slice.SliceArray.as_flattened s2
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s3
  let s4 := alloc.vec.Vec.deref self.opened
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s4

/-- [seed_engine::firm::account::record::{seed_engine::firm::account::record::Record}::decode]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.decode
  (b : Slice Std.U8) :
  Result (core.result.Result (firm.account.record.Record × Std.Usize) Abort)
  := do
  let i := Slice.len b
  if i < 4#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← Slice.index_usize b 0#usize
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← Slice.index_usize b 1#usize
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← 256#usize * i4
    let count ← i2 + i5
    let i6 ← Slice.index_usize b 2#usize
    let i7 ← lift (UScalar.cast .Usize i6)
    let i8 ← Slice.index_usize b 3#usize
    let i9 ← lift (UScalar.cast .Usize i8)
    let i10 ← 256#usize * i9
    let len ← i7 + i10
    let i11 ← 64#usize * count
    let i12 ← 4#usize + i11
    let «end» ← i12 + len
    if count = 0#usize
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i13 ← firm.account.MOST_VIEWS
      if count > i13
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i14 := Slice.len b
        if i14 < «end»
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let a := Array.repeat 64#usize 0#u8
          let views ←
            alloc.vec.from_elem (core.clone.CloneArray 64#usize
              core.clone.CloneU8) a count
          let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut views)
          let (s1, as_flattened_mut_back) ←
            core.slice.SliceArray.as_flattened_mut s
          let i15 ← «end» - len
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 4#usize, «end» := i15 }
          let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
          let s4 := as_flattened_mut_back s3
          let views1 := deref_mut_back s4
          let i16 ← «end» - len
          let s5 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := i16, «end» }
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
          ok (core.result.Result.Ok ({ views := views1, opened := v }, «end»))

/-- [seed_engine::firm::account::record::{seed_engine::firm::account::record::Record}::replies]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Record.replies
  (self : firm.account.record.Record) (plan : program.Plan)
  (check1 : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  let i ← firm.account.record.Record.done self
  let v ← firm.account.record.opens plan i
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref self.opened
  let r ← firm.account.record.replied plan s s1 check1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (out, «at») := val
    let i1 := alloc.vec.Vec.len self.opened
    if «at» = i1
    then ok (core.result.Result.Ok out)
    else ok (core.result.Result.Err Abort.Malformed)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec store.Data) (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::firm::account::record::Unread}::shadow]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent.shadow
  (self : firm.account.record.Unread) (i : Std.Usize) :
  Result (core.result.Result (firm.mirror.Mirror × firm.account.record.Record)
    Abort)
  := do
  ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::firm::account::record::Unread}::message]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent.message
  (self : firm.account.record.Unread) (i : Std.Usize) (i1 : Std.Usize) :
  Result (Slice Std.U8)
  := do
  Shared0Slice.Insts.CoreDefaultDefault.default Std.U8

/-- [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::firm::account::record::Unread}::closed]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent.closed
  (self : firm.account.record.Unread) : Result Bool := do
  ok true

/-- Trait implementation: [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::firm::account::record::Unread}]
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent :
  firm.account.record.Sent firm.account.record.Unread := {
  closed :=
    firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent.closed
  message :=
    firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent.message
  shadow :=
    firm.account.record.Unread.Insts.Seed_engineFirmAccountRecordSent.shadow
}

/-- [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::run::Run}::shadow]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.run.Run.Insts.Seed_engineFirmAccountRecordSent.shadow
  (self : run.Run) (done1 : Std.Usize) :
  Result (core.result.Result (firm.mirror.Mirror × firm.account.record.Record)
    Abort)
  := do
  let m ← firm.mirror.Mirror.of_run self
  let r ← firm.account.record.Record.of_run self done1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok (m, val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (firm.mirror.Mirror × firm.account.record.Record) (core.convert.FromSame
      Abort) residual

/-- [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::run::Run}::message]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.run.Run.Insts.Seed_engineFirmAccountRecordSent.message
  (self : run.Run) (r : Std.Usize) (i : Std.Usize) :
  Result (Slice Std.U8)
  := do
  run.firm.Run.sent self r

/-- [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::run::Run}::closed]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.run.Run.Insts.Seed_engineFirmAccountRecordSent.closed
  (self : run.Run) : Result Bool := do
  let p ← run.firm.Run.phase self
  run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p run.firm.Phase.Closed

/-- Trait implementation: [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::run::Run}]
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[reducible]
def _root_.seed_engine.run.Run.Insts.Seed_engineFirmAccountRecordSent : firm.account.record.Sent
  run.Run := {
  closed := run.Run.Insts.Seed_engineFirmAccountRecordSent.closed
  message := run.Run.Insts.Seed_engineFirmAccountRecordSent.message
  shadow := run.Run.Insts.Seed_engineFirmAccountRecordSent.shadow
}

/-- [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::relay::Relay}::shadow]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent.shadow
  (self : relay.Relay) (done1 : Std.Usize) :
  Result (core.result.Result (firm.mirror.Mirror × firm.account.record.Record)
    Abort)
  := do
  let m ← firm.mirror.Mirror.of_relay self
  let r ← firm.account.record.Record.of_relay self done1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok (m, val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (firm.mirror.Mirror × firm.account.record.Record) (core.convert.FromSame
      Abort) residual

/-- [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::relay::Relay}::message]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent.message
  (self : relay.Relay) (r : Std.Usize) (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  relay.firm.Relay.message self r j

/-- [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::relay::Relay}::closed]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent.closed
  (self : relay.Relay) : Result Bool := do
  ok true

/-- Trait implementation: [seed_engine::firm::account::record::{impl seed_engine::firm::account::record::Sent for seed_engine::relay::Relay}]
    Source: 'seed-engine/src/firm/account/record.rs' -/
@[reducible]
def _root_.seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent :
  firm.account.record.Sent relay.Relay := {
  closed := relay.Relay.Insts.Seed_engineFirmAccountRecordSent.closed
  message := relay.Relay.Insts.Seed_engineFirmAccountRecordSent.message
  shadow := relay.Relay.Insts.Seed_engineFirmAccountRecordSent.shadow
}

/-- [seed_engine::firm::account::record::end_of]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.end_of
  (loads : Slice program.firm.Load) («at» : Std.Usize) («from» : Std.Usize)
  (len : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len loads
  if «at» < i
  then let l ← Slice.index_usize loads «at»
       «from» + l.bytes
  else ok len

/-- [seed_engine::firm::account::record::within]:
    Source: 'seed-engine/src/firm/account/record.rs' -/
def _root_.seed_engine.firm.account.record.within
  (plan : program.Plan) (p : (Std.Usize × Std.Usize))
  (loads : Slice program.firm.Load) («at» : Std.Usize) (len : Std.Usize) :
  Result (core.result.Result (Std.Usize × Std.Usize) Abort)
  := do
  let (j, r) := p
  let «from» ← program.firm.Plan.load_at plan loads «at» j
  let i ← program.firm.Plan.sent_firm plan r j
  if len != i
  then ok (core.result.Result.Err Abort.Order)
  else
    let i1 ← firm.account.record.end_of loads «at» «from» len
    ok (core.result.Result.Ok («from», i1))

end seed_engine
