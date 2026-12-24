-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::audit::MOST]
    Source: 'seed-engine/src/firm/audit.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.audit.MOST : Std.Usize := 5#usize

/-- [seed_engine::firm::audit::repeats]: loop body 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.audit.repeats_loop.body
  (attempts : Slice ((Array Std.U8 64#usize) × Std.U16 × (Array Std.U8
  64#usize))) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let (a, _, _) ← Slice.index_usize attempts k1
    let (_, i1, _) ← Slice.index_usize attempts k1
    let (a1, _, _) ← Slice.index_usize attempts i
    let (_, i2, _) ← Slice.index_usize attempts i
    let b ←
      Pair.Insts.CoreCmpPartialEqPair.eq (Array.Insts.CoreCmpPartialEqArray
        64#usize core.cmp.PartialEqU8) core.cmp.PartialEqU16 (a, i1) (a1, i2)
    ok (cont (iter1, out || b))

/-- [seed_engine::firm::audit::repeats]: loop 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.audit.repeats_loop
  (iter : core.ops.range.Range Std.Usize)
  (attempts : Slice ((Array Std.U8 64#usize) × Std.U16 × (Array Std.U8
  64#usize))) (i : Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => firm.audit.repeats_loop.body attempts i iter1 out1)
    (iter, out)

/-- [seed_engine::firm::audit::repeats]:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[reducible]
def _root_.seed_engine.firm.audit.repeats
  (attempts : Slice ((Array Std.U8 64#usize) × Std.U16 × (Array Std.U8
  64#usize))) (i : Std.Usize) :
  Result Bool
  := do
  firm.audit.repeats_loop { start := 0#usize, «end» := i } attempts i false

/-- [seed_engine::firm::audit::listed]: loop body 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.audit.listed_loop.body
  (attempts : Slice ((Array Std.U8 64#usize) × Std.U16 × (Array Std.U8
  64#usize))) (iter : core.ops.range.Range Std.Usize) (good : Bool)
  (b : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    Std.U8)) ((alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (b, good))
  | some i =>
    let b1 ← firm.audit.repeats attempts i
    let (a, _, _) ← Slice.index_usize attempts i
    let s ← lift (Array.to_slice a)
    let b2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b s
    let (_, i1, _) ← Slice.index_usize attempts i
    let a1 ← lift (core.num.U16.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a1)
    let b3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b2 s1
    let (_, _, a2) ← Slice.index_usize attempts i
    let s2 ← lift (Array.to_slice a2)
    let b4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b3 s2
    ok (cont (iter1, good && (¬ b1), b4))

/-- [seed_engine::firm::audit::listed]: loop 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.audit.listed_loop
  (iter : core.ops.range.Range Std.Usize)
  (attempts : Slice ((Array Std.U8 64#usize) × Std.U16 × (Array Std.U8
  64#usize))) (good : Bool) (b : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, good1, b1) => firm.audit.listed_loop.body attempts iter1 good1
      b1)
    (iter, good, b)

/-- [seed_engine::firm::audit::listed]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.listed
  (attempts : Slice ((Array Std.U8 64#usize) × Std.U16 × (Array Std.U8
  64#usize))) (count : Std.Usize) (good : Bool) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  let i ← 130#usize * firm.audit.MOST
  let b := alloc.vec.Vec.with_capacity Std.U8 i
  firm.audit.listed_loop { start := 0#usize, «end» := count } attempts good b

/-- [seed_engine::firm::audit::name]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.name
  (kid : Array Std.U8 64#usize)
  (attempts : Slice ((Array Std.U8 64#usize) × Std.U16 × (Array Std.U8
  64#usize))) :
  Result (core.result.Result (Array Std.U8 64#usize) Abort)
  := do
  let b ← core.slice.Slice.is_empty attempts
  let good : Bool ←
    if b
    then ok false
    else let i := Slice.len attempts
         ok (i <= firm.audit.MOST)
  let i ← if good
          then ok (Slice.len attempts)
          else ok 0#usize
  let (b1, good1) ← firm.audit.listed attempts i good
  let s ← lift (Array.to_slice kid)
  let i1 := Slice.len attempts
  let i2 ← lift (UScalar.cast .U8 i1)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
  let s2 := alloc.vec.Vec.deref b1
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let out ← hash.digest (Rust.toStr "seed-engine/firm-audit") s3
  if good1
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::firm::audit::import]: loop body 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.audit.import_loop.body
  (plan : program.Plan) (lines : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (taken : program.audit.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Program ×
    program.audit.Taken) ((core.result.Result Unit Abort) × program.Program ×
    program.audit.Taken))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), program1, taken))
  | some k1 =>
    let i ← Slice.index_usize lines k1
    let b ← program.audit.Plan.starred plan i
    if b
    then ok (done (core.result.Result.Err Abort.Order, program1, taken))
    else
      let i1 ← Slice.index_usize lines k1
      let (program2, taken1) ←
        program.audit.Program.import program1 plan i1 taken
      ok (cont (iter1, program2, taken1))

/-- [seed_engine::firm::audit::import]: loop 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.audit.import_loop
  (iter : core.ops.range.Range Std.Usize) (program1 : program.Program)
  (plan : program.Plan) (lines : Slice Std.Usize) (taken : program.audit.Taken)
  :
  Result ((core.result.Result Unit Abort) × program.Program ×
    program.audit.Taken)
  := do
  loop
    (fun (iter1, program2, taken1) => firm.audit.import_loop.body plan lines
      iter1 program2 taken1)
    (iter, program1, taken)

/-- [seed_engine::firm::audit::import]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.import
  (program1 : program.Program) (plan : program.Plan) (lines : Slice Std.Usize)
  (taken : program.audit.Taken) :
  Result ((core.result.Result Unit Abort) × program.Program ×
    program.audit.Taken)
  := do
  let i := Slice.len lines
  firm.audit.import_loop { start := 0#usize, «end» := i } program1 plan lines
    taken

/-- [seed_engine::firm::audit::{seed_engine::firm::audit::Draft}::new]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.Draft.new
  (first : program.Plan) (position : Std.Usize) : Result firm.audit.Draft := do
  let program1 ←
    program.firm.Program.firm_audit first.terms first.parties.preparers
  let program2 ← program.runs.Program.named program1 0#usize position
  ok
    {
      terms := first.terms,
      online := first.parties.preparers,
      program := program2,
      taken := (alloc.vec.Vec.new program.audit.Taken),
      refused := false
    }

/-- [seed_engine::firm::audit::{seed_engine::firm::audit::Draft}::add]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.Draft.add
  (self : firm.audit.Draft) (plan : program.Plan) (done1 : Std.Usize)
  (attempt : Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.audit.Draft)
  := do
  if self.refused
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let i := alloc.vec.Vec.len self.taken
    if i >= firm.audit.MOST
    then ok (core.result.Result.Err Abort.Order, self)
    else
      let lines ← program.audit.Plan.audited plan done1 attempt
      let these ← program.audit.Taken.Insts.CoreDefaultDefault.default
      let b ← keys.Terms.Insts.CoreCmpPartialEqTerms.eq plan.terms self.terms
      let (p, same) ←
        if b
        then
          do
          let b1 : Bool ←
            if plan.parties.preparers = self.online
            then do
                 let b2 ← program.firm.Plan.is_audit plan
                 ok (¬ b2)
            else ok false
          ok (plan.parties, b1)
        else ok (plan.parties, false)
      if same
      then
        if plan.run
        then
          let b1 ← alloc.vec.Vec.is_empty Global lines
          if b1
          then ok (core.result.Result.Err Abort.Order, self)
          else
            let s := alloc.vec.Vec.deref lines
            let (r, p1, these1) ←
              firm.audit.import self.program { plan with parties := p } s these
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let v ← alloc.vec.Vec.push self.taken these1
              ok (core.result.Result.Ok (),
                { self with program := p1, taken := v })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame Abort) residual
              ok (r1, { self with program := p1 })
        else ok (core.result.Result.Err Abort.Order, self)
      else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::firm::audit::{seed_engine::firm::audit::Draft}::take]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.Draft.take
  (self : firm.audit.Draft) (plan : program.Plan) (done1 : Std.Usize)
  (attempt : Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.audit.Draft)
  := do
  let (out, self1) ← firm.audit.Draft.add self plan done1 attempt
  let b ← core.result.Result.is_err out
  ok (out, { self1 with refused := b })

/-- [seed_engine::firm::audit::{seed_engine::firm::audit::Draft}::finish]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.Draft.finish
  (self : firm.audit.Draft) :
  Result (core.result.Result firm.audit.Audit Abort)
  := do
  if self.refused
  then ok (core.result.Result.Err Abort.Order)
  else
    let b ← alloc.vec.Vec.is_empty Global self.taken
    if b
    then ok (core.result.Result.Err Abort.Order)
    else
      let (check1, p) ← program.runs.Program.tally self.program 0#usize 0#usize
      let (r, _) ← program.runs.Program.grow p
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok
          { plan := val, check := check1, taken := self.taken })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          firm.audit.Audit (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::audit::there]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.there
  («from» : Slice store.Data) («at» : Std.Usize) (good : Bool) :
  Result Bool
  := do
  if good
  then
    let i := Slice.len «from»
    if «at» < i
    then let d ← Slice.index_usize «from» «at»
         store.Data.is_some d
    else ok false
  else ok false

/-- [seed_engine::firm::audit::wires_there]: loop body 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.audit.wires_there_loop.body
  (wires : Slice (program.Wire × program.Wire)) («from» : Slice store.Data)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k1 =>
    let (w, _) ← Slice.index_usize wires k1
    let good1 ← firm.audit.there «from» w good
    ok (cont (iter1, good1))

/-- [seed_engine::firm::audit::wires_there]: loop 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.audit.wires_there_loop
  (iter : core.ops.range.Range Std.Usize)
  (wires : Slice (program.Wire × program.Wire)) («from» : Slice store.Data)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.audit.wires_there_loop.body wires «from» iter1
      good1)
    (iter, good)

/-- [seed_engine::firm::audit::wires_there]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.wires_there
  (wires : Slice (program.Wire × program.Wire)) («from» : Slice store.Data)
  (good : Bool) :
  Result Bool
  := do
  let i := Slice.len wires
  firm.audit.wires_there_loop { start := 0#usize, «end» := i } wires «from»
    good

/-- [seed_engine::firm::audit::publics_there]: loop body 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.audit.publics_there_loop.body
  (publics : Slice (program.Public × program.Public))
  («from» : Slice store.Data) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some k1 =>
    let (p, _) ← Slice.index_usize publics k1
    let good1 ← firm.audit.there «from» p good
    ok (cont (iter1, good1))

/-- [seed_engine::firm::audit::publics_there]: loop 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.audit.publics_there_loop
  (iter : core.ops.range.Range Std.Usize)
  (publics : Slice (program.Public × program.Public))
  («from» : Slice store.Data) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => firm.audit.publics_there_loop.body publics «from»
      iter1 good1)
    (iter, good)

/-- [seed_engine::firm::audit::publics_there]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.publics_there
  (publics : Slice (program.Public × program.Public))
  («from» : Slice store.Data) (good : Bool) :
  Result Bool
  := do
  let i := Slice.len publics
  firm.audit.publics_there_loop { start := 0#usize, «end» := i } publics «from»
    good

/-- [seed_engine::firm::audit::copied]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.copied
  («from» : Slice store.Data) («at» : Std.Usize) (good : Bool) :
  Result store.Data
  := do
  if good
  then let d ← Slice.index_usize «from» «at»
       firm.mirror.copy d
  else ok store.Data.None

/-- [seed_engine::firm::audit::copy_wires]: loop body 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.audit.copy_wires_loop.body
  (wires : Slice (program.Wire × program.Wire)) («from» : Slice store.Data)
  (good : Bool) (iter : core.ops.range.Range Std.Usize)
  (into : Slice store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice store.Data))
    (Slice store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some k1 =>
    let (a, b) ← Slice.index_usize wires k1
    let d ← firm.audit.copied «from» a good
    let (d1, index_mut_back) ← Slice.index_mut_usize into b
    let into1 := index_mut_back d1
    let s ← Slice.update into1 b d
    ok (cont (iter1, s))

/-- [seed_engine::firm::audit::copy_wires]: loop 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.audit.copy_wires_loop
  (iter : core.ops.range.Range Std.Usize)
  (wires : Slice (program.Wire × program.Wire)) (into : Slice store.Data)
  («from» : Slice store.Data) (good : Bool) :
  Result (Slice store.Data)
  := do
  loop
    (fun (iter1, into1) => firm.audit.copy_wires_loop.body wires «from» good
      iter1 into1)
    (iter, into)

/-- [seed_engine::firm::audit::copy_wires]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.copy_wires
  (wires : Slice (program.Wire × program.Wire)) (into : Slice store.Data)
  («from» : Slice store.Data) (good : Bool) :
  Result (Slice store.Data)
  := do
  let i := Slice.len wires
  firm.audit.copy_wires_loop { start := 0#usize, «end» := i } wires into «from»
    good

/-- [seed_engine::firm::audit::copy_publics]: loop body 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.audit.copy_publics_loop.body
  (publics : Slice (program.Public × program.Public))
  («from» : Slice store.Data) (good : Bool)
  (iter : core.ops.range.Range Std.Usize) (into : Slice store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice store.Data))
    (Slice store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some k1 =>
    let (a, b) ← Slice.index_usize publics k1
    let d ← firm.audit.copied «from» a good
    let (d1, index_mut_back) ← Slice.index_mut_usize into b
    let into1 := index_mut_back d1
    let s ← Slice.update into1 b d
    ok (cont (iter1, s))

/-- [seed_engine::firm::audit::copy_publics]: loop 0:
    Source: 'seed-engine/src/firm/audit.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.audit.copy_publics_loop
  (iter : core.ops.range.Range Std.Usize)
  (publics : Slice (program.Public × program.Public)) (into : Slice store.Data)
  («from» : Slice store.Data) (good : Bool) :
  Result (Slice store.Data)
  := do
  loop
    (fun (iter1, into1) => firm.audit.copy_publics_loop.body publics «from»
      good iter1 into1)
    (iter, into)

/-- [seed_engine::firm::audit::copy_publics]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.copy_publics
  (publics : Slice (program.Public × program.Public)) (into : Slice store.Data)
  («from» : Slice store.Data) (good : Bool) :
  Result (Slice store.Data)
  := do
  let i := Slice.len publics
  firm.audit.copy_publics_loop { start := 0#usize, «end» := i } publics into
    «from» good

/-- [seed_engine::firm::audit::{seed_engine::firm::audit::Audit}::open]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.Audit.open
  (self : firm.audit.Audit) (keys1 : keys.Keys)
  (p : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)))
  (coins : Array Std.U8 64#usize) :
  Result (core.result.Result run.Run Abort)
  := do
  let (name1, first) := p
  let s ← lift (Array.to_slice (Array.make 1#usize [ first ]))
  let p1 ← program.Plan.Insts.CoreCloneClone.clone self.plan
  run.firm.Run.open_firm keys1 name1 s p1 coins

/-- [seed_engine::firm::audit::{seed_engine::firm::audit::Audit}::copy]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.Audit.copy
  (self : firm.audit.Audit) (i : Std.Usize) (into : store.Store)
  («from» : store.Store) :
  Result ((core.result.Result Unit Abort) × store.Store)
  := do
  let i1 := alloc.vec.Vec.len into.points
  let i2 := alloc.vec.Vec.len self.plan.nodes
  let room : Bool ←
    if i1 = i2
    then
      let i3 := alloc.vec.Vec.len into.publics
      let i4 := alloc.vec.Vec.len self.plan.publics
      ok (i3 >= i4)
    else ok false
  let i3 := alloc.vec.Vec.len self.taken
  if i >= i3
  then ok (core.result.Result.Err Abort.Order, into)
  else
    if room
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.audit.Taken) self.taken i
      let s := alloc.vec.Vec.deref t.wires
      let s1 := alloc.vec.Vec.deref «from».points
      let good ← firm.audit.wires_there s s1 true
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.audit.Taken) self.taken i
      let s2 := alloc.vec.Vec.deref t1.publics
      let s3 := alloc.vec.Vec.deref «from».publics
      let good1 ← firm.audit.publics_there s2 s3 good
      let t2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.audit.Taken) self.taken i
      let s4 := alloc.vec.Vec.deref t2.wires
      let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut into.points)
      let s6 := alloc.vec.Vec.deref «from».points
      let s7 ← firm.audit.copy_wires s4 s5 s6 good1
      let t3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.audit.Taken) self.taken i
      let s8 := alloc.vec.Vec.deref t3.publics
      let (s9, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut into.publics)
      let s10 := alloc.vec.Vec.deref «from».publics
      let s11 ← firm.audit.copy_publics s8 s9 s10 good1
      if good1
      then
        let v := deref_mut_back s7
        let v1 := deref_mut_back1 s11
        ok (core.result.Result.Ok (), { into with points := v, publics := v1 })
      else
        let v := deref_mut_back s7
        let v1 := deref_mut_back1 s11
        ok (core.result.Result.Err Abort.Order,
          { into with points := v, publics := v1 })
    else ok (core.result.Result.Err Abort.Order, into)

/-- [seed_engine::firm::audit::{seed_engine::firm::audit::Audit}::pour]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.Audit.pour
  (self : firm.audit.Audit) (i : Std.Usize) (into : run.Run) («from» : run.Run)
  :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let b := core.option.Option.is_some «from».firm
  let (into1, p, run1) ←
    if b
    then
      do
      let (r, b1, b2) ←
        if «from».plan.run
        then
          do
          let b3 ← program.firm.Plan.is_audit «from».plan
          let (r1, b4) ←
            if b3
            then ok (into, false)
            else
              do
              let run2 ←
                core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                  «from».setup into.setup
              ok (into, run2)
          ok (r1, true, b4)
        else ok (into, false, false)
      ok (r, { «from».plan with run := b1 }, b2)
    else ok (into, «from».plan, false)
  let «open» : Bool ←
    if run1
    then
      do
      let p1 ← run.firm.Run.phase { «from» with plan := p }
      run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p1 run.firm.Phase.Closed
    else ok false
  let b1 ← run.Run.open_until into1 0#usize
  let (into2, open1) ←
    if b1
    then
      do
      let b2 ← program.firm.Plan.is_audit into1.plan
      let b3 : Bool ←
        if b2
        then if into1.me = «from».me
             then ok «open»
             else ok false
        else ok false
      ok (into1, b3)
    else ok (into1, false)
  let (into3, out) ←
    if open1
    then
      do
      let (out1, s) ← firm.audit.Audit.copy self i into2.store «from».store
      ok ({ into2 with store := s }, out1)
    else ok (into2, core.result.Result.Err Abort.Order)
  let b2 ← core.result.Result.is_err out
  if b2
  then let into4 ← run.Run.stop into3
       ok (out, into4)
  else ok (out, into3)

/-- [seed_engine::firm::audit::{seed_engine::firm::audit::Audit}::relay]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.Audit.relay
  (self : firm.audit.Audit) (name1 : Array Std.U8 64#usize) :
  Result relay.Relay
  := do
  let p ← program.Plan.Insts.CoreCloneClone.clone self.plan
  relay.Relay.open p name1

/-- [seed_engine::firm::audit::{seed_engine::firm::audit::Audit}::fill]:
    Source: 'seed-engine/src/firm/audit.rs' -/
def _root_.seed_engine.firm.audit.Audit.fill
  (self : firm.audit.Audit) (i : Std.Usize) (into : firm.mirror.Mirror)
  («from» : firm.mirror.Mirror) :
  Result ((core.result.Result Unit Abort) × firm.mirror.Mirror)
  := do
  if into.shadow != «from».shadow
  then ok (core.result.Result.Err Abort.Order, into)
  else
    let (r, s) ← firm.audit.Audit.copy self i into.store «from».store
    ok (r, { into with store := s })

end seed_engine
