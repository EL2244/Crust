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

/-- [seed_engine::firm::account::course::dot_reads]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.dot_reads
  (dot : Option program.Dot) (both : Bool) (out : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  match dot with
  | none => ok out
  | some d =>
    let out1 ← alloc.vec.Vec.push out d.left.wire
    if both
    then alloc.vec.Vec.push out1 d.right.wire
    else ok out1

/-- [seed_engine::firm::account::course::one_read]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.one_read
  (wire1 : Option program.Wire) (out : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  match wire1 with
  | none => ok out
  | some a => alloc.vec.Vec.push out a

/-- [seed_engine::firm::account::course::form_reads]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.form_reads
  (form : Option program.Form) (out : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  match form with
  | none => ok out
  | some form1 =>
    let out1 ← firm.account.course.one_read form1.linear out
    match form1.star with
    | none => ok out1
    | some p =>
      let (left, right) := p
      let s ← lift (Array.to_slice (Array.make 2#usize [ left, right ]))
      alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone out1 s

/-- [seed_engine::firm::account::course::reads]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.reads
  (step : program.Step) (out : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  let b := core.option.Option.is_none step.inner
  let out1 ← firm.account.course.dot_reads step.dot b out
  let out2 ← firm.account.course.dot_reads step.inner true out1
  let out3 ← firm.account.course.form_reads step.form out2
  let out4 ← firm.account.course.one_read step.mask out3
  let s := alloc.vec.Vec.deref step.parts
  alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone out4 s

/-- [seed_engine::firm::account::course::places]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.places
  (plan : program.Plan) (load : program.firm.Load) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))
  := do
  match load.carry with
  | program.firm.Carry.Packed steps =>
    alloc.vec.CloneVec.clone (BuiltinClone (Std.Usize × Std.Usize × Std.Usize))
      steps
  | program.firm.Carry.Plain «at» =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps «at»
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ («at», s.slot, 0#usize) ]
        : Array (Std.Usize × Std.Usize × Std.Usize) 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.firm.Carry.Bare «at» =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps «at»
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ («at», s.slot, 0#usize) ]
        : Array (Std.Usize × Std.Usize × Std.Usize) 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | program.firm.Carry.List «at» =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps «at»
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ («at», s.slot, 0#usize) ]
        : Array (Std.Usize × Std.Usize × Std.Usize) 1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [seed_engine::firm::account::course::stands_under]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.stands_under
  (step : program.Step) (line : program.Line) : Result Bool := do
  let b := core.option.Option.is_some line.wire
  if b
  then
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      program.Wire.Insts.CoreCmpPartialEqWire line.wire step.out
  else
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      program.Public.Insts.CoreCmpPartialEqPublic line.public step.public

/-- [seed_engine::firm::account::course::mark_under]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.mark_under_loop.body
  (steps : Slice program.Step) (line : program.Line)
  (iter : core.ops.range.Range Std.Usize) (under : Slice Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool)) (Slice
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done under)
  | some i =>
    let s ← Slice.index_usize steps i
    let b ← firm.account.course.stands_under s line
    let b1 ← Slice.index_usize under i
    let s1 ← Slice.update under i (b1 || b)
    ok (cont (iter1, s1))

/-- [seed_engine::firm::account::course::mark_under]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.mark_under_loop
  (iter : core.ops.range.Range Std.Usize) (steps : Slice program.Step)
  (line : program.Line) (under : Slice Bool) :
  Result (Slice Bool)
  := do
  loop
    (fun (iter1, under1) => firm.account.course.mark_under_loop.body steps line
      iter1 under1)
    (iter, under)

/-- [seed_engine::firm::account::course::mark_under]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.mark_under
  (steps : Slice program.Step) (line : program.Line) (under : Slice Bool) :
  Result (Slice Bool)
  := do
  let i := Slice.len steps
  firm.account.course.mark_under_loop { start := 0#usize, «end» := i } steps
    line under

/-- [seed_engine::firm::account::course::under]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.under_loop.body
  (t : keys.Terms) (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (lines : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wanted : alloc.vec.Vec program.Wire) (out : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec Bool)) ((alloc.vec.Vec Bool) ×
    (alloc.vec.Vec program.Wire)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (out, wanted))
  | some k1 =>
    let s := alloc.vec.Vec.deref v1
    let i3 ← Slice.index_usize lines k1
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v3 i3
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s2 ← firm.account.course.mark_under s l s1
    let i4 ← Slice.index_usize lines k1
    let wanted1 ←
      program.audit.Plan.reads
        {
          terms := t,
          parties := p,
          nodes := v,
          steps := v1,
          publics := v2,
          lines := v3,
          regions := v4,
          ties := v5,
          numbers := v6,
          factors := v7,
          factors_ready := i,
          own_wires := i1,
          link := o,
          weighed := i2,
          folds := v8,
          run := b,
          checks := v9,
          covered := b1,
          rounds := v10,
          firm := o1,
          seals := o2
        } i4 wanted
    let out1 := deref_mut_back s2
    ok (cont (iter1, wanted1, out1))

/-- [seed_engine::firm::account::course::under]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.under_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms)
  (p : program.Parties) (v : alloc.vec.Vec program.Node)
  (v1 : alloc.vec.Vec program.Step) (v2 : alloc.vec.Vec program.Shown)
  (v3 : alloc.vec.Vec program.Line) (v4 : alloc.vec.Vec program.Region)
  (v5 : alloc.vec.Vec (alloc.vec.Vec program.Wire))
  (v6 : alloc.vec.Vec program.Numbers) (v7 : alloc.vec.Vec Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (o : Option program.Link) (i2 : Std.Usize)
  (v8 : alloc.vec.Vec program.Folds) (b : Bool)
  (v9 : alloc.vec.Vec program.runs.Checked) (b1 : Bool)
  (v10 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (o1 : Option program.firm.Firm) (o2 : Option program.sealed.Seals)
  (lines : Slice Std.Usize) (wanted : alloc.vec.Vec program.Wire)
  (out : alloc.vec.Vec Bool) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, wanted1, out1) => firm.account.course.under_loop.body t p v v1
      v2 v3 v4 v5 v6 v7 i i1 o i2 v8 b v9 b1 v10 o1 o2 lines iter1 wanted1
      out1)
    (iter, wanted, out)

/-- [seed_engine::firm::account::course::under]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.under
  (plan : program.Plan) (lines : Slice Std.Usize)
  (wanted : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec program.Wire))
  := do
  let i := alloc.vec.Vec.len plan.steps
  let out ← alloc.vec.from_elem core.clone.CloneBool false i
  let i1 := Slice.len lines
  firm.account.course.under_loop { start := 0#usize, «end» := i1 } plan.terms
    plan.parties plan.nodes plan.steps plan.publics plan.lines plan.regions
    plan.ties plan.numbers plan.factors plan.factors_ready plan.own_wires
    plan.link plan.weighed plan.folds plan.run plan.checks plan.covered
    plan.rounds plan.firm plan.seals lines wanted out

/-- [seed_engine::firm::account::course::put_lasts]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.put_lasts_loop.body
  (lasts : Slice program.firm.Last) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec program.Place) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Place)) (alloc.vec.Vec program.Place))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize lasts i
    let out1 ← alloc.vec.Vec.push out l.place
    ok (cont (iter1, out1))

/-- [seed_engine::firm::account::course::put_lasts]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.put_lasts_loop
  (iter : core.ops.range.Range Std.Usize) (lasts : Slice program.firm.Last)
  (out : alloc.vec.Vec program.Place) :
  Result (alloc.vec.Vec program.Place)
  := do
  loop
    (fun (iter1, out1) => firm.account.course.put_lasts_loop.body lasts iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::account::course::put_lasts]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.put_lasts
  (lasts : Slice program.firm.Last) (out : alloc.vec.Vec program.Place) :
  Result (alloc.vec.Vec program.Place)
  := do
  let i := Slice.len lasts
  firm.account.course.put_lasts_loop { start := 0#usize, «end» := i } lasts out

/-- [seed_engine::firm::account::course::tested]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.tested_loop.body
  (tests : Slice program.firm.Test) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec program.Place) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Place)) (alloc.vec.Vec program.Place))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let t1 ← Slice.index_usize tests t
    let s := alloc.vec.Vec.deref t1.levels
    let out1 ←
      alloc.vec.Vec.extend_from_slice program.Place.Insts.CoreCloneClone out s
    let t2 ← Slice.index_usize tests t
    let s1 := alloc.vec.Vec.deref t2.lasts
    let out2 ← firm.account.course.put_lasts s1 out1
    ok (cont (iter1, out2))

/-- [seed_engine::firm::account::course::tested]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.tested_loop
  (iter : core.ops.range.Range Std.Usize) (tests : Slice program.firm.Test)
  (out : alloc.vec.Vec program.Place) :
  Result (alloc.vec.Vec program.Place)
  := do
  loop
    (fun (iter1, out1) => firm.account.course.tested_loop.body tests iter1
      out1)
    (iter, out)

/-- [seed_engine::firm::account::course::tested]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.tested
  (tests : Slice program.firm.Test) :
  Result (alloc.vec.Vec program.Place)
  := do
  let i := Slice.len tests
  firm.account.course.tested_loop { start := 0#usize, «end» := i } tests
    (alloc.vec.Vec.new program.Place)

/-- [seed_engine::firm::account::course::put_wires]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.put_wires_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Wire) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w => let out1 ← alloc.vec.Vec.push out w
              ok (cont (iter1, out1))

/-- [seed_engine::firm::account::course::put_wires]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.put_wires_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, out1) => firm.account.course.put_wires_loop.body iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::course::put_wires]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[reducible]
def _root_.seed_engine.firm.account.course.put_wires
  («from» : Std.Usize) («to» : Std.Usize) (out : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  firm.account.course.put_wires_loop { start := «from», «end» := «to» } out

/-- [seed_engine::firm::account::course::checked]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.checked
  (plan : program.Plan) (check1 : Option Std.Usize)
  (wanted : alloc.vec.Vec program.Wire) :
  Result ((Std.Usize × (alloc.vec.Vec program.Place)) × (alloc.vec.Vec
    program.Wire))
  := do
  match check1 with
  | none => ok ((0#usize, alloc.vec.Vec.new program.Place), wanted)
  | some c =>
    let s ← program.firm.Plan.tallies plan
    let tally ← Slice.index_usize s c
    let (i, i1) := tally.wires
    let wanted1 ← firm.account.course.put_wires i i1 wanted
    let s1 := alloc.vec.Vec.deref tally.tests
    let v ← firm.account.course.tested s1
    ok ((tally.commit, v), wanted1)

/-- [seed_engine::firm::account::course::touches]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.touches_loop.body
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (under : Slice Bool)
  (whole : Slice program.Place) (iter : core.ops.range.Range Std.Usize)
  (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some k1 =>
    let («at», _, _) ← Slice.index_usize steps k1
    let b ← Slice.index_usize under «at»
    let b1 : Bool ←
      if b
      then ok true
      else
        core.slice.Slice.contains program.Place.Insts.CoreCmpPartialEqPlace
          whole «at»
    ok (cont (iter1, any || b1))

/-- [seed_engine::firm::account::course::touches]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.touches_loop
  (iter : core.ops.range.Range Std.Usize)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (under : Slice Bool)
  (whole : Slice program.Place) (any : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, any1) => firm.account.course.touches_loop.body steps under
      whole iter1 any1)
    (iter, any)

/-- [seed_engine::firm::account::course::touches]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.touches
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize)) (under : Slice Bool)
  (whole : Slice program.Place) :
  Result Bool
  := do
  let i := Slice.len steps
  firm.account.course.touches_loop { start := 0#usize, «end» := i } steps under
    whole false

/-- [seed_engine::firm::account::course::all_reads]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.all_reads_loop.body
  (plan : program.Plan) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (wanted : alloc.vec.Vec program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire)) (alloc.vec.Vec program.Wire))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wanted)
  | some k1 =>
    let (i, _, _) ← Slice.index_usize steps k1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps i
    let wanted1 ← firm.account.course.reads s wanted
    ok (cont (iter1, wanted1))

/-- [seed_engine::firm::account::course::all_reads]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.all_reads_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (wanted : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  loop
    (fun (iter1, wanted1) => firm.account.course.all_reads_loop.body plan steps
      iter1 wanted1)
    (iter, wanted)

/-- [seed_engine::firm::account::course::all_reads]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.all_reads
  (plan : program.Plan) (steps : Slice (Std.Usize × Std.Usize × Std.Usize))
  (wanted : alloc.vec.Vec program.Wire) :
  Result (alloc.vec.Vec program.Wire)
  := do
  let i := Slice.len steps
  firm.account.course.all_reads_loop { start := 0#usize, «end» := i } plan
    steps wanted

/-- [seed_engine::firm::account::course::taken]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.taken_loop.body
  (plan : program.Plan) (all : Slice program.firm.Load) (j : Std.Usize)
  (under : Slice Bool) (whole : Slice program.Place)
  (iter : core.ops.range.Range Std.Usize) (wanted : alloc.vec.Vec program.Wire)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, wanted))
  | some i =>
    let l ← Slice.index_usize all i
    let steps ← firm.account.course.places plan l
    let s := alloc.vec.Vec.deref steps
    let b ← firm.account.course.touches s under whole
    if b
    then
      let l1 ← Slice.index_usize all i
      let i1 ← l1.senders >>> j
      let i2 ← lift (i1 &&& 1#u32)
      if i2 = 1#u32
      then
        let out1 ← alloc.vec.Vec.push out i
        let s1 := alloc.vec.Vec.deref steps
        let wanted1 ← firm.account.course.all_reads plan s1 wanted
        ok (cont (iter1, wanted1, out1))
      else ok (cont (iter1, wanted, out))
    else ok (cont (iter1, wanted, out))

/-- [seed_engine::firm::account::course::taken]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.taken_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (all : Slice program.firm.Load) (j : Std.Usize)
  (wanted : alloc.vec.Vec program.Wire) (under : Slice Bool)
  (whole : Slice program.Place) (out : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec program.Wire))
  := do
  loop
    (fun (iter1, wanted1, out1) => firm.account.course.taken_loop.body plan all
      j under whole iter1 wanted1 out1)
    (iter, wanted, out)

/-- [seed_engine::firm::account::course::taken]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.taken
  (plan : program.Plan) (all : Slice program.firm.Load)
  (p : ((Slice Bool) × (Slice program.Place))) (j : Std.Usize)
  (wanted : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec program.Wire))
  := do
  let (under, whole) := p
  let i := Slice.len all
  firm.account.course.taken_loop { start := 0#usize, «end» := i } plan all j
    wanted under whole (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::firm::account::course::rounds]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.rounds_loop.body
  (plan : program.Plan) (j : Std.Usize) (under : Slice Bool)
  (whole : Slice program.Place) (iter : core.ops.range.Range Std.Usize)
  (wanted : alloc.vec.Vec program.Wire)
  (out : alloc.vec.Vec firm.account.course.Round) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    program.Wire) × (alloc.vec.Vec firm.account.course.Round)) ((alloc.vec.Vec
    firm.account.course.Round) × (alloc.vec.Vec program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, wanted))
  | some r =>
    let all ← program.firm.Plan.loads plan r
    let s := alloc.vec.Vec.deref all
    let (taken, wanted1) ←
      firm.account.course.taken plan s (under, whole) j wanted
    let out1 ←
      alloc.vec.Vec.push out ({ all, taken } : firm.account.course.Round)
    ok (cont (iter1, wanted1, out1))

/-- [seed_engine::firm::account::course::rounds]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.rounds_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan) (j : Std.Usize)
  (wanted : alloc.vec.Vec program.Wire) (under : Slice Bool)
  (whole : Slice program.Place) (out : alloc.vec.Vec firm.account.course.Round)
  :
  Result ((alloc.vec.Vec firm.account.course.Round) × (alloc.vec.Vec
    program.Wire))
  := do
  loop
    (fun (iter1, wanted1, out1) => firm.account.course.rounds_loop.body plan j
      under whole iter1 wanted1 out1)
    (iter, wanted, out)

/-- [seed_engine::firm::account::course::rounds]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.rounds
  (plan : program.Plan) (last : Std.Usize)
  (p : ((Slice Bool) × (Slice program.Place))) (j : Std.Usize)
  (wanted : alloc.vec.Vec program.Wire) :
  Result ((alloc.vec.Vec firm.account.course.Round) × (alloc.vec.Vec
    program.Wire))
  := do
  let (under, whole) := p
  let i ← last + 1#usize
  firm.account.course.rounds_loop { start := 1#usize, «end» := i } plan j
    wanted under whole (alloc.vec.Vec.new firm.account.course.Round)

/-- [seed_engine::firm::account::course::drop_dots]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.drop_dots
  (step : program.Step) : Result program.Step := do
  ok { step with dot := none, inner := none }

/-- [seed_engine::firm::account::course::flat]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.flat_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : program.Plan) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × program.Plan)
    program.Plan)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        program.Step) out.steps i
    let s1 ← firm.account.course.drop_dots s
    let v := index_mut_back s1
    ok (cont (iter1, { out with steps := v }))

/-- [seed_engine::firm::account::course::flat]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.flat_loop
  (iter : core.ops.range.Range Std.Usize) (out : program.Plan) :
  Result program.Plan
  := do
  loop
    (fun (iter1, out1) => firm.account.course.flat_loop.body iter1 out1)
    (iter, out)

/-- [seed_engine::firm::account::course::flat]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.flat (plan : program.Plan) : Result program.Plan := do
  let out ← program.Plan.Insts.CoreCloneClone.clone plan
  let i := alloc.vec.Vec.len plan.steps
  firm.account.course.flat_loop { start := 0#usize, «end» := i } out

/-- [seed_engine::firm::account::course::mark_word]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.mark_word
  (word : Option Std.Usize) (ask : Slice Bool) : Result (Slice Bool) := do
  match word with
  | none => ok ask
  | some w => Slice.update ask w true

/-- [seed_engine::firm::account::course::mark_words]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.mark_words_loop.body
  (v : alloc.vec.Vec program.firm.Load) (v1 : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ask : Slice Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool)) (Slice
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ask)
  | some k1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        k1
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Load) v i
    let ask1 ← firm.account.course.mark_word l.word ask
    ok (cont (iter1, ask1))

/-- [seed_engine::firm::account::course::mark_words]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.mark_words_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.firm.Load)
  (v1 : alloc.vec.Vec Std.Usize) (ask : Slice Bool) :
  Result (Slice Bool)
  := do
  loop
    (fun (iter1, ask1) => firm.account.course.mark_words_loop.body v v1 iter1
      ask1)
    (iter, ask)

/-- [seed_engine::firm::account::course::mark_words]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.mark_words
  (round : firm.account.course.Round) (ask : Slice Bool) :
  Result (Slice Bool)
  := do
  let i := alloc.vec.Vec.len round.taken
  firm.account.course.mark_words_loop { start := 0#usize, «end» := i }
    round.all round.taken ask

/-- [seed_engine::firm::account::course::lanes]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.lanes
  (plan : program.Plan) (load : program.firm.Load) : Result Std.Usize := do
  let b ← program.Ring.whole load.ring
  match load.carry with
  | program.firm.Carry.Packed _ => ok load.ask.count
  | program.firm.Carry.Plain step =>
    if b
    then
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) plan.steps step
      ok s.count
    else ok load.ask.count
  | program.firm.Carry.Bare _ => ok load.ask.count
  | program.firm.Carry.List _ => ok load.ask.count

/-- [seed_engine::firm::account::course::whole_at]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.whole_at
  (load : program.firm.Load) : Result (Option Std.Usize) := do
  let b ← program.Ring.whole load.ring
  match load.carry with
  | program.firm.Carry.Packed _ => ok none
  | program.firm.Carry.Plain «at» => if b
                                     then ok (some «at»)
                                     else ok none
  | program.firm.Carry.Bare _ => ok none
  | program.firm.Carry.List _ => ok none

/-- [seed_engine::firm::account::course::take_levels]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.take_levels_loop.body
  (levels : Slice program.Place) (iter : core.ops.range.Range Std.Usize)
  (rest : Slice store.Data) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice store.Data) ×
    (alloc.vec.Vec store.Data)) ((Slice store.Data) × (alloc.vec.Vec
    store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rest, out))
  | some l =>
    let p ← Slice.index_usize levels l
    let (d, index_mut_back) ← Slice.index_mut_usize rest p
    let (d1, d2) := core.mem.replace d store.Data.None
    let out1 ← alloc.vec.Vec.push out d1
    let s := index_mut_back d2
    ok (cont (iter1, s, out1))

/-- [seed_engine::firm::account::course::take_levels]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.take_levels_loop
  (iter : core.ops.range.Range Std.Usize) (levels : Slice program.Place)
  (rest : Slice store.Data) (out : alloc.vec.Vec store.Data) :
  Result ((Slice store.Data) × (alloc.vec.Vec store.Data))
  := do
  loop
    (fun (iter1, rest1, out1) => firm.account.course.take_levels_loop.body
      levels iter1 rest1 out1)
    (iter, rest, out)

/-- [seed_engine::firm::account::course::take_levels]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.take_levels
  (levels : Slice program.Place) (rest : Slice store.Data)
  (out : alloc.vec.Vec store.Data) :
  Result ((Slice store.Data) × (alloc.vec.Vec store.Data))
  := do
  let i := Slice.len levels
  firm.account.course.take_levels_loop { start := 0#usize, «end» := i } levels
    rest out

/-- [seed_engine::firm::account::course::take_lasts]: loop body 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.account.course.take_lasts_loop.body
  (lasts : Slice program.firm.Last) (iter : core.ops.range.Range Std.Usize)
  (rest : Slice store.Data) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice store.Data) ×
    (alloc.vec.Vec store.Data)) ((Slice store.Data) × (alloc.vec.Vec
    store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rest, out))
  | some i =>
    let l ← Slice.index_usize lasts i
    let i1 := l.place
    let (d, index_mut_back) ← Slice.index_mut_usize rest i1
    let (d1, d2) := core.mem.replace d store.Data.None
    let out1 ← alloc.vec.Vec.push out d1
    let s := index_mut_back d2
    ok (cont (iter1, s, out1))

/-- [seed_engine::firm::account::course::take_lasts]: loop 0:
    Source: 'seed-engine/src/firm/account/course.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.account.course.take_lasts_loop
  (iter : core.ops.range.Range Std.Usize) (lasts : Slice program.firm.Last)
  (rest : Slice store.Data) (out : alloc.vec.Vec store.Data) :
  Result ((Slice store.Data) × (alloc.vec.Vec store.Data))
  := do
  loop
    (fun (iter1, rest1, out1) => firm.account.course.take_lasts_loop.body lasts
      iter1 rest1 out1)
    (iter, rest, out)

/-- [seed_engine::firm::account::course::take_lasts]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.take_lasts
  (lasts : Slice program.firm.Last) (rest : Slice store.Data)
  (out : alloc.vec.Vec store.Data) :
  Result ((Slice store.Data) × (alloc.vec.Vec store.Data))
  := do
  let i := Slice.len lasts
  firm.account.course.take_lasts_loop { start := 0#usize, «end» := i } lasts
    rest out

/-- [seed_engine::firm::account::course::{seed_engine::firm::account::course::Left}::of]:
    Source: 'seed-engine/src/firm/account/course.rs' -/
def _root_.seed_engine.firm.account.course.Left.of
  (self : firm.account.course.Left) (test : program.firm.Test) (t : Std.Usize)
  :
  Result ((alloc.vec.Vec store.Data) × firm.account.course.Left)
  := do
  let s := alloc.vec.Vec.deref test.levels
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.rest)
  let (s2, out) ←
    firm.account.course.take_levels s s1 (alloc.vec.Vec.new store.Data)
  let s3 := alloc.vec.Vec.deref test.lasts
  let v := deref_mut_back s2
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let (s5, out1) ← firm.account.course.take_lasts s3 s4 out
  let (d, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data)
      self.ends t
  let (d1, d2) := core.mem.replace d store.Data.None
  let out2 ← alloc.vec.Vec.push out1 d1
  let v1 := deref_mut_back1 s5
  let v2 := index_mut_back d2
  ok (out2, { self with rest := v1, ends := v2 })

end seed_engine
