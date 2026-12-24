-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.Certificate
import Rust.FrazilRobust.Funs.Coordinator
import Rust.FrazilRobust.Funs.CoordinatorAfter
import Rust.FrazilRobust.Funs.CoordinatorRun
import Rust.FrazilRobust.Funs.Letter
import Rust.FrazilRobust.Funs.Watch
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::judged]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.judged
  (self : coordinator.Coordinator) («then» : coordinator.trial.Then)
  (blame : coordinator.Blame) (cleared : Std.U32) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  match «then» with
  | coordinator.trial.Then.Batch watch1 =>
    coordinator.Coordinator.lose self watch1 blame
  | coordinator.trial.Then.Lanes run sums =>
    let i ← lift (sums.blame.named ||| blame.named)
    let i1 ← lift (sums.blame.late ||| blame.late)
    coordinator.after.Coordinator.tested self run
      { sums with blame := { named := i, late := i1 } } cleared
  | coordinator.trial.Then.Dispute run =>
    let blame1 ←
      if cleared = run.story.signers
      then
        do
        let i ← coordinator.after.Coordinator.by_tags self run
        let i1 ← lift (blame.named ||| i)
        ok { blame with named := i1 }
      else ok blame
    coordinator.run.Coordinator.dismiss self run blame1

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::summary]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.summary
  (self : coordinator.Coordinator) (inquiry : watch.Inquiry) (j : Std.Usize)
  (answer : Option (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result seed_engine.firm.account.prover.Account
    seed_engine.firm.Fault) × watch.Inquiry)
  := do
  let (rows, inquiry1) ← watch.Inquiry.last inquiry j
  match answer with
  | none =>
    let i ← 1#u32 <<< j
    ok (core.result.Result.Err (seed_engine.firm.Fault.Late i), inquiry1)
  | some x =>
    match rows with
    | core.result.Result.Ok rows1 =>
      let s := alloc.vec.Vec.deref inquiry1.case
      let s1 := alloc.vec.Vec.deref x
      let r ←
        seed_engine.firm.account.prover.summarize self.roster self.group.kid s
          rows1 s1
      ok (r, inquiry1)
    | core.result.Result.Err _ =>
      ok (core.result.Result.Err seed_engine.firm.Fault.Order, inquiry1)

/-- [frazil_robust::coordinator::trial::note]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.note
  (found : core.result.Result seed_engine.firm.account.prover.Account
  seed_engine.firm.Fault)
  (accounts : alloc.vec.Vec seed_engine.firm.account.prover.Account)
  (blame : coordinator.Blame) :
  Result ((alloc.vec.Vec seed_engine.firm.account.prover.Account) ×
    coordinator.Blame)
  := do
  match found with
  | core.result.Result.Ok account =>
    let accounts1 ← alloc.vec.Vec.push accounts account
    ok (accounts1, blame)
  | core.result.Result.Err f =>
    match f with
    | seed_engine.firm.Fault.Named set =>
      let i ← lift (blame.named ||| set)
      ok (accounts, { blame with named := i })
    | seed_engine.firm.Fault.Late set =>
      let i ← lift (blame.late ||| set)
      ok (accounts, { blame with late := i })
    | seed_engine.firm.Fault.Order => ok (accounts, blame)

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::summaries]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.Coordinator.summaries_loop.body
  (self : coordinator.Coordinator)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (provers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (inquiry : watch.Inquiry) (blame : coordinator.Blame)
  (accounts : alloc.vec.Vec seed_engine.firm.account.prover.Account) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × watch.Inquiry ×
    coordinator.Blame × (alloc.vec.Vec
    seed_engine.firm.account.prover.Account)) (watch.Inquiry ×
    coordinator.Blame × (alloc.vec.Vec
    seed_engine.firm.account.prover.Account)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inquiry, blame, accounts))
  | some k =>
    let i := alloc.vec.Vec.len provers
    let i1 ← i - 1#usize
    let i2 ← i1 - k
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        provers i2
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) got j
    let (r, inquiry1) ← coordinator.trial.Coordinator.summary self inquiry j o1
    let (accounts1, blame1) ← coordinator.trial.note r accounts blame
    ok (cont (iter1, inquiry1, blame1, accounts1))

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::summaries]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.Coordinator.summaries_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (inquiry : watch.Inquiry)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (provers : alloc.vec.Vec Std.Usize) (blame : coordinator.Blame)
  (accounts : alloc.vec.Vec seed_engine.firm.account.prover.Account) :
  Result (watch.Inquiry × coordinator.Blame × (alloc.vec.Vec
    seed_engine.firm.account.prover.Account))
  := do
  loop
    (fun (iter1, inquiry1, blame1, accounts1) =>
      coordinator.trial.Coordinator.summaries_loop.body self got provers iter1
      inquiry1 blame1 accounts1)
    (iter, inquiry, blame, accounts)

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::summaries]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.summaries
  (self : coordinator.Coordinator) (inquiry : watch.Inquiry)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (((alloc.vec.Vec seed_engine.firm.account.prover.Account) ×
    coordinator.Blame) × watch.Inquiry)
  := do
  let provers ← seed_engine.program.members inquiry.provers
  let blame ← coordinator.Blame.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len provers
  let (inquiry1, blame1, accounts) ←
    coordinator.trial.Coordinator.summaries_loop
      { start := 0#usize, «end» := i } self inquiry got provers blame
      (alloc.vec.Vec.new seed_engine.firm.account.prover.Account)
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut accounts)
  let s1 ← lift (core.slice.Slice.reverse s)
  let accounts1 := deref_mut_back s1
  ok ((accounts1, blame1), inquiry1)

/-- [frazil_robust::coordinator::trial::parts_for]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.parts_for_loop.body
  (accounts : Slice seed_engine.firm.account.prover.Account) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some k =>
    let a ← Slice.index_usize accounts k
    if a.j != l
    then
      let a1 ← Slice.index_usize accounts k
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 a1.tail
      let parts1 ← alloc.vec.Vec.push parts v
      ok (cont (iter1, parts1))
    else ok (cont (iter1, parts))

/-- [frazil_robust::coordinator::trial::parts_for]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.parts_for_loop
  (iter : core.ops.range.Range Std.Usize)
  (accounts : Slice seed_engine.firm.account.prover.Account) (l : Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => coordinator.trial.parts_for_loop.body accounts l
      iter1 parts1)
    (iter, parts)

/-- [frazil_robust::coordinator::trial::parts_for]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.parts_for
  (inquiry : watch.Inquiry)
  (accounts : Slice seed_engine.firm.account.prover.Account) (l : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i ← inquiry.provers >>> l
  let i1 ← lift (i &&& 1#u32)
  let beside ←
    if i1 = 1#u32
    then ok (alloc.vec.Vec.new Std.U8)
    else alloc.vec.CloneVec.clone core.clone.CloneU8 inquiry.beside
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 inquiry.case
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ v, beside ] : Array
      (alloc.vec.Vec Std.U8) 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i2 := Slice.len accounts
  coordinator.trial.parts_for_loop { start := 0#usize, «end» := i2 } accounts l
    ret

/-- [frazil_robust::coordinator::trial::calls]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.calls_loop.body
  (inquiry : watch.Inquiry)
  (accounts : Slice seed_engine.firm.account.prover.Account)
  (holders : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Std.U32) (bodies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (Std.U32 × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («to», bodies))
  | some i =>
    let i1 ← Slice.index_usize holders i
    let parts ← coordinator.trial.parts_for inquiry accounts i1
    let i2 := alloc.vec.Vec.len parts
    if i2 > 2#usize
    then
      let i3 ← Slice.index_usize holders i
      let i4 ← 1#u32 <<< i3
      let to1 ← lift («to» ||| i4)
      let i5 := alloc.vec.Vec.len parts
      let i6 ← lift (UScalar.cast .U8 i5)
      let i7 ← i6 - 2#u8
      let s := alloc.vec.Vec.deref parts
      let v ← letter.join s
      let s1 := alloc.vec.Vec.deref v
      let v1 ← coordinator.led i7 s1
      let bodies1 ← alloc.vec.Vec.push bodies v1
      ok (cont (iter1, to1, bodies1))
    else ok (cont (iter1, «to», bodies))

/-- [frazil_robust::coordinator::trial::calls]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.calls_loop
  (iter : core.ops.range.Range Std.Usize) (inquiry : watch.Inquiry)
  (accounts : Slice seed_engine.firm.account.prover.Account)
  (holders : Slice Std.Usize) («to» : Std.U32)
  (bodies : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (Std.U32 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, to1, bodies1) => coordinator.trial.calls_loop.body inquiry
      accounts holders iter1 to1 bodies1)
    (iter, «to», bodies)

/-- [frazil_robust::coordinator::trial::calls]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.calls
  (inquiry : watch.Inquiry)
  (accounts : Slice seed_engine.firm.account.prover.Account)
  (holders : Slice Std.Usize) :
  Result (Std.U32 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len holders
  coordinator.trial.calls_loop { start := 0#usize, «end» := i } inquiry
    accounts holders 0#u32 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::proved]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.proved
  (self : coordinator.Coordinator) (inquiry : watch.Inquiry)
  («then» : coordinator.trial.Then)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let i ← self.counts.trials + 1#u64
  let b ← watch.Inquiry.whole inquiry
  if b
  then
    let ((accounts, blame), inquiry1) ←
      coordinator.trial.Coordinator.summaries
        { self with counts := { self.counts with trials := i } } inquiry got
    let s := alloc.vec.Vec.deref accounts
    let i1 ← frazil.profile.Profile.all self.group.profile
    let i2 ← lift (~~~ self.named)
    let i3 ← lift (i1 &&& i2)
    let v ← seed_engine.program.members i3
    let s1 := alloc.vec.Vec.deref v
    let («to», bodies) ←
      coordinator.trial.calls { inquiry1 with run := none } s s1
    if «to» = 0#u32
    then
      coordinator.trial.Coordinator.judged
        { self with counts := { self.counts with trials := i } } «then» blame
        0#u32
    else
      let s2 := alloc.vec.Vec.deref bodies
      coordinator.Coordinator.send
        { self with counts := { self.counts with trials := i } }
        (coordinator.Job.Trial
        {
          inquiry := { inquiry1 with run := none },
          accounts := (some accounts),
          blame,
          «then»
        }) «to» letter.ANSWER s2
  else
    let b1 ← coordinator.Blame.Insts.CoreDefaultDefault.default
    coordinator.trial.Coordinator.judged
      { self with counts := { self.counts with trials := i } } «then» b1 0#u32

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::owe_each]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.Coordinator.owe_each_loop.body
  (all : Slice Std.Usize) (kind : Std.U8)
  (bodies : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Slice.index_usize all i
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.U8 × (alloc.vec.Vec Std.U8)))) self.owed i1
    let v1 ← coordinator.body_for bodies i
    let v2 ← alloc.vec.Vec.push v (kind, v1)
    let v3 := index_mut_back v2
    ok (cont (iter1, { self with owed := v3 }))

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::owe_each]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.Coordinator.owe_each_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (all : Slice Std.Usize) (kind : Std.U8)
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.trial.Coordinator.owe_each_loop.body all
      kind bodies iter1 self1)
    (iter, self)

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::owe_each]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.owe_each
  (self : coordinator.Coordinator) (all : Slice Std.Usize) (kind : Std.U8)
  (bodies : Slice (alloc.vec.Vec Std.U8)) :
  Result coordinator.Coordinator
  := do
  let i := Slice.len all
  coordinator.trial.Coordinator.owe_each_loop { start := 0#usize, «end» := i }
    self all kind bodies

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::before]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.Coordinator.before_loop.body
  (before : Slice (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  (all : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let s := alloc.vec.Vec.deref all
    let (i, _) ← Slice.index_usize before k
    let (_, v) ← Slice.index_usize before k
    let s1 := alloc.vec.Vec.deref v
    let self1 ← coordinator.trial.Coordinator.owe_each self s i s1
    ok (cont (iter1, self1))

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::before]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.Coordinator.before_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (before : Slice (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  (all : alloc.vec.Vec Std.Usize) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.trial.Coordinator.before_loop.body
      before all iter1 self1)
    (iter, self)

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::before]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.before
  (self : coordinator.Coordinator) («to» : Std.U32)
  (before : Slice (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))) :
  Result coordinator.Coordinator
  := do
  let all ← seed_engine.program.members «to»
  let i := Slice.len before
  coordinator.trial.Coordinator.before_loop { start := 0#usize, «end» := i }
    self before all

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::summon]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.summon
  (self : coordinator.Coordinator)
  (before : Slice (Std.U8 × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  (inquiry : watch.Inquiry) («then» : coordinator.trial.Then) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 inquiry.ask
  let self1 ← coordinator.trial.Coordinator.before self inquiry.provers before
  let b ← coordinator.Blame.Insts.CoreDefaultDefault.default
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  coordinator.Coordinator.send self1 (coordinator.Job.Trial
    { inquiry, accounts := none, blame := b, «then» }) inquiry.provers
    letter.ACCOUNT s

/-- [frazil_robust::coordinator::trial::others]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.others_loop.body
  (accounts : Slice seed_engine.firm.account.prover.Account) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a ← Slice.index_usize accounts k
    if a.j != l
    then let out1 ← alloc.vec.Vec.push out k
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [frazil_robust::coordinator::trial::others]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.others_loop
  (iter : core.ops.range.Range Std.Usize)
  (accounts : Slice seed_engine.firm.account.prover.Account) (l : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.trial.others_loop.body accounts l iter1
      out1)
    (iter, out)

/-- [frazil_robust::coordinator::trial::others]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.others
  (accounts : Slice seed_engine.firm.account.prover.Account) (l : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len accounts
  coordinator.trial.others_loop { start := 0#usize, «end» := i } accounts l
    (alloc.vec.Vec.new Std.Usize)

/-- [frazil_robust::coordinator::trial::take]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.take_loop.body
  (l : Std.Usize) (theirs : alloc.vec.Vec Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))) (alloc.vec.Vec
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        theirs k
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))) values i
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parts k
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
    let v3 ← alloc.vec.Vec.push v (l, v2)
    let values1 := index_mut_back v3
    ok (cont (iter1, values1))

/-- [frazil_robust::coordinator::trial::take]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.take_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize)
  (values : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))
  (theirs : alloc.vec.Vec Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, values1) => coordinator.trial.take_loop.body l theirs parts
      iter1 values1)
    (iter, values)

/-- [frazil_robust::coordinator::trial::take]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.take
  (accounts : Slice seed_engine.firm.account.prover.Account) (l : Std.Usize)
  (answer : Option (alloc.vec.Vec Std.U8))
  (values : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))
  :
  Result (Bool × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8)))))
  := do
  let theirs ← coordinator.trial.others accounts l
  match answer with
  | none => ok (false, values)
  | some x =>
    let s := alloc.vec.Vec.deref x
    let i := alloc.vec.Vec.len theirs
    let r ← letter.split s i
    match r with
    | core.result.Result.Ok parts =>
      let i1 := alloc.vec.Vec.len parts
      let values1 ←
        coordinator.trial.take_loop { start := 0#usize, «end» := i1 } l values
          theirs parts
      ok (true, values1)
    | core.result.Result.Err _ => ok (false, values)

/-- [frazil_robust::coordinator::trial::exhibit]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.exhibit
  (inquiry : watch.Inquiry) (a : seed_engine.firm.account.prover.Account) :
  Result coordinator.trial.Exhibit
  := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 inquiry.case
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 inquiry.beside
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 a.tail
  let i := alloc.vec.Vec.len a.tail
  let i1 ← i - seed_engine.firm.claims.SIGNATURE_BYTES
  let signature ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      a.tail { start := i1 }
  let s := alloc.vec.Vec.deref a.rings
  let s1 ← lift (Array.to_slice (Std.Array.empty seed_engine.firm.spot.Signed))
  let head ←
    seed_engine.firm.certificate.of_account a.j a.summary signature s s1
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ v, v1, v2 ]))
  let v3 ← letter.join s2
  let s3 := alloc.vec.Vec.deref v3
  let v4 ← coordinator.led 0#u8 s3
  let v5 ←
    alloc.vec.CloneVec.clone seed_engine.program.Ring.Insts.CoreCloneClone
      a.rings
  ok
    {
      body := v4,
      head,
      tag := seed_engine.firm.claims.Tag.Value,
      on := a.summary,
      rings := v5
    }

/-- [frazil_robust::coordinator::trial::formed]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.formed_loop.body
  (rings : Slice seed_engine.program.Ring) (x : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Bool)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some r =>
    let r1 ← Slice.index_usize rings r
    let r2 ← Slice.index_usize rings r
    let i ← seed_engine.program.Ring.bytes r2 1#usize
    let i1 ← «at» + i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) x { start := «at», «end» := i1 }
    let r3 ← seed_engine.store.Data.decode r1 1#usize s
    let b ← core.result.Result.is_ok r3
    let r4 ← Slice.index_usize rings r
    let i2 ← seed_engine.program.Ring.bytes r4 1#usize
    let at1 ← «at» + i2
    ok (cont (iter1, at1, good && b))

/-- [frazil_robust::coordinator::trial::formed]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.formed_loop
  (iter : core.ops.range.Range Std.Usize)
  (rings : Slice seed_engine.program.Ring) (x : Slice Std.U8)
  («at» : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, at1, good1) => coordinator.trial.formed_loop.body rings x
      iter1 at1 good1)
    (iter, «at», good)

/-- [frazil_robust::coordinator::trial::formed]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.formed
  (rings : Slice seed_engine.program.Ring) (x : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len rings
  coordinator.trial.formed_loop { start := 0#usize, «end» := i } rings x
    0#usize true

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::trial::Exhibit}::signed]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Exhibit.signed
  (self : coordinator.trial.Exhibit) (values : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ←
    seed_engine.firm.claims.Tag.Insts.CoreCmpPartialEqTag.eq self.tag
      seed_engine.firm.claims.Tag.Value
  if b
  then
    let i := alloc.vec.Vec.len self.head
    let i1 ← i - 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        self.head i1
    coordinator.led i2 values
  else alloc.slice.Slice.to_vec core.clone.CloneU8 values

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::trial::Exhibit}::entry]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Exhibit.entry
  (self : coordinator.trial.Exhibit) (roster : seed_engine.firm.claims.Roster)
  (l : Std.Usize) (x : Slice Std.U8) :
  Result (Option seed_engine.firm.spot.Signed)
  := do
  let s := alloc.vec.Vec.deref self.rings
  let len ← seed_engine.program.Ring.elements s
  let i := Slice.len x
  let i1 ← len + seed_engine.firm.claims.SIGNATURE_BYTES
  if i != i1
  then ok none
  else
    let s1 := alloc.vec.Vec.deref self.rings
    let b ← coordinator.trial.formed s1 x
    if b
    then
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) x
          { «end» := len }
      let v ← coordinator.trial.Exhibit.signed self s2
      let s3 := alloc.vec.Vec.deref v
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x
          { start := len }
      let b1 ←
        seed_engine.firm.claims.Roster.holds roster self.tag l self.on s3 s4
      if b1
      then
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) x
            { «end» := len }
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
        let s6 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x
            { start := len }
        let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
        ok (some { «by» := l, values := v1, signature := v2 })
      else ok none
    else ok none

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::trial::Exhibit}::put]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Exhibit.put
  (self : coordinator.trial.Exhibit) (roster : seed_engine.firm.claims.Roster)
  (l : Std.Usize) (answer : Option (alloc.vec.Vec Std.U8))
  (whole : alloc.vec.Vec Std.U8) :
  Result (Bool × (alloc.vec.Vec Std.U8))
  := do
  match answer with
  | none => ok (true, whole)
  | some x =>
    let s := alloc.vec.Vec.deref x
    let o ← coordinator.trial.Exhibit.entry self roster l s
    match o with
    | none => ok (false, whole)
    | some entry =>
      let whole1 ← seed_engine.firm.spot.Signed.put entry whole
      ok (true, whole1)

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::decide]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.decide
  (self : coordinator.Coordinator) (inquiry : watch.Inquiry)
  (a : seed_engine.firm.account.prover.Account)
  (values : Slice (Std.Usize × (alloc.vec.Vec Std.U8))) :
  Result ((Std.U32 × Std.U32) × coordinator.Coordinator)
  := do
  let decision ← seed_engine.firm.account.holder.decide self.terms a values
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool
      decision.cleared (some false)
  let (v, c) ←
    if b
    then
      do
      let (v1, b1) ←
        if self.choice.certify
        then
          do
          let e ← coordinator.trial.exhibit inquiry a
          let v2 ← alloc.vec.Vec.push self.docket e
          ok (v2, true)
        else ok (self.docket, false)
      ok (v1, { self.choice with certify := b1 })
    else ok (self.docket, self.choice)
  let b1 ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool
      decision.cleared (some true)
  let i ← lift (UScalar.cast_fromBool .U32 b1)
  let i1 ← i <<< a.j
  ok ((decision.named, i1), { self with docket := v, choice := c })

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::answered]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.Coordinator.answered_loop0.body
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (accounts : alloc.vec.Vec seed_engine.firm.account.prover.Account)
  (holders : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (blame : coordinator.Blame)
  (values : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Blame ×
    (alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))))
    (coordinator.Blame × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (blame, values))
  | some i =>
    let s := alloc.vec.Vec.deref accounts
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        holders i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        holders i
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) got i2
    let (b, values1) ← coordinator.trial.take s i1 o1 values
    if b
    then ok (cont (iter1, blame, values1))
    else
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          holders i
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          holders i
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
          (alloc.vec.Vec Std.U8))) got i4
      let b1 := core.option.Option.is_some o2
      let blame1 ← coordinator.Blame.fault blame i3 b1
      ok (cont (iter1, blame1, values1))

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::answered]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.Coordinator.answered_loop0
  (iter : core.ops.range.Range Std.Usize) (blame : coordinator.Blame)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (accounts : alloc.vec.Vec seed_engine.firm.account.prover.Account)
  (holders : alloc.vec.Vec Std.Usize)
  (values : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))
  :
  Result (coordinator.Blame × (alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
    (alloc.vec.Vec Std.U8)))))
  := do
  loop
    (fun (iter1, blame1, values1) =>
      coordinator.trial.Coordinator.answered_loop0.body got accounts holders
      iter1 blame1 values1)
    (iter, blame, values)

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::answered]: loop body 1:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.Coordinator.answered_loop1.body
  (inquiry : watch.Inquiry)
  (accounts : alloc.vec.Vec seed_engine.firm.account.prover.Account)
  (count : Std.Usize)
  (values : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (blame : coordinator.Blame) (cleared : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × coordinator.Blame × Std.U32)
    (coordinator.Coordinator × coordinator.Blame × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, blame, cleared))
  | some k =>
    let i ← count - 1#usize
    let i1 ← i - k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.firm.account.prover.Account) accounts i1
    let i2 ← count - 1#usize
    let i3 ← i2 - k
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Std.Usize × (alloc.vec.Vec Std.U8)))) values i3
    let s := alloc.vec.Vec.deref v
    let ((i4, i5), self1) ←
      coordinator.trial.Coordinator.decide self inquiry a s
    let i6 ← lift (blame.named ||| i4)
    let cleared1 ← lift (cleared ||| i5)
    ok (cont (iter1, self1, { blame with named := i6 }, cleared1))

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::answered]: loop 1:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.Coordinator.answered_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (blame : coordinator.Blame) (inquiry : watch.Inquiry)
  (accounts : alloc.vec.Vec seed_engine.firm.account.prover.Account)
  (count : Std.Usize) (cleared : Std.U32)
  (values : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))))
  :
  Result (coordinator.Coordinator × coordinator.Blame × Std.U32)
  := do
  loop
    (fun (iter1, self1, blame1, cleared1) =>
      coordinator.trial.Coordinator.answered_loop1.body inquiry accounts count
      values iter1 self1 blame1 cleared1)
    (iter, self, blame, cleared)

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::answered]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.answered
  (self : coordinator.Coordinator)
  (p : (watch.Inquiry × (alloc.vec.Vec
  seed_engine.firm.account.prover.Account))) (blame : coordinator.Blame)
  («then» : coordinator.trial.Then)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let (inquiry, accounts) := p
  let holders ← seed_engine.program.members self.asked
  let count := alloc.vec.Vec.len accounts
  let values ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec (BuiltinClone (Std.Usize ×
      (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec.new (Std.Usize × (alloc.vec.Vec
      Std.U8))) count
  let i := alloc.vec.Vec.len holders
  let (blame1, values1) ←
    coordinator.trial.Coordinator.answered_loop0
      { start := 0#usize, «end» := i } blame got accounts holders values
  let (self1, blame2, cleared) ←
    coordinator.trial.Coordinator.answered_loop1
      { start := 0#usize, «end» := count } self blame1 inquiry accounts count
      0#u32 values1
  coordinator.trial.Coordinator.judged self1 «then» blame2 cleared

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::try_on]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.try_on
  (self : coordinator.Coordinator) (trial : coordinator.trial.Trial)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  match trial.accounts with
  | none =>
    coordinator.trial.Coordinator.proved self trial.inquiry trial.then got
  | some accounts =>
    coordinator.trial.Coordinator.answered self (trial.inquiry, accounts)
      trial.blame trial.then got

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::file]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.Coordinator.file_loop.body
  (g : frazil.key.Group) (request : Slice Std.U8)
  («at» : seed_engine.firm.spot.Spot)
  (claims : alloc.vec.Vec seed_engine.firm.spot.Signed)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec coordinator.trial.Exhibit) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.trial.Exhibit)) (frazil.key.Group × (alloc.vec.Vec
    coordinator.trial.Exhibit)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, v))
  | some i =>
    let v1 ← coordinator.led 1#u8 request
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.firm.spot.Signed) claims i
    let s1 ←
      lift (Array.to_slice (Std.Array.empty seed_engine.firm.spot.Signed))
    let v2 ← seed_engine.firm.certificate.of_key «at» s s1
    let a ← seed_engine.firm.spot.Spot.digest «at» g.setup
    let y ←
      lift (Std.Array.to_slice
        (Array.make 1#usize [ seed_engine.program.Ring.K ] : Array
        seed_engine.program.Ring 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let v3 ←
      alloc.vec.Vec.push v
        ({
           body := v1,
           head := v2,
           tag := seed_engine.firm.claims.Tag.Point,
           on := a,
           rings := ret
         } : coordinator.trial.Exhibit)
    ok (cont (iter1, v3))

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::file]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.Coordinator.file_loop
  (iter : core.ops.range.Range Std.Usize) (g : frazil.key.Group)
  (v : alloc.vec.Vec coordinator.trial.Exhibit) (request : Slice Std.U8)
  («at» : seed_engine.firm.spot.Spot)
  (claims : alloc.vec.Vec seed_engine.firm.spot.Signed) :
  Result (frazil.key.Group × (alloc.vec.Vec coordinator.trial.Exhibit))
  := do
  loop
    (fun (iter1, v1) => coordinator.trial.Coordinator.file_loop.body g request
      «at» claims iter1 v1)
    (iter, v)

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::file]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.file
  (self : coordinator.Coordinator) (request : Slice Std.U8) :
  Result coordinator.Coordinator
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) request { «end» := seed_engine.firm.spot.BYTES }
  let r ← seed_engine.firm.spot.Spot.decode self.terms s
  match r with
  | core.result.Result.Ok «at» =>
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) request
        { start := seed_engine.firm.spot.BYTES }
    let i ← seed_engine.firm.spot.Spot.bytes «at»
    let r1 ← seed_engine.firm.spot.Signed.list s1 i
    match r1 with
    | core.result.Result.Ok claims =>
      let i1 := alloc.vec.Vec.len claims
      let (g, v) ←
        coordinator.trial.Coordinator.file_loop
          { start := 0#usize, «end» := i1 } self.group self.docket request «at»
          claims
      ok { self with group := g, docket := v }
    | core.result.Result.Err _ => ok self
  | core.result.Result.Err _ => ok self

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::sealed]: loop body 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.coordinator.trial.Coordinator.sealed_loop.body
  (self : coordinator.Coordinator) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec Std.U8) (t : seed_engine.firm.claims.Tag)
  (a : Array Std.U8 64#usize) (v2 : alloc.vec.Vec seed_engine.program.Ring)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (whole : alloc.vec.Vec Std.U8)
  (named : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U32) (coordinator.Coordinator × (alloc.vec.Vec Std.U8) ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, whole, named))
  | some l =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        (alloc.vec.Vec Std.U8))) got l
    let (good, whole1) ←
      coordinator.trial.Exhibit.put
        { body := v, head := v1, tag := t, on := a, rings := v2 } self.roster l
        o1 whole
    let i ← lift (UScalar.cast_fromBool .U32 (¬ good))
    let i1 ← i <<< l
    let named1 ← lift (named ||| i1)
    ok (cont (iter1, whole1, named1))

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::sealed]: loop 0:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
@[rust_loop]
def _root_.frazil_robust.coordinator.trial.Coordinator.sealed_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec Std.U8)
  (t : seed_engine.firm.claims.Tag) (a : Array Std.U8 64#usize)
  (v2 : alloc.vec.Vec seed_engine.program.Ring)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8)))
  (whole : alloc.vec.Vec Std.U8) (named : Std.U32) :
  Result (coordinator.Coordinator × (alloc.vec.Vec Std.U8) × Std.U32)
  := do
  loop
    (fun (iter1, whole1, named1) =>
      coordinator.trial.Coordinator.sealed_loop.body self v v1 t a v2 got iter1
      whole1 named1)
    (iter, whole, named)

/-- [frazil_robust::coordinator::trial::{frazil_robust::coordinator::Coordinator}::sealed]:
    Source: 'frazil-robust/src/coordinator/trial.rs' -/
def _root_.frazil_robust.coordinator.trial.Coordinator.sealed
  (self : coordinator.Coordinator) (exhibit : coordinator.trial.Exhibit)
  (got : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let whole ← alloc.vec.CloneVec.clone core.clone.CloneU8 exhibit.head
  let i := alloc.vec.Vec.len got
  let (self1, whole1, named) ←
    coordinator.trial.Coordinator.sealed_loop { start := 0#usize, «end» := i }
      self exhibit.body exhibit.head exhibit.tag exhibit.on exhibit.rings got
      whole 0#u32
  let s := alloc.vec.Vec.deref whole1
  let r ← certificate.judged self1.group self1.terms self1.roster s
  let (v, named1) ←
    match r with
    | core.result.Result.Ok found =>
      do
      let v1 ← alloc.vec.Vec.push self1.certificates (found, whole1)
      let named2 ← lift (named ||| found)
      ok (v1, named2)
    | core.result.Result.Err _ => ok (self1.certificates, named)
  let self2 ←
    coordinator.Coordinator.settle { self1 with certificates := v }
      { named := named1, late := 0#u32 }
  coordinator.Coordinator.next self2

end frazil_robust
