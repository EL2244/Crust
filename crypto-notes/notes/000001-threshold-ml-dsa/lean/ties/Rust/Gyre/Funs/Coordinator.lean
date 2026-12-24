-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.AllocSrcVecMod
import Rust.Gyre.Funs.Check
import Rust.Gyre.Funs.Circuit
import Rust.Gyre.Funs.CoreSrcOption
import Rust.Gyre.Funs.Deal
import Rust.Gyre.Funs.Extension
import Rust.Gyre.Funs.Finish
import Rust.Gyre.Funs.Links
import Rust.Gyre.Funs.Member
import Rust.Gyre.Funs.Message
import Rust.Gyre.Funs.Newcomer
import Rust.Gyre.Funs.Poly
import Rust.Gyre.Funs.Task
import Rust.Gyre.Funs.Wire
import Rust.Gyre.Funs.Work
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::conduct::digests_fit]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.digests_fit_loop.body
  (bytes : Slice Std.U8) («from» : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let i ← k * size
    let i1 ← «from» + i
    let i2 ← k + 1#usize
    let i3 ← i2 * size
    let i4 ← «from» + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i1, «end» := i4 }
    let a ← hash.digest message.OF_GIFT s
    let i5 ← 64#usize * k
    let i6 ← 1#usize + i5
    let a1 ← wire.digest_at bytes i6
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a1
    if b
    then ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre::conduct::digests_fit]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.digests_fit_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («from» : Std.Usize) (size : Std.Usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => conduct.digests_fit_loop.body bytes «from» size iter1
      ok2)
    (iter, ok1)

/-- [gyre::conduct::digests_fit]:
    Source: 'gyre/src/conduct.rs' -/
@[reducible]
def _root_.gyre.conduct.digests_fit
  (bytes : Slice Std.U8) (count : Std.Usize) («from» : Std.Usize)
  (size : Std.Usize) :
  Result Bool
  := do
  conduct.digests_fit_loop { start := 0#usize, «end» := count } bytes «from»
    size true

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::attempts_left]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.attempts_left
  (self : coordinator.Coordinator) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.d
  i - self.first

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::send]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.send
  (self : coordinator.Coordinator) (common : alloc.vec.Vec Std.U8)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (next : coordinator.Stage) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.shape.listed
  let replies ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneArray 64#usize core.clone.CloneU8)) none i
  let v ←
    alloc.vec.Vec.push self.log ({ common, own, replies } : coordinator.Entry)
  ok (coordinator.Event.Continue, { self with stage := next, log := v })

/-- [gyre::coordinator::{impl core::cmp::PartialEq<gyre::coordinator::Stage> for gyre::coordinator::Stage}::eq]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : coordinator.Stage) (other : coordinator.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [gyre::coordinator::{impl core::cmp::PartialEq<gyre::coordinator::Stage> for gyre::coordinator::Stage}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq
  coordinator.Stage coordinator.Stage := {
  eq := coordinator.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Stage.Insts.CoreCmpPartialEqStage
}

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::sign]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.sign_loop0.body
  (approvals : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (message1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message1)
  | some k =>
    let v ← Slice.index_usize approvals k
    let s := alloc.vec.Vec.deref v
    let message2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s
    ok (cont (iter1, message2))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::sign]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.sign_loop0
  (iter : core.ops.range.Range Std.Usize)
  (approvals : Slice (alloc.vec.Vec Std.U8)) (message1 : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message2) => conduct.Coordinator.sign_loop0.body approvals
      iter1 message2)
    (iter, message1)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::sign]: loop body 1:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.sign_loop1.body
  (approvals : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (message1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message1)
  | some k =>
    let v ← Slice.index_usize approvals k
    let s := alloc.vec.Vec.deref v
    let message2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s
    ok (cont (iter1, message2))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::sign]: loop 1:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.sign_loop1
  (iter : core.ops.range.Range Std.Usize)
  (approvals : Slice (alloc.vec.Vec Std.U8)) (message1 : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message2) => conduct.Coordinator.sign_loop1.body approvals
      iter1 message2)
    (iter, message1)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::sign]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.sign
  (self : coordinator.Coordinator) (request : Slice Std.U8)
  (parties : Slice Std.U32) (approvals : Slice (alloc.vec.Vec Std.U8)) :
  Result (Bool × coordinator.Coordinator)
  := do
  match self.task.sharing with
  | none => ok (false, self)
  | some sharing =>
    let b ←
      core.cmp.PartialEq.ne.trait_default
        coordinator.Stage.Insts.CoreCmpPartialEqStage self.stage
        coordinator.Stage.Idle
    if b
    then ok (false, self)
    else
      let i ← conduct.Coordinator.attempts_left self
      if i = 0#usize
      then ok (false, self)
      else
        let i1 := Slice.len parties
        if i1 > 128#usize
        then ok (false, self)
        else
          let b1 ← core.slice.Slice.is_empty parties
          if b1
          then
            let message1 ←
              alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) message.SIGN
            let b2 ← core.slice.Slice.is_empty parties
            if b2
            then
              let i2 := alloc.vec.Vec.len message1
              let «at» ← i2 - 1#usize
              let message2 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1
                  request
              let b3 ← core.slice.Slice.is_empty parties
              if b3
              then
                let a ← online.mu_of sharing.key request
                let a1 ← hash.view self.view message.SIGN request
                let (_, self1) ←
                  coordinator.Coordinator.send
                    {
                      self
                        with
                        view := a1,
                        idle_view := self.view,
                        tried := 0#usize,
                        mu := a
                    } message2 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                    coordinator.Stage.EchoUse
                ok (true, self1)
              else
                let s ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    message2 { start := 1#usize }
                let o ← online.approved_by self.task s
                let b4 ←
                  core.cmp.PartialEq.ne.trait_default
                    (core.option.Option.Insts.CoreCmpPartialEqOption
                    core.cmp.PartialEqUsize) o (some «at»)
                if b4
                then ok (false, self)
                else
                  let a ← online.mu_of sharing.key request
                  let a1 ← hash.view self.view message.SIGN request
                  let (_, self1) ←
                    coordinator.Coordinator.send
                      {
                        self
                          with
                          view := a1,
                          idle_view := self.view,
                          tried := 0#usize,
                          mu := a
                      } message2 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                      coordinator.Stage.EchoUse
                  ok (true, self1)
            else
              let message2 ← wire.put_parties message1 parties
              let i2 := Slice.len approvals
              let message3 ←
                conduct.Coordinator.sign_loop0
                  { start := 0#usize, «end» := i2 } approvals message2
              let i3 := alloc.vec.Vec.len message3
              let «at» ← i3 - 1#usize
              let message4 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message3
                  request
              let b3 ← core.slice.Slice.is_empty parties
              if b3
              then
                let a ← online.mu_of sharing.key request
                let a1 ← hash.view self.view message.SIGN request
                let (_, self1) ←
                  coordinator.Coordinator.send
                    {
                      self
                        with
                        view := a1,
                        idle_view := self.view,
                        tried := 0#usize,
                        mu := a
                    } message4 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                    coordinator.Stage.EchoUse
                ok (true, self1)
              else
                let s ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    message4 { start := 1#usize }
                let o ← online.approved_by self.task s
                let b4 ←
                  core.cmp.PartialEq.ne.trait_default
                    (core.option.Option.Insts.CoreCmpPartialEqOption
                    core.cmp.PartialEqUsize) o (some «at»)
                if b4
                then ok (false, self)
                else
                  let a ← online.mu_of sharing.key request
                  let a1 ← hash.view self.view message.SIGN request
                  let (_, self1) ←
                    coordinator.Coordinator.send
                      {
                        self
                          with
                          view := a1,
                          idle_view := self.view,
                          tried := 0#usize,
                          mu := a
                      } message4 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                      coordinator.Stage.EchoUse
                  ok (true, self1)
          else
            let message1 ←
              alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8)
                message.SIGN_APPROVED
            let b2 ← core.slice.Slice.is_empty parties
            if b2
            then
              let i2 := alloc.vec.Vec.len message1
              let «at» ← i2 - 1#usize
              let message2 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1
                  request
              let b3 ← core.slice.Slice.is_empty parties
              if b3
              then
                let a ← online.mu_of sharing.key request
                let a1 ← hash.view self.view message.SIGN request
                let (_, self1) ←
                  coordinator.Coordinator.send
                    {
                      self
                        with
                        view := a1,
                        idle_view := self.view,
                        tried := 0#usize,
                        mu := a
                    } message2 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                    coordinator.Stage.EchoUse
                ok (true, self1)
              else
                let s ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    message2 { start := 1#usize }
                let o ← online.approved_by self.task s
                let b4 ←
                  core.cmp.PartialEq.ne.trait_default
                    (core.option.Option.Insts.CoreCmpPartialEqOption
                    core.cmp.PartialEqUsize) o (some «at»)
                if b4
                then ok (false, self)
                else
                  let a ← online.mu_of sharing.key request
                  let a1 ← hash.view self.view message.SIGN request
                  let (_, self1) ←
                    coordinator.Coordinator.send
                      {
                        self
                          with
                          view := a1,
                          idle_view := self.view,
                          tried := 0#usize,
                          mu := a
                      } message2 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                      coordinator.Stage.EchoUse
                  ok (true, self1)
            else
              let message2 ← wire.put_parties message1 parties
              let i2 := Slice.len approvals
              let message3 ←
                conduct.Coordinator.sign_loop1
                  { start := 0#usize, «end» := i2 } approvals message2
              let i3 := alloc.vec.Vec.len message3
              let «at» ← i3 - 1#usize
              let message4 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message3
                  request
              let b3 ← core.slice.Slice.is_empty parties
              if b3
              then
                let a ← online.mu_of sharing.key request
                let a1 ← hash.view self.view message.SIGN request
                let (_, self1) ←
                  coordinator.Coordinator.send
                    {
                      self
                        with
                        view := a1,
                        idle_view := self.view,
                        tried := 0#usize,
                        mu := a
                    } message4 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                    coordinator.Stage.EchoUse
                ok (true, self1)
              else
                let s ←
                  alloc.vec.Vec.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    message4 { start := 1#usize }
                let o ← online.approved_by self.task s
                let b4 ←
                  core.cmp.PartialEq.ne.trait_default
                    (core.option.Option.Insts.CoreCmpPartialEqOption
                    core.cmp.PartialEqUsize) o (some «at»)
                if b4
                then ok (false, self)
                else
                  let a ← online.mu_of sharing.key request
                  let a1 ← hash.view self.view message.SIGN request
                  let (_, self1) ←
                    coordinator.Coordinator.send
                      {
                        self
                          with
                          view := a1,
                          idle_view := self.view,
                          tried := 0#usize,
                          mu := a
                      } message4 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                      coordinator.Stage.EchoUse
                  ok (true, self1)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::set_size]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.set_size
  (self : coordinator.Coordinator) : Result Std.Usize := do
  let i ← conduct.Coordinator.attempts_left self
  if i < self.task.at_once
  then conduct.Coordinator.attempts_left self
  else ok self.task.at_once

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::put_tags]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.put_tags_loop.body
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kept : Slice Std.Usize)
  («at» : Std.Usize) (receiver : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (others : alloc.vec.Vec Std.U32)
  (tags : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (others, tags))
  | some k =>
    let i ← Slice.index_usize kept k
    let (sender, _) ← Slice.index_usize answers i
    if sender != receiver
    then
      let skip ← if receiver > sender
                 then ok 1#usize
                 else ok 0#usize
      let others1 ← alloc.vec.Vec.push others sender
      let i1 ← Slice.index_usize kept k
      let (_, v) ← Slice.index_usize answers i1
      let s := alloc.vec.Vec.deref v
      let s1 := alloc.vec.Vec.deref self.members
      let i2 ← wire.place s1 receiver
      let i3 ← i2 - skip
      let i4 ← 32#usize * i3
      let i5 ← «at» + i4
      let a ← wire.seed_at s i5
      let s2 ← lift (Array.to_slice a)
      let tags1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tags s2
      ok (cont (iter1, others1, tags1))
    else ok (cont (iter1, others, tags))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::put_tags]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.put_tags_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kept : Slice Std.Usize)
  («at» : Std.Usize) (receiver : Std.U32) (others : alloc.vec.Vec Std.U32)
  (tags : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, others1, tags1) => coordinator.Coordinator.put_tags_loop.body
      self answers kept «at» receiver iter1 others1 tags1)
    (iter, others, tags)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::put_tags]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.put_tags
  (self : coordinator.Coordinator) (out : alloc.vec.Vec Std.U8)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kept : Slice Std.Usize)
  («at» : Std.Usize) (receiver : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len kept
  let (others, tags) ←
    coordinator.Coordinator.put_tags_loop { start := 0#usize, «end» := i } self
      answers kept «at» receiver (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new
      Std.U8)
  let s := alloc.vec.Vec.deref others
  let out1 ← wire.put_parties out s
  let s1 := alloc.vec.Vec.deref tags
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::fail]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.fail
  (self : coordinator.Coordinator) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  ok (coordinator.Event.Failed, { self with stage := coordinator.Stage.Over })

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::statement]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.statement
  (self : coordinator.Coordinator) (body : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let kind ←
    match self.stage with
    | coordinator.Stage.Dealing => ok message.ON_VOTE
    | coordinator.Stage.Answers => ok message.ON_VOTE
    | coordinator.Stage.Products => ok message.ON_VOTE
    | coordinator.Stage.Folding => ok message.ON_VOTE
    | coordinator.Stage.Last => ok message.ON_VOTE
    | coordinator.Stage.EchoView => ok message.ON_VIEW
    | coordinator.Stage.Ends => ok message.ON_ENDS
    | coordinator.Stage.Idle => ok message.ON_VOTE
    | coordinator.Stage.EchoUse => ok message.ON_USE
    | coordinator.Stage.First => ok message.ON_FIRST
    | coordinator.Stage.Second => ok message.ON_SECOND
    | coordinator.Stage.Third => ok message.ON_THIRD
    | coordinator.Stage.Settle => ok message.ON_VOTE
    | coordinator.Stage.Storing => ok message.ON_VOTE
    | coordinator.Stage.Giving => ok message.ON_VOTE
    | coordinator.Stage.Votes => ok message.ON_VOTE
    | coordinator.Stage.Seeds => ok message.ON_VOTE
    | coordinator.Stage.Over => ok message.ON_VOTE
  let view ←
    if kind = message.ON_VOTE
    then ok (Array.repeat 64#usize 0#u8)
    else ok self.view
  links.Topic.on { kind, session := self.shape.session, view } body

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::note]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.note_loop.body
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kept : Slice Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (senders : alloc.vec.Vec Std.U32)
  (statements : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (Array Std.U8 64#usize))) ((alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (senders, statements))
  | some k =>
    let i ← Slice.index_usize kept k
    let (_, bytes) ← Slice.index_usize answers i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes
        0#usize
    let body ←
      if i1 = message.TAGS
      then ok (Array.repeat 64#usize 0#u8)
      else
        do
        let i2 ← 1#usize + size
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) bytes { start := 1#usize, «end» := i2 }
        hash.digest message.OF_BODY s
    let i2 ← Slice.index_usize kept k
    let (i3, _) ← Slice.index_usize answers i2
    let senders1 ← alloc.vec.Vec.push senders i3
    let a ← coordinator.Coordinator.statement self body
    let statements1 ← alloc.vec.Vec.push statements a
    ok (cont (iter1, senders1, statements1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::note]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.note_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kept : Slice Std.Usize)
  (size : Std.Usize) (senders : alloc.vec.Vec Std.U32)
  (statements : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, senders1, statements1) =>
      coordinator.Coordinator.note_loop.body self answers kept size iter1
      senders1 statements1)
    (iter, senders, statements)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::note]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.note
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kept : Slice Std.Usize)
  (size : Std.Usize) («at» : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let i := Slice.len kept
  let (senders, statements) ←
    coordinator.Coordinator.note_loop { start := 0#usize, «end» := i } self
      answers kept size (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new (Array
      Std.U8 64#usize))
  let i1 := alloc.vec.Vec.len self.log
  ok { self with vouched := { entry := i1, senders, statements, «at» } }

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::name]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.name
  (self : coordinator.Coordinator) (party : Std.U32) :
  Result coordinator.Coordinator
  := do
  let i ← lift (UScalar.cast .Usize party)
  let i1 ← i - 1#usize
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
      self.book.lied i1
  let v := index_mut_back true
  ok { self with book := { self.book with lied := v } }

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::relay]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.relay_loop0.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (kept : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec Std.Usize))
    (coordinator.Coordinator × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, kept))
  | some k =>
    let (_, v) ← Slice.index_usize answers k
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        0#usize
    if i = message.TAGS
    then
      let (_, v1) ← Slice.index_usize answers k
      let i1 := alloc.vec.Vec.len v1
      let i2 := alloc.vec.Vec.len self.members
      let i3 ← i2 - 1#usize
      let i4 ← 32#usize * i3
      let i5 ← 1#usize + i4
      if i1 = i5
      then let kept1 ← alloc.vec.Vec.push kept k
           ok (cont (iter1, self, kept1))
      else
        let (i6, _) ← Slice.index_usize answers k
        let self1 ← coordinator.Coordinator.name self i6
        ok (cont (iter1, self1, kept))
    else
      let (i1, _) ← Slice.index_usize answers k
      let self1 ← coordinator.Coordinator.name self i1
      ok (cont (iter1, self1, kept))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::relay]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.relay_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (kept : alloc.vec.Vec Std.Usize) :
  Result (coordinator.Coordinator × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, self1, kept1) => coordinator.Coordinator.relay_loop0.body
      answers iter1 self1 kept1)
    (iter, self, kept)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::relay]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.relay_loop1.body
  (t : task.Task) (b : coordinator.Book) (s : coordinator.Stage)
  (s1 : deal.Shape) (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec coordinator.Entry) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec Std.Usize) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (s2 : coordinator.Side)
  (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v11 : coordinator.Vouched) (o : Option work.Work) (i1 : Std.Usize)
  (i2 : Std.Usize) (v12 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (i4 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec finish.Challenge) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec finish.Doubt) (a3 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v17 : alloc.vec.Vec Std.U32)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (kept : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done own)
  | some l =>
    let s3 := alloc.vec.Vec.deref kept
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v l
    let out ←
      coordinator.Coordinator.put_tags
        {
          task := t,
          book := b,
          stage := s,
          shape := s1,
          newcomers := i,
          members := v,
          headers := v1,
          seals := v2,
          objections := v3,
          log := v4,
          seen := v5,
          sent := v6,
          away := v7,
          behind := v8,
          view := a,
          idle_view := a1,
          side := s2,
          lacking := v9,
          held := v10,
          vouched := v11,
          shadow := o,
          live := i1,
          left := i2,
          sums := v12,
          request := r,
          d := v13,
          first := i3,
          tried := i4,
          mu := a2,
          challenges := v14,
          psi := v15,
          doubts := v16,
          rho := a3,
          made := o1,
          givers := v17,
          gifts := v18
        } (alloc.vec.Vec.new Std.U8) answers s3 1#usize i5
    let own1 ← alloc.vec.Vec.push own out
    ok (cont (iter1, own1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::relay]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.relay_loop1
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (b : coordinator.Book) (s : coordinator.Stage) (s1 : deal.Shape)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec coordinator.Entry) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec Std.Usize) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (s2 : coordinator.Side)
  (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v11 : coordinator.Vouched) (o : Option work.Work) (i1 : Std.Usize)
  (i2 : Std.Usize) (v12 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (i4 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec finish.Challenge) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec finish.Doubt) (a3 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v17 : alloc.vec.Vec Std.U32)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (kept : alloc.vec.Vec Std.Usize) (own : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, own1) => coordinator.Coordinator.relay_loop1.body t b s s1 i v
      v1 v2 v3 v4 v5 v6 v7 v8 a a1 s2 v9 v10 v11 o i1 i2 v12 r v13 i3 i4 a2 v14
      v15 v16 a3 o1 v17 v18 answers kept iter1 own1)
    (iter, own)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::relay]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.relay
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kind : Std.U8)
  (next : coordinator.Stage) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let i := Slice.len answers
  let (self1, kept) ←
    coordinator.Coordinator.relay_loop0 { start := 0#usize, «end» := i } self
      answers (alloc.vec.Vec.new Std.Usize)
  let i1 := alloc.vec.Vec.len kept
  if i1 < self1.task.committee.t
  then coordinator.Coordinator.fail self1
  else
    let s := alloc.vec.Vec.deref kept
    let self2 ← coordinator.Coordinator.note self1 answers s 0#usize 0#usize
    let self3 ←
      if kind = message.ECHOED
      then
        do
        let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
        let a ← hash.view self2.view message.ECHOED s1
        ok { self2 with view := a }
      else ok self2
    let i2 := alloc.vec.Vec.len self3.members
    let own ←
      coordinator.Coordinator.relay_loop1 { start := 0#usize, «end» := i2 }
        self3.task self3.book self3.stage self3.shape self3.newcomers
        self3.members self3.headers self3.seals self3.objections self3.log
        self3.seen self3.sent self3.away self3.behind self3.view
        self3.idle_view self3.side self3.lacking self3.held self3.vouched
        self3.shadow self3.live self3.left self3.sums self3.request self3.d
        self3.first self3.tried self3.mu self3.challenges self3.psi
        self3.doubts self3.rho self3.made self3.givers self3.gifts answers kept
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ kind ] : Array Std.U8
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    coordinator.Coordinator.send self3 ret own next

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::ask_answers]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.ask_answers_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (message1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message1)
  | some k =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v k
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2
        0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v k
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v3
        1#usize
    let i3 ← lift (UScalar.cast .U32 i2)
    let this ← transport.code i1 i3
    let s := alloc.vec.Vec.deref v1
    let i4 ← wire.place s this
    let i5 := alloc.vec.Vec.len v1
    if i4 < i5
    then
      let v4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) v k
      let s1 := alloc.vec.Vec.deref v4
      let message2 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s1
      ok (cont (iter1, message2))
    else ok (cont (iter1, message1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::ask_answers]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.ask_answers_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v1 : alloc.vec.Vec Std.U32)
  (message1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message2) => coordinator.Coordinator.ask_answers_loop.body v
      v1 iter1 message2)
    (iter, message1)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::ask_answers]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.ask_answers
  (self : coordinator.Coordinator) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ message.OBJECTED ] : Array
      Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := alloc.vec.Vec.len self.book.objections
  let message1 ←
    coordinator.Coordinator.ask_answers_loop { start := 0#usize, «end» := i }
      self.book.objections self.objections ret
  coordinator.Coordinator.send self message1 (alloc.vec.Vec.new (alloc.vec.Vec
    Std.U8)) coordinator.Stage.Answers

/-- [gyre::coordinator::head]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.head (objection : Slice Std.U8) : Result Std.U32 := do
  let i ← Slice.index_usize objection 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← 256#u32 * i1
  let i3 ← Slice.index_usize objection 1#usize
  let i4 ← lift (UScalar.cast .U32 i3)
  i2 + i4

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::file]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.file_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize)
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  if k > 0#usize
  then
    let i ← k - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let s := alloc.vec.Vec.deref v1
    let i1 ← coordinator.head s
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v k
    let s1 := alloc.vec.Vec.deref v2
    let i2 ← coordinator.head s1
    if i1 > i2
    then
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
      let i3 ← k - 1#usize
      let s3 ← core.slice.Slice.swap s2 i3 k
      let k1 ← k - 1#usize
      let v3 := deref_mut_back s3
      ok (cont (v3, k1))
    else ok (done v)
  else ok (done v)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::file]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.file_loop
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (v1, k1) => coordinator.Coordinator.file_loop.body v1 k1)
    (v, k)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::file]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.file
  (self : coordinator.Coordinator) (record : Slice Std.U8) :
  Result coordinator.Coordinator
  := do
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 record
  let v1 ← alloc.vec.Vec.push self.book.objections v
  let i := alloc.vec.Vec.len v1
  let k ← i - 1#usize
  let v2 ← coordinator.Coordinator.file_loop v1 k
  ok { self with book := { self.book with objections := v2 } }

/-- [gyre::coordinator::code_at]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.code_at
  (objections : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result Std.U32
  := do
  let i := Slice.len objections
  if k < i
  then
    let v ← Slice.index_usize objections k
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        0#usize
    let i2 ← lift (UScalar.cast .U32 i1)
    let v1 ← Slice.index_usize objections k
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        1#usize
    let i4 ← lift (UScalar.cast .U32 i3)
    transport.code i2 i4
  else ok 65536#u32

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::unfiled]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.unfiled_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (codes : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let s := alloc.vec.Vec.deref v
    let i ← coordinator.code_at s j
    let i1 ← wire.place codes i
    let i2 := Slice.len codes
    if i1 < i2
    then let count1 ← count - 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::unfiled]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.unfiled_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (codes : Slice Std.U32)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.Coordinator.unfiled_loop.body v codes
      iter1 count1)
    (iter, count)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::unfiled]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.unfiled
  (self : coordinator.Coordinator) (codes : Slice Std.U32) :
  Result Std.Usize
  := do
  let count := Slice.len codes
  let i := alloc.vec.Vec.len self.book.objections
  coordinator.Coordinator.unfiled_loop { start := 0#usize, «end» := i }
    self.book.objections codes count

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections_of]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.objections_of_loop.body
  (s : deal.Shape) (party : Std.U32) (codes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    if ok1
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          codes k
      let i1 ← i / 256#u32
      if i1 = party
      then
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            codes k
        let i3 ← i2 % 256#u32
        let b ← transport.objected s i3 party
        ok (cont (iter1, ¬ b))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections_of]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.objections_of_loop
  (iter : core.ops.range.Range Std.Usize) (s : deal.Shape) (party : Std.U32)
  (codes : alloc.vec.Vec Std.U32) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => coordinator.Coordinator.objections_of_loop.body s
      party codes iter1 ok2)
    (iter, ok1)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections_of]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.objections_of
  (self : coordinator.Coordinator) (party : Std.U32) (bytes : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let s := alloc.vec.Vec.deref self.members
  let o ← transport.objections_at self.task.committee s bytes 1#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val
    let i := alloc.vec.Vec.len val
    let ok1 ←
      coordinator.Coordinator.objections_of_loop
        { start := 0#usize, «end» := i } self.shape party val (¬ b)
    if ok1
    then ok (some val)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U32) residual

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.impl.objections_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (party : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some j =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v j
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        0#usize
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← lift (UScalar.cast_fromBool .Usize (i1 = party))
    let count1 ← count + i2
    ok (cont (iter1, count1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.impl.objections_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (party : Std.U32)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) =>
      coordinator.Coordinator.impl.objections_loop0_loop0.body v party iter1
      count1)
    (iter, count)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections]: loop body 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.impl.objections_loop0_loop1.body
  (bytes : alloc.vec.Vec Std.U8) (codes : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ← j + 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        codes { start := j, «end» := i }
    let i1 ← coordinator.Coordinator.unfiled self s
    if i1 = 1#usize
    then
      let i2 ← transport.OBJECTION_BYTES
      let i3 ← j * i2
      let i4 ← 1#usize + i3
      let i5 ← j + 1#usize
      let i6 ← transport.OBJECTION_BYTES
      let i7 ← i5 * i6
      let i8 ← 1#usize + i7
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          bytes { start := i4, «end» := i8 }
      let self1 ← coordinator.Coordinator.file self s1
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections]: loop 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.impl.objections_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (bytes : alloc.vec.Vec Std.U8) (codes : alloc.vec.Vec Std.U32) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) =>
      coordinator.Coordinator.impl.objections_loop0_loop1.body bytes codes
      iter1 self1)
    (iter, self)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.impl.objections_loop0.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let (party, _) ← Slice.index_usize answers k
    let (_, bytes) ← Slice.index_usize answers k
    let i := alloc.vec.Vec.len self.log
    if i = 2#usize
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          bytes 0#usize
      if i1 = message.OBJECT
      then
        let i2 := alloc.vec.Vec.len self.book.objections
        let count ←
          coordinator.Coordinator.impl.objections_loop0_loop0
            { start := 0#usize, «end» := i2 } self.book.objections party
            0#usize
        let s := alloc.vec.Vec.deref bytes
        let o1 ← coordinator.Coordinator.objections_of self party s
        match o1 with
        | none =>
          let self1 ← coordinator.Coordinator.name self party
          ok (cont (iter1, self1))
        | some codes =>
          let s1 := alloc.vec.Vec.deref codes
          let i3 ← coordinator.Coordinator.unfiled self s1
          let i4 ← count + i3
          if i4 <= self.shape.f
          then
            let i5 := alloc.vec.Vec.len codes
            let self1 ←
              coordinator.Coordinator.impl.objections_loop0_loop1
                { start := 0#usize, «end» := i5 } self bytes codes
            let s2 := alloc.vec.Vec.deref codes
            let v ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU32
                self1.objections s2
            let (e, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                coordinator.Entry) self1.log 1#usize
            let s3 := alloc.vec.Vec.deref self1.shape.listed
            let i6 ← wire.place s3 party
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option (Array Std.U8 64#usize))) e.replies i6
            let v1 := index_mut_back1 none
            let v2 := index_mut_back { e with replies := v1 }
            ok (cont (iter1, { self1 with objections := v, log := v2 }))
          else
            let self1 ← coordinator.Coordinator.name self party
            ok (cont (iter1, self1))
      else ok (cont (iter1, self))
    else ok (cont (iter1, self))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.impl.objections_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.impl.objections_loop0.body
      answers iter1 self1)
    (iter, self)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::objections]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.impl.objections
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (Bool × coordinator.Coordinator)
  := do
  let i := Slice.len answers
  let self1 ←
    coordinator.Coordinator.impl.objections_loop0
      { start := 0#usize, «end» := i } self answers
  let i1 := alloc.vec.Vec.len self1.log
  if i1 = 2#usize
  then let b ← alloc.vec.Vec.is_empty Global self1.objections
       ok (¬ b, self1)
  else ok (false, self1)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::vote]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.vote
  (self : coordinator.Coordinator) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ message.VOTE ] : Array
      Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  coordinator.Coordinator.send
    { self with vouched := { self.vouched with entry := 0#usize } } ret
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) coordinator.Stage.Votes

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::echoes]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.echoes_loop.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (complaint : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done complaint)
  | some k =>
    if complaint
    then ok (cont (iter1, true))
    else
      let (_, v) ← Slice.index_usize answers k
      let i := alloc.vec.Vec.len v
      if i = 1#usize
      then
        let (_, v1) ← Slice.index_usize answers k
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
            0#usize
        ok (cont (iter1, i1 = message.COMPLAINT))
      else ok (cont (iter1, false))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::echoes]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.echoes_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (complaint : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, complaint1) => coordinator.Coordinator.echoes_loop.body
      answers iter1 complaint1)
    (iter, complaint)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::echoes]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.echoes
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (next : coordinator.Stage) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let i := Slice.len answers
  let complaint ←
    coordinator.Coordinator.echoes_loop { start := 0#usize, «end» := i }
      answers false
  let (b, self1) ← coordinator.Coordinator.impl.objections self answers
  if b
  then coordinator.Coordinator.ask_answers self1
  else
    if complaint
    then
      let b1 ←
        coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self1.stage
          coordinator.Stage.EchoView
      if b1
      then coordinator.Coordinator.vote self1
      else coordinator.Coordinator.relay self1 answers message.ECHOED next
    else coordinator.Coordinator.relay self1 answers message.ECHOED next

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::strike]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.strike_loop.body
  (b : coordinator.Book) (s : deal.Shape) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec coordinator.Entry) (v2 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v3 : alloc.vec.Vec Std.Usize)
  (v4 : alloc.vec.Vec Bool) (left : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Bool) × Std.Usize) (coordinator.Book ×
    deal.Shape × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Bool) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (b, s, v3, v4, left))
  | some k =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
    let s1 := alloc.vec.Vec.deref s.listed
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
    let i1 ← wire.place s1 i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v3
        i1
    let i3 := alloc.vec.Vec.len v1
    let (v5, v6, iter2) ←
      if i2 = i3
      then
        do
        let (i4, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) v3 i1
        let i5 ← i4 - 1#usize
        let b1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v4
            i1
        let (v7, b2) ←
          if b1
          then let v8 := index_mut_back i5
               ok (v8, true)
          else
            do
            let s2 := alloc.vec.Vec.deref v2
            let i6 ← wire.place s2 party
            let i7 := alloc.vec.Vec.len v2
            let v8 := index_mut_back i5
            ok (v8, decide (i6 = i7))
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            v4 i1
        let v8 := index_mut_back1 b2
        ok (v7, v8, iter1)
      else ok (v3, v4, iter1)
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v6 i1
    if b1
    then ok (cont (iter2, v5, v6, left))
    else
      let i4 ← lift (UScalar.cast .Usize party)
      let i5 ← i4 - 1#usize
      let b2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) 
          b.lied i5
      if b2
      then ok (cont (iter2, v5, v6, left))
      else let left1 ← left + 1#usize
           ok (cont (iter2, v5, v6, left1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::strike]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.strike_loop
  (iter : core.ops.range.Range Std.Usize) (b : coordinator.Book)
  (s : deal.Shape) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec coordinator.Entry) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Bool) (v4 : alloc.vec.Vec Std.U32) (left : Std.Usize) :
  Result (coordinator.Book × deal.Shape × (alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Bool) × Std.Usize)
  := do
  loop
    (fun (iter1, v5, v6, left1) => coordinator.Coordinator.strike_loop.body b s
      v v1 v4 iter1 v5 v6 left1)
    (iter, v2, v3, left)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::strike]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.strike
  (self : coordinator.Coordinator) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.members
  let (b, s, v, v1, left) ←
    coordinator.Coordinator.strike_loop { start := 0#usize, «end» := i }
      self.book self.shape self.members self.log self.sent self.behind
      self.lacking 0#usize
  if left < self.task.committee.t
  then
    coordinator.Coordinator.fail
      { self with book := b, shape := s, sent := v, behind := v1 }
  else
    let (_, v2) ← alloc.vec.Vec.pop Global self.log
    ok (coordinator.Event.Declined,
      {
        self
          with
          book := b,
          stage := coordinator.Stage.Idle,
          shape := s,
          log := v2,
          sent := v,
          behind := v1,
          view := self.idle_view
      })

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::gift_holds]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.gift_holds
  (self : coordinator.Coordinator) (giver : Std.U32) (bytes : Slice Std.U8) :
  Result Bool
  := do
  let size ← newcomer.parcel_len
  let i ← 64#usize * self.newcomers
  let i1 ← 1#usize + i
  let «from» ← i1 + task.ID_SIG_BYTES
  let i2 ← Slice.index_usize bytes 0#usize
  if i2 != message.GIVE
  then ok false
  else
    let i3 := Slice.len bytes
    let i4 ← self.newcomers * size
    let i5 ← «from» + i4
    if i3 != i5
    then ok false
    else
      let «name» ← task.Task.name self.task
      let i6 ← 64#usize * self.newcomers
      let «end» ← 1#usize + i6
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := 1#usize, «end» }
      let what ← online.give_statement «name» self.shape.session self.view s
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «end», «end» := «from» }
      let b ←
        task.Committee.signed self.task.committee giver message.GIVEN what s1
      if b
      then conduct.digests_fit bytes self.newcomers «from» size
      else ok false

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::given]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.given_loop.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let (i, _) ← Slice.index_usize answers k
    let (_, v) ← Slice.index_usize answers k
    let s := alloc.vec.Vec.deref v
    let b ← conduct.Coordinator.gift_holds self i s
    if b
    then
      let (i1, _) ← Slice.index_usize answers k
      let v1 ← alloc.vec.Vec.push self.givers i1
      let (_, v2) ← Slice.index_usize answers k
      let v3 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v2
      let v4 ← alloc.vec.Vec.push self.gifts v3
      ok (cont (iter1, { self with givers := v1, gifts := v4 }))
    else
      let (i1, _) ← Slice.index_usize answers k
      let self1 ← coordinator.Coordinator.name self i1
      ok (cont (iter1, self1))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::given]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.given_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => conduct.Coordinator.given_loop.body answers iter1
      self1)
    (iter, self)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::given]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.given
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let i := Slice.len answers
  let self1 ←
    conduct.Coordinator.given_loop { start := 0#usize, «end» := i } self
      answers
  let i1 := alloc.vec.Vec.len self1.givers
  let i2 ← 2#usize * self1.shape.f
  if i1 <= i2
  then
    ok (coordinator.Event.Failed,
      { self1 with stage := coordinator.Stage.Over })
  else
    ok (coordinator.Event.Gifts,
      { self1 with stage := coordinator.Stage.Over })

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::certified]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.certified
  (self : coordinator.Coordinator) (party : Std.U32)
  (what : Array Std.U8 64#usize) (bytes : Slice Std.U8) :
  Result Bool
  := do
  let i ← Slice.index_usize bytes 0#usize
  if i = message.DONE
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
        { start := 1#usize }
    task.Committee.signed self.task.committee party message.CERTIFICATE what s
  else ok false

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::stored]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.stored_loop.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (what : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) (parties : alloc.vec.Vec Std.U32)
  (receipts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (coordinator.Coordinator × (alloc.vec.Vec Std.U32)
    × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, parties, receipts))
  | some k =>
    let (party, _) ← Slice.index_usize answers k
    let (_, bytes) ← Slice.index_usize answers k
    let s := alloc.vec.Vec.deref bytes
    let b ← conduct.Coordinator.certified self party what s
    if b
    then
      let parties1 ← alloc.vec.Vec.push parties party
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) bytes { start := 1#usize }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
      let receipts1 ← alloc.vec.Vec.push receipts v
      ok (cont (iter1, self, parties1, receipts1))
    else
      let i := alloc.vec.Vec.len bytes
      if i != 1#usize
      then
        let self1 ← coordinator.Coordinator.name self party
        ok (cont (iter1, self1, parties, receipts))
      else
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            bytes 0#usize
        if i1 != message.DONE
        then
          let self1 ← coordinator.Coordinator.name self party
          ok (cont (iter1, self1, parties, receipts))
        else ok (cont (iter1, self, parties, receipts))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::stored]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.stored_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (what : Array Std.U8 64#usize) (parties : alloc.vec.Vec Std.U32)
  (receipts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, self1, parties1, receipts1) =>
      conduct.Coordinator.stored_loop.body answers what iter1 self1 parties1
      receipts1)
    (iter, self, parties, receipts)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::stored]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.stored
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.made
  match o with
  | none => coordinator.Coordinator.fail { self with made := o1 }
  | some key =>
    let sharing ← task.Sharing.made self.shape.session self.view key
    let a ← task.Task.name self.task
    let what ← task.Sharing.certificate sharing a
    let i := Slice.len answers
    let (self1, parties, receipts) ←
      conduct.Coordinator.stored_loop { start := 0#usize, «end» := i }
        { self with made := o1 } answers what (alloc.vec.Vec.new Std.U32)
        (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    let i1 := alloc.vec.Vec.len parties
    if i1 < self1.task.committee.t
    then
      ok (coordinator.Event.Failed,
        { self1 with stage := coordinator.Stage.Over })
    else
      ok (coordinator.Event.Key sharing parties receipts,
        { self1 with stage := coordinator.Stage.Over })

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::decoded]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.decoded_loop0.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kind : Std.U8)
  (n : Std.Usize) (tags : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) (parties : alloc.vec.Vec Std.U32)
  (vectors : alloc.vec.Vec field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    field.Shares)) (coordinator.Coordinator × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec field.Shares)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, parties, vectors))
  | some k =>
    let (_, bytes) ← Slice.index_usize answers k
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes
        0#usize
    if i = kind
    then
      let i1 := alloc.vec.Vec.len bytes
      let i2 ← wire.packed_len n
      let i3 ← 1#usize + i2
      let i4 ← i3 + tags
      if i1 = i4
      then
        let s := alloc.vec.Vec.deref bytes
        let o1 ← wire.unpack s 1#usize n
        match o1 with
        | none =>
          let (i5, _) ← Slice.index_usize answers k
          let self1 ← coordinator.Coordinator.name self i5
          ok (cont (iter1, self1, parties, vectors))
        | some v =>
          let (i5, _) ← Slice.index_usize answers k
          let parties1 ← alloc.vec.Vec.push parties i5
          let vectors1 ← alloc.vec.Vec.push vectors v
          ok (cont (iter1, self, parties1, vectors1))
      else
        let (i5, _) ← Slice.index_usize answers k
        let self1 ← coordinator.Coordinator.name self i5
        ok (cont (iter1, self1, parties, vectors))
    else
      let (i1, _) ← Slice.index_usize answers k
      let self1 ← coordinator.Coordinator.name self i1
      ok (cont (iter1, self1, parties, vectors))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::decoded]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.decoded_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kind : Std.U8)
  (n : Std.Usize) (tags : Std.Usize) (parties : alloc.vec.Vec Std.U32)
  (vectors : alloc.vec.Vec field.Shares) :
  Result (coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    field.Shares))
  := do
  loop
    (fun (iter1, self1, parties1, vectors1) =>
      coordinator.Coordinator.decoded_loop0.body answers kind n tags iter1
      self1 parties1 vectors1)
    (iter, self, parties, vectors)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::decoded]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.decoded_loop1.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (good : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let s := alloc.vec.Vec.deref good
    let (i, _) ← Slice.index_usize answers k
    let i1 ← wire.place s i
    let i2 := alloc.vec.Vec.len good
    if i1 = i2
    then
      let (i3, _) ← Slice.index_usize answers k
      let self1 ← coordinator.Coordinator.name self i3
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::decoded]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.decoded_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (good : alloc.vec.Vec Std.U32) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.decoded_loop1.body answers
      good iter1 self1)
    (iter, self)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::decoded]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.decoded
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (kind : Std.U8)
  (n : Std.Usize) (tags : Std.Usize) :
  Result ((Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec field.Shares))) ×
    coordinator.Coordinator)
  := do
  let i := Slice.len answers
  let (self1, parties, vectors) ←
    coordinator.Coordinator.decoded_loop0 { start := 0#usize, «end» := i } self
      answers kind n tags (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new
      field.Shares)
  let o ← poly.decode parties vectors self1.shape.f n
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (good, _) := val
    let i1 := Slice.len answers
    let self2 ←
      coordinator.Coordinator.decoded_loop1 { start := 0#usize, «end» := i1 }
        self1 answers good
    ok (some val, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec field.Shares)) residual
    ok (o1, self1)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::open]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.open_loop0.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (good : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some k =>
    let s := alloc.vec.Vec.deref good
    let (i, _) ← Slice.index_usize answers k
    let i1 ← wire.place s i
    let i2 := alloc.vec.Vec.len good
    if i1 < i2
    then let kept1 ← alloc.vec.Vec.push kept k
         ok (cont (iter1, kept1))
    else ok (cont (iter1, kept))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::open]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.open_loop0
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (good : alloc.vec.Vec Std.U32) (kept : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, kept1) => coordinator.Coordinator.open_loop0.body answers good
      iter1 kept1)
    (iter, kept)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::open]: loop body 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.open_loop1_loop0.body
  (v : alloc.vec.Vec Std.U32)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (n : Std.Usize)
  (f : Std.Usize) (good : alloc.vec.Vec Std.U32)
  (kept : alloc.vec.Vec Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (base : alloc.vec.Vec Std.U32)
  (shares : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (base, shares))
  | some k =>
    let i := alloc.vec.Vec.len base
    if i < f
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          good k
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v l
      if i1 != i2
      then
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            good k
        let base1 ← alloc.vec.Vec.push base i3
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            kept k
        let (_, v1) ← Slice.index_usize answers i4
        let i5 ← wire.packed_len n
        let i6 ← 1#usize + i5
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v1 { start := 1#usize, «end» := i6 }
        let shares1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 shares s
        ok (cont (iter1, base1, shares1))
      else ok (cont (iter1, base, shares))
    else ok (cont (iter1, base, shares))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::open]: loop 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.open_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (n : Std.Usize)
  (f : Std.Usize) (good : alloc.vec.Vec Std.U32)
  (kept : alloc.vec.Vec Std.Usize) (l : Std.Usize)
  (base : alloc.vec.Vec Std.U32) (shares : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, base1, shares1) =>
      coordinator.Coordinator.open_loop1_loop0.body v answers n f good kept l
      iter1 base1 shares1)
    (iter, base, shares)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::open]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.open_loop1.body
  (t : task.Task) (b : coordinator.Book) (s : coordinator.Stage)
  (s1 : deal.Shape) (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec coordinator.Entry) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec Std.Usize) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (s2 : coordinator.Side)
  (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v11 : coordinator.Vouched) (o : Option work.Work) (i1 : Std.Usize)
  (i2 : Std.Usize) (v12 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (i4 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec finish.Challenge) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec finish.Doubt) (a3 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v17 : alloc.vec.Vec Std.U32)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (n : Std.Usize)
  (f : Std.Usize) (good : alloc.vec.Vec Std.U32)
  (kept : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done own)
  | some l =>
    let i5 ← f + 1#usize
    let (base, shares) ←
      coordinator.Coordinator.open_loop1_loop0
        { start := 0#usize, «end» := i5 } v answers n f good kept l
        (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U8)
    let s3 := alloc.vec.Vec.deref base
    let out ← wire.put_parties (alloc.vec.Vec.new Std.U8) s3
    let s4 := alloc.vec.Vec.deref shares
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
    let s5 := alloc.vec.Vec.deref kept
    let i6 ← wire.packed_len n
    let i7 ← 1#usize + i6
    let i8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v l
    let out2 ←
      coordinator.Coordinator.put_tags
        {
          task := t,
          book := b,
          stage := s,
          shape := s1,
          newcomers := i,
          members := v,
          headers := v1,
          seals := v2,
          objections := v3,
          log := v4,
          seen := v5,
          sent := v6,
          away := v7,
          behind := v8,
          view := a,
          idle_view := a1,
          side := s2,
          lacking := v9,
          held := v10,
          vouched := v11,
          shadow := o,
          live := i1,
          left := i2,
          sums := v12,
          request := r,
          d := v13,
          first := i3,
          tried := i4,
          mu := a2,
          challenges := v14,
          psi := v15,
          doubts := v16,
          rho := a3,
          made := o1,
          givers := v17,
          gifts := v18
        } out1 answers s5 i7 i8
    let own1 ← alloc.vec.Vec.push own out2
    ok (cont (iter1, own1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::open]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.open_loop1
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (b : coordinator.Book) (s : coordinator.Stage) (s1 : deal.Shape)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec coordinator.Entry) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec Std.Usize) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (s2 : coordinator.Side)
  (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v11 : coordinator.Vouched) (o : Option work.Work) (i1 : Std.Usize)
  (i2 : Std.Usize) (v12 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (i4 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec finish.Challenge) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec finish.Doubt) (a3 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v17 : alloc.vec.Vec Std.U32)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (n : Std.Usize)
  (f : Std.Usize) (good : alloc.vec.Vec Std.U32)
  (kept : alloc.vec.Vec Std.Usize) (own : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, own1) => coordinator.Coordinator.open_loop1.body t b s s1 i v
      v1 v2 v3 v4 v5 v6 v7 v8 a a1 s2 v9 v10 v11 o i1 i2 v12 r v13 i3 i4 a2 v14
      v15 v16 a3 o1 v17 v18 answers n f good kept iter1 own1)
    (iter, own)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::open]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.open
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (n : Std.Usize) :
  Result ((Option ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))) × coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.members
  let i1 ← i - 1#usize
  let i2 ← 32#usize * i1
  let (o, self1) ←
    coordinator.Coordinator.decoded self answers message.SHARES n i2
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (good, vectors) := val
    let i3 := Slice.len answers
    let kept ←
      coordinator.Coordinator.open_loop0 { start := 0#usize, «end» := i3 }
        answers good (alloc.vec.Vec.new Std.Usize)
    let i4 := alloc.vec.Vec.len self1.members
    let own ←
      coordinator.Coordinator.open_loop1 { start := 0#usize, «end» := i4 }
        self1.task self1.book self1.stage self1.shape self1.newcomers
        self1.members self1.headers self1.seals self1.objections self1.log
        self1.seen self1.sent self1.away self1.behind self1.view
        self1.idle_view self1.side self1.lacking self1.held self1.vouched
        self1.shadow self1.live self1.left self1.sums self1.request self1.d
        self1.first self1.tried self1.mu self1.challenges self1.psi
        self1.doubts self1.rho self1.made self1.givers self1.gifts answers n
        self.shape.f good kept (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    let s := alloc.vec.Vec.deref kept
    let i5 ← wire.packed_len n
    let i6 ← 1#usize + self.shape.f
    let i7 ← wire.packed_len n
    let i8 ← self.shape.f * i7
    let i9 ← i6 + i8
    let self2 ← coordinator.Coordinator.note self1 answers s i5 i9
    let i10 ← self.shape.f + 1#usize
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) good { «end» := i10 }
    let v ← poly.weights s1 0#u32
    let s2 := alloc.vec.Vec.deref v
    let s3 := alloc.vec.Vec.deref vectors
    let s4 ← poly.combine s2 s3 n
    let values ← alloc.vec.CloneVec.clone core.clone.CloneU32 s4
    let s5 := alloc.vec.Vec.deref values
    let v1 ← wire.packed s5
    let s6 := alloc.vec.Vec.deref v1
    let a ← hash.view self2.view message.OPENED s6
    ok (some (values, own), { self2 with view := a })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
        residual
    ok (o1, self1)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::public_vector]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.public_vector
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let (o, self1) ← coordinator.Coordinator.open self answers circuit.N2
  match o with
  | none => coordinator.Coordinator.fail self1
  | some p =>
    let (t, own) := p
    let s := alloc.vec.Vec.deref t
    let o1 ← finish.Key.new self1.rho s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] : Array
        Std.U8 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    coordinator.Coordinator.send { self1 with made := o1 } ret own
      coordinator.Stage.Storing

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::signature]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.signature
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let wide ←
    circuit.Form.Insts.CoreCmpPartialEqForm.eq self.task.form circuit.Form.Wide
  let n ← if wide
          then ok circuit.N1
          else finish.MASK_VALUES
  let (o, self1) ←
    coordinator.Coordinator.decoded self answers message.MASK n 0#usize
  match o with
  | none => coordinator.Coordinator.fail self1
  | some p =>
    let (good, vectors) := p
    let i ← self.shape.f + 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U32) good { «end» := i }
    let v ← poly.weights s 0#u32
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref vectors
    let mask ← poly.combine s1 s2 n
    let (o1, made) ←
      match self1.task.sharing with
      | none => ok (none, none)
      | some sharing =>
        do
        let o2 ←
          if wide
          then
            do
            let d ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                finish.Doubt) self1.doubts 0#usize
            let c ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                finish.Challenge) self1.challenges 0#usize
            let s3 := alloc.vec.Vec.deref mask
            finish.Doubt.signature d sharing.key c s3
          else
            do
            let c ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                finish.Challenge) self1.challenges 0#usize
            let s3 := alloc.vec.Vec.deref self1.psi
            let s4 := alloc.vec.Vec.deref mask
            finish.signature sharing.key c s3 s4
        ok (self1.task.sharing, o2)
    let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a ← hash.view self1.view message.SIGNED s3
    match made with
    | none =>
      coordinator.Coordinator.fail
        {
          self1
            with
            task := { self1.task with sharing := o1 },
            stage := coordinator.Stage.Idle,
            view := a
        }
    | some sig =>
      ok (coordinator.Event.Signature sig self1.tried,
        {
          self1
            with
            task := { self1.task with sharing := o1 },
            stage := coordinator.Stage.Idle,
            view := a
        })

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::verdict]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.verdict
  (self : coordinator.Coordinator) (chosen : Std.Usize)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let size ← conduct.Coordinator.set_size self
  let i ← self.first + size
  let i1 ← self.tried + size
  if chosen < size
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.challenges)
    let s1 ← core.slice.Slice.swap s 0#usize chosen
    let v := deref_mut_back s1
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] : Array
        Std.U8 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    coordinator.Coordinator.send
      { self with first := i, tried := i1, challenges := v } ret own
      coordinator.Stage.Settle
  else
    let i2 ←
      conduct.Coordinator.attempts_left { self with first := i, tried := i1 }
    if i2 > 0#usize
    then
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] : Array
          Std.U8 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      coordinator.Coordinator.send { self with first := i, tried := i1 } ret
        own coordinator.Stage.First
    else
      ok (coordinator.Event.Exhausted i1,
        { self with stage := coordinator.Stage.Over, first := i, tried := i1 })

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::band]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.band
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let s := alloc.vec.Vec.deref self.doubts
  let i ← online.band_values s
  let (o, self1) ← coordinator.Coordinator.open self answers i
  match o with
  | none => coordinator.Coordinator.fail self1
  | some p =>
    let (values, own) := p
    let s1 := alloc.vec.Vec.deref self1.doubts
    let s2 := alloc.vec.Vec.deref values
    let chosen ← online.first_cleared s1 s2
    let i1 := alloc.vec.Vec.len self1.doubts
    let v ←
      if chosen < i1
      then
        do
        let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self1.doubts)
        let s4 ← core.slice.Slice.swap s3 0#usize chosen
        ok (deref_mut_back s4)
      else ok self1.doubts
    conduct.Coordinator.verdict { self1 with doubts := v } chosen own

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::responses]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.responses_loop.body
  (sharing : task.Sharing) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (i : Std.Usize) (v1 : alloc.vec.Vec finish.Challenge)
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v2 : alloc.vec.Vec finish.Doubt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    finish.Doubt)) (task.Sharing × (alloc.vec.Vec finish.Doubt)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sharing, v2))
  | some k =>
    let i1 ← finish.RESPONSE_VALUES
    let i2 ← k * i1
    let i3 ← k + 1#usize
    let i4 ← finish.RESPONSE_VALUES
    let i5 ← i3 * i4
    let psi ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        values { start := i2, «end» := i5 }
    let c ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        finish.Challenge) v1 k
    let i6 ← i + k
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v i6
    let s := alloc.vec.Vec.deref v3
    let d ← finish.Doubt.new sharing.key c s psi
    let v4 ← alloc.vec.Vec.push v2 d
    ok (cont (iter1, v4))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::responses]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.responses_loop
  (iter : core.ops.range.Range Std.Usize) (sharing : task.Sharing)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i : Std.Usize)
  (v1 : alloc.vec.Vec finish.Challenge) (v2 : alloc.vec.Vec finish.Doubt)
  (values : alloc.vec.Vec Std.U32) :
  Result (task.Sharing × (alloc.vec.Vec finish.Doubt))
  := do
  loop
    (fun (iter1, v3) => conduct.Coordinator.responses_loop.body sharing v i v1
      values iter1 v3)
    (iter, v2)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::responses]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.responses
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let size ← conduct.Coordinator.set_size self
  let i ← finish.RESPONSE_VALUES
  let i1 ← size * i
  let (o, self1) ← coordinator.Coordinator.open self answers i1
  match o with
  | none => coordinator.Coordinator.fail self1
  | some p =>
    let (values, own) := p
    match self1.task.sharing with
    | none => coordinator.Coordinator.fail self1
    | some sharing =>
      let b ←
        circuit.Form.Insts.CoreCmpPartialEqForm.eq self1.task.form
          circuit.Form.Wide
      if b
      then
        let (sharing1, v) ←
          conduct.Coordinator.responses_loop
            { start := 0#usize, «end» := size } sharing self1.d self1.first
            self1.challenges (alloc.vec.Vec.new finish.Doubt) values
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] :
            Array Std.U8 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        coordinator.Coordinator.send
          {
            self1
              with
              task := { self1.task with sharing := (some sharing1) },
              doubts := v
          } ret own coordinator.Stage.Third
      else
        let s := alloc.vec.Vec.deref self1.challenges
        let s1 := alloc.vec.Vec.deref values
        let chosen ← online.first_accepted sharing.key s s1
        let v ←
          if chosen < size
          then
            do
            let i2 ← finish.RESPONSE_VALUES
            let i3 ← chosen * i2
            let i4 ← chosen + 1#usize
            let i5 ← finish.RESPONSE_VALUES
            let i6 ← i4 * i5
            let s2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                Std.U32) values { start := i3, «end» := i6 }
            alloc.slice.Slice.to_vec core.clone.CloneU32 s2
          else ok self1.psi
        conduct.Coordinator.verdict { self1 with psi := v } chosen own

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::first_opening]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.first_opening_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (values : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec finish.Challenge)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    finish.Challenge)) (alloc.vec.Vec finish.Challenge))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some k =>
    let i1 ← k * finish.DIGIT_VALUES
    let i2 ← k + 1#usize
    let i3 ← i2 * finish.DIGIT_VALUES
    let digits ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        values { start := i1, «end» := i3 }
    let i4 ← i + k
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v i4
    let s := alloc.vec.Vec.deref v2
    let c ← finish.challenge a s digits
    let v3 ← alloc.vec.Vec.push v1 c
    ok (cont (iter1, v3))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::first_opening]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.first_opening_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec finish.Challenge)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec finish.Challenge)
  := do
  loop
    (fun (iter1, v2) => conduct.Coordinator.first_opening_loop.body v i a
      values iter1 v2)
    (iter, v1)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::first_opening]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.first_opening
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let signing ←
    task.Kind.Insts.CoreCmpPartialEqKind.eq self.task.kind task.Kind.Sign
  let n ←
    if signing
    then do
         let i ← conduct.Coordinator.set_size self
         i * finish.DIGIT_VALUES
    else ok 16#usize
  let (o, self1) ← coordinator.Coordinator.open self answers n
  match o with
  | none => coordinator.Coordinator.fail self1
  | some p =>
    let (values, own) := p
    if signing
    then
      let i ←
        conduct.Coordinator.set_size
          { self1 with challenges := (alloc.vec.Vec.new finish.Challenge) }
      let v ←
        conduct.Coordinator.first_opening_loop { start := 0#usize, «end» := i }
          self1.d self1.first self1.mu (alloc.vec.Vec.new finish.Challenge)
          values
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] : Array
          Std.U8 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      coordinator.Coordinator.send { self1 with challenges := v } ret own
        coordinator.Stage.Second
    else
      let s := alloc.vec.Vec.deref values
      let a ← finish.seed_of s
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] : Array
          Std.U8 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      coordinator.Coordinator.send { self1 with rho := a } ret own
        coordinator.Stage.Second

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::in_use]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.in_use
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let signing ←
    task.Kind.Insts.CoreCmpPartialEqKind.eq self.task.kind task.Kind.Sign
  match self.stage with
  | coordinator.Stage.Dealing => coordinator.Coordinator.fail self
  | coordinator.Stage.Answers => coordinator.Coordinator.fail self
  | coordinator.Stage.Products => coordinator.Coordinator.fail self
  | coordinator.Stage.Folding => coordinator.Coordinator.fail self
  | coordinator.Stage.Last => coordinator.Coordinator.fail self
  | coordinator.Stage.EchoView => coordinator.Coordinator.fail self
  | coordinator.Stage.Ends => coordinator.Coordinator.fail self
  | coordinator.Stage.Idle => coordinator.Coordinator.fail self
  | coordinator.Stage.EchoUse =>
    if signing
    then
      let i := Slice.len answers
      if i < self.task.committee.t
      then coordinator.Coordinator.strike self
      else
        let b ←
          task.Kind.Insts.CoreCmpPartialEqKind.eq self.task.kind
            task.Kind.Reshare
        let next ←
          if b
          then ok coordinator.Stage.Giving
          else ok coordinator.Stage.First
        coordinator.Coordinator.echoes self answers next
    else
      let b ←
        task.Kind.Insts.CoreCmpPartialEqKind.eq self.task.kind
          task.Kind.Reshare
      let next ←
        if b
        then ok coordinator.Stage.Giving
        else ok coordinator.Stage.First
      coordinator.Coordinator.echoes self answers next
  | coordinator.Stage.First => conduct.Coordinator.first_opening self answers
  | coordinator.Stage.Second =>
    if signing
    then conduct.Coordinator.responses self answers
    else conduct.Coordinator.public_vector self answers
  | coordinator.Stage.Third => conduct.Coordinator.band self answers
  | coordinator.Stage.Settle => conduct.Coordinator.signature self answers
  | coordinator.Stage.Storing => conduct.Coordinator.stored self answers
  | coordinator.Stage.Giving => conduct.Coordinator.given self answers
  | coordinator.Stage.Votes => coordinator.Coordinator.fail self
  | coordinator.Stage.Seeds => coordinator.Coordinator.fail self
  | coordinator.Stage.Over => coordinator.Coordinator.fail self

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::gift_head]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.gift_head
  (self : coordinator.Coordinator) (count : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice self.shape.session)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice self.view)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      self.givers { «end» := count }
  wire.put_parties out1 s2

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::gifts]: loop body 1:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.gifts_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (size : Std.Usize) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (message1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done message1)
  | some g =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v g
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := 1#usize, «end» := «from» }
    let message2 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message1 s
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v g
    let i ← k * size
    let i1 ← «from» + i
    let i2 ← k + 1#usize
    let i3 ← i2 * size
    let i4 ← «from» + i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v2 { start := i1, «end» := i4 }
    let message3 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 message2 s1
    ok (cont (iter1, message3))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::gifts]: loop 1:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.gifts_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (size : Std.Usize) (k : Std.Usize) (message1 : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, message2) => conduct.Coordinator.gifts_loop0_loop0.body v
      «from» size k iter1 message2)
    (iter, message1)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::gifts]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.gifts_loop0.body
  (t : task.Task) (b : coordinator.Book) (s : coordinator.Stage)
  (s1 : deal.Shape) (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec coordinator.Entry) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec Std.Usize) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (s2 : coordinator.Side)
  (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v11 : coordinator.Vouched) (o : Option work.Work) (i1 : Std.Usize)
  (i2 : Std.Usize) (v12 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (i4 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec finish.Challenge) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec finish.Doubt) (a3 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v17 : alloc.vec.Vec Std.U32)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.U32 ×
    (alloc.vec.Vec Std.U8))))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some k =>
    let i5 := alloc.vec.Vec.len v17
    let message1 ←
      conduct.Coordinator.gift_head
        {
          task := t,
          book := b,
          stage := s,
          shape := s1,
          newcomers := i,
          members := v,
          headers := v1,
          seals := v2,
          objections := v3,
          log := v4,
          seen := v5,
          sent := v6,
          away := v7,
          behind := v8,
          view := a,
          idle_view := a1,
          side := s2,
          lacking := v9,
          held := v10,
          vouched := v11,
          shadow := o,
          live := i1,
          left := i2,
          sums := v12,
          request := r,
          d := v13,
          first := i3,
          tried := i4,
          mu := a2,
          challenges := v14,
          psi := v15,
          doubts := v16,
          rho := a3,
          made := o1,
          givers := v17,
          gifts := v18
        } i5
    let i6 := alloc.vec.Vec.len v17
    let message2 ←
      conduct.Coordinator.gifts_loop0_loop0 { start := 0#usize, «end» := i6 }
        v18 «from» size k message1
    let i7 ← lift (UScalar.cast .U32 k)
    let i8 ← i7 + 1#u32
    let out1 ← alloc.vec.Vec.push out (i8, message2)
    ok (cont (iter1, out1))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::gifts]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.gifts_loop0
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (b : coordinator.Book) (s : coordinator.Stage) (s1 : deal.Shape)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec coordinator.Entry) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec Std.Usize) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (s2 : coordinator.Side)
  (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v11 : coordinator.Vouched) (o : Option work.Work) (i1 : Std.Usize)
  (i2 : Std.Usize) (v12 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (i4 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec finish.Challenge) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec finish.Doubt) (a3 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v17 : alloc.vec.Vec Std.U32)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  (size : Std.Usize) (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => conduct.Coordinator.gifts_loop0.body t b s s1 i v v1
      v2 v3 v4 v5 v6 v7 v8 a a1 s2 v9 v10 v11 o i1 i2 v12 r v13 i3 i4 a2 v14
      v15 v16 a3 o1 v17 v18 «from» size iter1 out1)
    (iter, out)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::gifts]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.gifts
  (self : coordinator.Coordinator) :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  := do
  let i ← 64#usize * self.newcomers
  let i1 ← 1#usize + i
  let «from» ← i1 + task.ID_SIG_BYTES
  let size ← newcomer.parcel_len
  conduct.Coordinator.gifts_loop0 { start := 0#usize, «end» := self.newcomers }
    self.task self.book self.stage self.shape self.newcomers self.members
    self.headers self.seals self.objections self.log self.seen self.sent
    self.away self.behind self.view self.idle_view self.side self.lacking
    self.held self.vouched self.shadow self.live self.left self.sums
    self.request self.d self.first self.tried self.mu self.challenges 
    self.psi self.doubts self.rho self.made self.givers self.gifts «from» size
    (alloc.vec.Vec.new (Std.U32 × (alloc.vec.Vec Std.U8)))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::erasure_proof]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.erasure_proof_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v g
    let i1 ← 64#usize * i
    let i2 ← 1#usize + i1
    let i3 ← i2 + task.ID_SIG_BYTES
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := 1#usize, «end» := i3 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::erasure_proof]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.erasure_proof_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => conduct.Coordinator.erasure_proof_loop0.body i v
      iter1 out1)
    (iter, out)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::erasure_proof]: loop body 1:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.erasure_proof_loop1.body
  (receipts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize receipts i
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::erasure_proof]: loop 1:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.erasure_proof_loop1
  (iter : core.ops.range.Range Std.Usize)
  (receipts : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => conduct.Coordinator.erasure_proof_loop1.body receipts
      iter1 out1)
    (iter, out)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::erasure_proof]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.erasure_proof
  (self : coordinator.Coordinator) (receipts : Slice (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len self.givers
  let i1 ← 2#usize * self.shape.f
  if i <= i1
  then ok none
  else
    let i2 ← self.shape.f + 1#usize
    let out ← conduct.Coordinator.gift_head self i2
    let i3 ← self.shape.f + 1#usize
    let out1 ←
      conduct.Coordinator.erasure_proof_loop0 { start := 0#usize, «end» := i3 }
        self.newcomers self.gifts out
    let i4 := Slice.len receipts
    let out2 ←
      conduct.Coordinator.erasure_proof_loop1 { start := 0#usize, «end» := i4 }
        receipts out1
    ok (some out2)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::frame]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.frame
  (self : coordinator.Coordinator) (out : alloc.vec.Vec Std.U8) (k : Std.Usize)
  (party : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let entry ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      coordinator.Entry) self.log k
  let b ← alloc.vec.Vec.is_empty Global entry.own
  let own ←
    if b
    then ok (Array.to_slice (Std.Array.empty Std.U8))
    else
      do
      let s := alloc.vec.Vec.deref self.members
      let i ← wire.place s party
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) entry.own i
      ok (alloc.vec.Vec.deref v)
  let i ← lift (UScalar.cast .U32 k)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let i1 := alloc.vec.Vec.len entry.common
  let i2 := Slice.len own
  let i3 ← i1 + i2
  let i4 ← lift (UScalar.cast .U32 i3)
  let a1 ← lift (core.num.U32.to_le_bytes i4)
  let s1 ← lift (Array.to_slice a1)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 := alloc.vec.Vec.deref entry.common
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 own

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::faithful]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.faithful_loop.body
  (t : task.Task) (b : coordinator.Book) (s : coordinator.Stage)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec coordinator.Entry) (v8 : alloc.vec.Vec Std.Usize)
  (v9 : alloc.vec.Vec Std.Usize) (v10 : alloc.vec.Vec Bool)
  (v11 : alloc.vec.Vec Bool) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (s1 : coordinator.Side)
  (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v14 : coordinator.Vouched) (o : Option work.Work) (i3 : Std.Usize)
  (i4 : Std.Usize) (v15 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v16 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i5 : Std.Usize)
  (i6 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v17 : alloc.vec.Vec finish.Challenge) (v18 : alloc.vec.Vec Std.U32)
  (v19 : alloc.vec.Vec finish.Doubt) (a4 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v20 : alloc.vec.Vec Std.U32)
  (v21 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (party : Std.U32)
  (i7 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (member1 : member.Member) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × member.Member × Bool)
    Bool)
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done ok1)
  | some k =>
    let delivery ←
      coordinator.Coordinator.frame
        {
          task := t,
          book := b,
          stage := s,
          shape :=
            {
              session := a,
              listed := v,
              spare := v1,
              objections := v2,
              f := i,
              len := i1
            },
          newcomers := i2,
          members := v3,
          headers := v4,
          seals := v5,
          objections := v6,
          log := v7,
          seen := v8,
          sent := v9,
          away := v10,
          behind := v11,
          view := a1,
          idle_view := a2,
          side := s1,
          lacking := v12,
          held := v13,
          vouched := v14,
          shadow := o,
          live := i3,
          left := i4,
          sums := v15,
          request := r,
          d := v16,
          first := i5,
          tried := i6,
          mu := a3,
          challenges := v17,
          psi := v18,
          doubts := v19,
          rho := a4,
          made := o1,
          givers := v20,
          gifts := v21
        } (alloc.vec.Vec.new Std.U8) k party
    let s2 := alloc.vec.Vec.deref delivery
    let (answer, member2) ← member.Member.step member1 none s2
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Entry) v7 k
    let o3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option (Array
        Std.U8 64#usize))) e.replies i7
    match o3 with
    | none => ok (cont (iter1, member2, ok1))
    | some recorded =>
      match answer with
      | core.result.Result.Ok bytes =>
        if ok1
        then
          let s3 := alloc.vec.Vec.deref bytes
          let a5 ← hash.digest message.OF_REPLY s3
          let ok2 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a5
              recorded
          ok (cont (iter1, member2, ok2))
        else ok (cont (iter1, member2, false))
      | core.result.Result.Err _ => ok (cont (iter1, member2, false))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::faithful]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.faithful_loop
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (b : coordinator.Book) (s : coordinator.Stage) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec coordinator.Entry) (v8 : alloc.vec.Vec Std.Usize)
  (v9 : alloc.vec.Vec Std.Usize) (v10 : alloc.vec.Vec Bool)
  (v11 : alloc.vec.Vec Bool) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (s1 : coordinator.Side)
  (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v14 : coordinator.Vouched) (o : Option work.Work) (i3 : Std.Usize)
  (i4 : Std.Usize) (v15 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v16 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i5 : Std.Usize)
  (i6 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v17 : alloc.vec.Vec finish.Challenge) (v18 : alloc.vec.Vec Std.U32)
  (v19 : alloc.vec.Vec finish.Doubt) (a4 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v20 : alloc.vec.Vec Std.U32)
  (v21 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (member1 : member.Member)
  (party : Std.U32) (i7 : Std.Usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, member2, ok2) => conduct.Coordinator.faithful_loop.body t b s
      a v v1 v2 i i1 i2 v3 v4 v5 v6 v7 v8 v9 v10 v11 a1 a2 s1 v12 v13 v14 o i3
      i4 v15 r v16 i5 i6 a3 v17 v18 v19 a4 o1 v20 v21 party i7 iter1 member2
      ok2)
    (iter, member1, ok1)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::faithful]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.faithful
  (self : coordinator.Coordinator) (member1 : member.Member) (party : Std.U32)
  :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.shape.listed
  let i ← wire.place s party
  let i1 := alloc.vec.Vec.len self.log
  let i2 ← i1 - 2#usize
  conduct.Coordinator.faithful_loop { start := 1#usize, «end» := i2 } 
    self.task self.book self.stage self.shape.session self.shape.listed
    self.shape.spare self.shape.objections self.shape.f self.shape.len
    self.newcomers self.members self.headers self.seals self.objections
    self.log self.seen self.sent self.away self.behind self.view self.idle_view
    self.side self.lacking self.held self.vouched self.shadow self.live
    self.left self.sums self.request self.d self.first self.tried self.mu
    self.challenges self.psi self.doubts self.rho self.made self.givers
    self.gifts member1 party i true

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::answered_truly]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.answered_truly
  (self : coordinator.Coordinator) (party : Std.U32)
  (seed : Array Std.U8 32#usize) :
  Result Bool
  := do
  let b ← alloc.vec.Vec.is_empty Global self.objections
  if b
  then ok true
  else
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ message.ANSWER ] : Array
        Std.U8 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let s := alloc.vec.Vec.deref self.objections
    let ret1 ← transport.put_answers ret self.shape party seed s
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Entry) self.log 2#usize
    let s1 := alloc.vec.Vec.deref self.shape.listed
    let i ← wire.place s1 party
    let o ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option (Array
        Std.U8 64#usize))) e.replies i
    match o with
    | none => ok true
    | some recorded =>
      let s2 := alloc.vec.Vec.deref ret1
      let a ← hash.digest message.OF_REPLY s2
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a recorded

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::dealt_again]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.dealt_again_loop.body
  (self : coordinator.Coordinator) (k : Std.Usize)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize)
  (found : Option (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Array Std.U8
    32#usize))) (coordinator.Coordinator × (Option (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, found))
  | some j =>
    let (_, bytes) ← Slice.index_usize answers j
    let (i, _) ← Slice.index_usize answers j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.members k
    if i = i1
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          bytes 0#usize
      if i2 = message.SEED
      then
        let i3 := alloc.vec.Vec.len bytes
        if i3 = 33#usize
        then
          let s := alloc.vec.Vec.deref bytes
          let a ← wire.seed_at s 1#usize
          ok (cont (iter1, some a))
        else ok (cont (iter1, found))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::dealt_again]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.dealt_again_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (k : Std.Usize) (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (found : Option (Array Std.U8 32#usize)) :
  Result (coordinator.Coordinator × (Option (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, found1) => conduct.Coordinator.dealt_again_loop.body self k
      answers iter1 found1)
    (iter, found)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::dealt_again]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.dealt_again
  (self : coordinator.Coordinator) (k : Std.Usize)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (Option (deal.Dealing × (Array Std.U8 32#usize)))
  := do
  let i := Slice.len answers
  let (self1, found) ←
    conduct.Coordinator.dealt_again_loop { start := 0#usize, «end» := i } self
      k answers none
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch found
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self1.members k
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self1.seals k
    let s := alloc.vec.Vec.deref v
    let v1 ← transport.seals_again self1.shape party val s
    let s1 := alloc.vec.Vec.deref v1
    let dealing ← deal.deal self1.shape party val s1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self1.headers k
    let b ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 dealing.header
        v2
    if b
    then
      let b1 ← conduct.Coordinator.answered_truly self1 party val
      if b1
      then
        ok (some ({ dealing with parcels := (alloc.vec.Vec.new Std.U8) }, val))
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (deal.Dealing × (Array Std.U8 32#usize)) residual

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::missed]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.missed_loop.body
  (party : Std.U32) (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (answered : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done answered)
  | some j =>
    if answered
    then ok (cont (iter1, true))
    else let (i, _) ← Slice.index_usize answers j
         ok (cont (iter1, i = party))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::missed]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.missed_loop
  (iter : core.ops.range.Range Std.Usize) (party : Std.U32)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) (answered : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, answered1) => conduct.Coordinator.missed_loop.body party
      answers iter1 answered1)
    (iter, answered)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::missed]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.missed
  (self : coordinator.Coordinator) (party : Std.U32)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result coordinator.Coordinator
  := do
  let i := Slice.len answers
  let answered ←
    conduct.Coordinator.missed_loop { start := 0#usize, «end» := i } party
      answers false
  if answered
  then coordinator.Coordinator.name self party
  else
    let i1 ← lift (UScalar.cast .Usize party)
    let i2 ← i1 - 1#usize
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.book.gone i2
    if b
    then ok self
    else
      let i3 ← lift (UScalar.cast .Usize party)
      let i4 ← i3 - 1#usize
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.book.silent i4
      let v := index_mut_back true
      ok { self with book := { self.book with silent := v } }

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::replay]: loop body 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.replay_loop0.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (members : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator) (dealings : alloc.vec.Vec deal.Dealing)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec deal.Dealing) × (alloc.vec.Vec
    (Array Std.U8 32#usize))) (coordinator.Coordinator × (alloc.vec.Vec
    deal.Dealing) × (alloc.vec.Vec (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, dealings, seeds))
  | some k =>
    let o1 ← conduct.Coordinator.dealt_again self k answers
    match o1 with
    | none =>
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          members k
      let self1 ← conduct.Coordinator.missed self i answers
      ok (cont (iter1, self1, dealings, seeds))
    | some p =>
      let (dealing, seed) := p
      let dealings1 ← alloc.vec.Vec.push dealings dealing
      let seeds1 ← alloc.vec.Vec.push seeds seed
      ok (cont (iter1, self, dealings1, seeds1))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::replay]: loop 0:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.replay_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (members : alloc.vec.Vec Std.U32) (dealings : alloc.vec.Vec deal.Dealing)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (coordinator.Coordinator × (alloc.vec.Vec deal.Dealing) ×
    (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, self1, dealings1, seeds1) =>
      conduct.Coordinator.replay_loop0.body answers members iter1 self1
      dealings1 seeds1)
    (iter, self, dealings, seeds)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::replay]: loop body 1:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.replay_loop1.body
  (dealings : alloc.vec.Vec deal.Dealing)
  (iter : core.ops.range.Range Std.Usize)
  (links1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done links1)
  | some k =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice deal.Dealing)
        dealings k
    let v ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 32#usize
        core.clone.CloneU8) d.links
    let links2 ← alloc.vec.Vec.push links1 v
    ok (cont (iter1, links2))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::replay]: loop 1:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.replay_loop1
  (iter : core.ops.range.Range Std.Usize)
  (dealings : alloc.vec.Vec deal.Dealing)
  (links1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, links2) => conduct.Coordinator.replay_loop1.body dealings
      iter1 links2)
    (iter, links1)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::replay]: loop body 3:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.replay_loop2_loop0.body
  (self : coordinator.Coordinator)
  (links1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (party : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (received : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (coordinator.Coordinator × (alloc.vec.Vec (Array Std.U8
    32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, received))
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.U8 32#usize))) links1 j
    let s := alloc.vec.Vec.deref self.shape.listed
    let i ← wire.place s party
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let received1 ← alloc.vec.Vec.push received a
    ok (cont (iter1, received1))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::replay]: loop 3:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.replay_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (links1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (party : Std.U32) (received : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (coordinator.Coordinator × (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, received1) => conduct.Coordinator.replay_loop2_loop0.body self
      links1 party iter1 received1)
    (iter, received)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::replay]: loop body 2:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop_body]
def _root_.gyre.conduct.Coordinator.replay_loop2.body
  (members : alloc.vec.Vec Std.U32)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize))
  (links1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize)))
  (dealings : alloc.vec.Vec deal.Dealing) (self : coordinator.Coordinator) :
  Result (ControlFlow ((alloc.vec.Vec deal.Dealing) × coordinator.Coordinator)
    coordinator.Coordinator)
  := do
  let (o, dealings1) ← alloc.vec.Vec.pop Global dealings
  match o with
  | none => ok (done self)
  | some dealing =>
    let i := alloc.vec.Vec.len dealings1
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        members i
    let i1 := alloc.vec.Vec.len members
    let (self1, received) ←
      conduct.Coordinator.replay_loop2_loop0 { start := 0#usize, «end» := i1 }
        self links1 party (alloc.vec.Vec.new (Array Std.U8 32#usize))
    let i2 := alloc.vec.Vec.len dealings1
    let seed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) seeds i2
    let t ← task.Task.Insts.CoreCloneClone.clone self1.task
    let s ← deal.Shape.Insts.CoreCloneClone.clone self1.shape
    let member1 ← member.Member.replay t party s seed dealing received
    let b ← conduct.Coordinator.faithful self1 member1 party
    if b
    then ok (cont (dealings1, self1))
    else
      let self2 ← coordinator.Coordinator.name self1 party
      ok (cont (dealings1, self2))

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::replay]: loop 2:
    Source: 'gyre/src/conduct.rs' -/
@[rust_loop]
def _root_.gyre.conduct.Coordinator.replay_loop2
  (dealings : alloc.vec.Vec deal.Dealing) (self : coordinator.Coordinator)
  (members : alloc.vec.Vec Std.U32)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize))
  (links1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (dealings1, self1) => conduct.Coordinator.replay_loop2.body members
      seeds links1 dealings1 self1)
    (dealings, self)

/-- [gyre::conduct::{gyre::coordinator::Coordinator}::replay]:
    Source: 'gyre/src/conduct.rs' -/
def _root_.gyre.conduct.Coordinator.replay
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let members ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.members
  let i := alloc.vec.Vec.len members
  let (self1, dealings, seeds) ←
    conduct.Coordinator.replay_loop0 { start := 0#usize, «end» := i } self
      answers members (alloc.vec.Vec.new deal.Dealing) (alloc.vec.Vec.new
      (Array Std.U8 32#usize))
  let i1 := alloc.vec.Vec.len dealings
  let i2 := alloc.vec.Vec.len members
  if i1 = i2
  then
    let i3 := alloc.vec.Vec.len members
    let links1 ←
      conduct.Coordinator.replay_loop1 { start := 0#usize, «end» := i3 }
        dealings (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U8 32#usize)))
    let self2 ←
      conduct.Coordinator.replay_loop2 dealings self1 members seeds links1
    coordinator.Coordinator.fail self2
  else coordinator.Coordinator.fail self1

/-- [gyre::coordinator::{impl core::clone::Clone for gyre::coordinator::Book}::clone]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Book.Insts.CoreCloneClone.clone
  (self : coordinator.Book) : Result coordinator.Book := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.record
  let i ← lift (core.clone.impls.CloneUsize.clone self.f)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneBool self.lied
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneBool self.silent
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneBool self.gone
  let v3 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8)
      self.objections
  ok
    {
      record := a,
      f := i,
      lied := v,
      silent := v1,
      gone := v2,
      objections := v3
    }

/-- Trait implementation: [gyre::coordinator::{impl core::clone::Clone for gyre::coordinator::Book}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Book.Insts.CoreCloneClone : core.clone.Clone coordinator.Book
  := {
  clone := coordinator.Book.Insts.CoreCloneClone.clone
}

/-- [gyre::coordinator::{impl core::fmt::Debug for gyre::coordinator::Book}::fmt]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Book.Insts.CoreFmtDebug.fmt
  (self : coordinator.Book) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn :=
    Dyn.mk _ (Array.Insts.CoreFmtDebug 64#usize core.fmt.DebugU8) self.record
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.f
  let dyn2 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugBool) self.lied
  let dyn3 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugBool) self.silent
  let dyn4 := Dyn.mk _ (core.fmt.DebugVec core.fmt.DebugBool) self.gone
  let dyn5 :=
    Dyn.mk _ (core.fmt.DebugShared (core.fmt.DebugVec (core.fmt.DebugVec
      core.fmt.DebugU8))) self.objections
  let values :=
    Array.to_slice (Array.make 6#usize [ dyn, dyn1, dyn2, dyn3, dyn4, dyn5 ])
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [
        Rust.toStr "record", Rust.toStr "f", Rust.toStr "lied", Rust.toStr "silent", Rust.toStr "gone",
        Rust.toStr "objections"
        ]))
  core.fmt.Formatter.debug_struct_fields_finish f (Rust.toStr "Book") s values

/-- Trait implementation: [gyre::coordinator::{impl core::fmt::Debug for gyre::coordinator::Book}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Book.Insts.CoreFmtDebug : core.fmt.Debug coordinator.Book := {
  fmt := coordinator.Book.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [gyre::coordinator::{impl core::marker::StructuralPartialEq for gyre::coordinator::Book}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Book.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Book := {
}

/-- [gyre::coordinator::{impl core::cmp::PartialEq<gyre::coordinator::Book> for gyre::coordinator::Book}::eq]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Book.Insts.CoreCmpPartialEqBook.eq
  (self : coordinator.Book) (other : coordinator.Book) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.record
      other.record
  if b
  then
    if self.f = other.f
    then
      let b1 ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqBool self.lied
          other.lied
      if b1
      then
        let b2 ←
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqBool
            self.silent other.silent
        if b2
        then
          let b3 ←
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqBool
              self.gone other.gone
          if b3
          then
            alloc.vec.partial_eq.PartialEqVec.eq (core.cmp.PartialEqVec
              core.cmp.PartialEqU8) self.objections other.objections
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [gyre::coordinator::{impl core::cmp::PartialEq<gyre::coordinator::Book> for gyre::coordinator::Book}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Book.Insts.CoreCmpPartialEqBook : core.cmp.PartialEq
  coordinator.Book coordinator.Book := {
  eq := coordinator.Book.Insts.CoreCmpPartialEqBook.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Book.Insts.CoreCmpPartialEqBook
}

/-- [gyre::coordinator::{impl core::cmp::Eq for gyre::coordinator::Book}::assert_fields_are_eq]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Book.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Book) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre::coordinator::{impl core::cmp::Eq for gyre::coordinator::Book}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Book.Insts.CoreCmpEq : core.cmp.Eq coordinator.Book := {
  partialEqInst := coordinator.Book.Insts.CoreCmpPartialEqBook
  assert_fields_are_eq := coordinator.Book.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre::coordinator::{gyre::coordinator::Book}::new]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Book.new
  (record : Array Std.U8 64#usize) (n : Std.Usize) (f : Std.Usize) :
  Result coordinator.Book
  := do
  let none1 ← alloc.vec.from_elem core.clone.CloneBool false n
  let lied ← alloc.vec.CloneVec.clone core.clone.CloneBool none1
  let silent ← alloc.vec.CloneVec.clone core.clone.CloneBool none1
  ok
    {
      record,
      f,
      lied,
      silent,
      gone := none1,
      objections := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    }

/-- [gyre::coordinator::rises]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.rises
  (objections : Slice (alloc.vec.Vec Std.U8)) (k : Std.Usize) :
  Result Bool
  := do
  let v ← Slice.index_usize objections k
  let i := alloc.vec.Vec.len v
  let i1 ← transport.OBJECTION_BYTES
  if i != i1
  then ok false
  else
    if k = 0#usize
    then ok true
    else
      let i2 ← k - 1#usize
      let v1 ← Slice.index_usize objections i2
      let i3 := alloc.vec.Vec.len v1
      let i4 ← transport.OBJECTION_BYTES
      if i3 = i4
      then
        let i5 ← k - 1#usize
        let i6 ← coordinator.code_at objections i5
        let i7 ← coordinator.code_at objections k
        ok (i6 < i7)
      else ok false

/-- [gyre::coordinator::{gyre::coordinator::Book}::fits]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Book.fits_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let s := alloc.vec.Vec.deref v
    let b ← coordinator.rises s k
    if b
    then ok (cont (iter1, ok1))
    else ok (cont (iter1, false))

/-- [gyre::coordinator::{gyre::coordinator::Book}::fits]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Book.fits_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => coordinator.Book.fits_loop.body v iter1 ok2)
    (iter, ok1)

/-- [gyre::coordinator::{gyre::coordinator::Book}::fits]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Book.fits
  (self : coordinator.Book) (n : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.lied
  let ok1 : Bool ←
    if i = n
    then
      let i1 := alloc.vec.Vec.len self.silent
      if i1 = n
      then let i2 := alloc.vec.Vec.len self.gone
           ok (i2 = n)
      else ok false
    else ok false
  let i1 := alloc.vec.Vec.len self.objections
  coordinator.Book.fits_loop { start := 0#usize, «end» := i1 } self.objections
    ok1

/-- [gyre::coordinator::{gyre::coordinator::Book}::beside]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Book.beside
  (self : coordinator.Book) (other : coordinator.Book) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 other.record
      self.record
  if b
  then
    if other.f = self.f
    then let i := alloc.vec.Vec.len self.lied
         coordinator.Book.fits other i
    else ok false
  else ok false

/-- [gyre::coordinator::made_by]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.made_by_loop.body
  (objections : Slice (alloc.vec.Vec Std.U8)) (party : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let v ← Slice.index_usize objections k
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        0#usize
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← lift (UScalar.cast_fromBool .Usize (i1 = party))
    let count1 ← count + i2
    ok (cont (iter1, count1))

/-- [gyre::coordinator::made_by]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.made_by_loop
  (iter : core.ops.range.Range Std.Usize)
  (objections : Slice (alloc.vec.Vec Std.U8)) (party : Std.Usize)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.made_by_loop.body objections party
      iter1 count1)
    (iter, count)

/-- [gyre::coordinator::made_by]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.made_by
  (objections : Slice (alloc.vec.Vec Std.U8)) (party : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len objections
  coordinator.made_by_loop { start := 0#usize, «end» := i } objections party
    0#usize

/-- [gyre::coordinator::{gyre::coordinator::Book}::take_in]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Book.take_in_loop0.body
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (v1 : alloc.vec.Vec Bool) (v2 : alloc.vec.Vec Bool)
  (other : coordinator.Book) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (alloc.vec.Vec Bool) × (alloc.vec.Vec Bool) × coordinator.Book)
    ((alloc.vec.Vec Bool) × (alloc.vec.Vec Bool) × (alloc.vec.Vec Bool) ×
    coordinator.Book))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2, other))
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v i
    let (other1, b1) ←
      if b
      then ok (other, true)
      else
        do
        let b2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
            other.lied i
        ok (other, b2)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v i
    let b2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v1 i
    let (v3, other2, b3) ←
      if b2
      then let v4 := index_mut_back b1
           ok (v4, other1, true)
      else
        do
        let b4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
            other1.silent i
        let v4 := index_mut_back b1
        ok (v4, other1, b4)
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v1 i
    let b4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v2 i
    let (v4, other3, b5) ←
      if b4
      then let v5 := index_mut_back1 b3
           ok (v5, other2, true)
      else
        do
        let b6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
            other2.gone i
        let v5 := index_mut_back1 b3
        ok (v5, other2, b6)
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v2 i
    let v5 := index_mut_back2 b5
    ok (cont (iter1, v3, v4, v5, other3))

/-- [gyre::coordinator::{gyre::coordinator::Book}::take_in]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Book.take_in_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (v1 : alloc.vec.Vec Bool) (v2 : alloc.vec.Vec Bool)
  (other : coordinator.Book) :
  Result ((alloc.vec.Vec Bool) × (alloc.vec.Vec Bool) × (alloc.vec.Vec Bool) ×
    coordinator.Book)
  := do
  loop
    (fun (iter1, v3, v4, v5, other1) => coordinator.Book.take_in_loop0.body
      iter1 v3 v4 v5 other1)
    (iter, v, v1, v2, other)

/-- [gyre::coordinator::{gyre::coordinator::Book}::take_in]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Book.take_in_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (other : coordinator.Book)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a : Std.Usize) (b : Std.Usize)
  :
  Result (ControlFlow ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Std.Usize ×
    Std.Usize) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let i := alloc.vec.Vec.len v
  if a < i
  then
    let s := alloc.vec.Vec.deref v
    let mine ← coordinator.code_at s a
    let s1 := alloc.vec.Vec.deref other.objections
    let theirs ← coordinator.code_at s1 b
    let (out1, a1) ←
      if mine <= theirs
      then
        do
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v a
        let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
        let out2 ← alloc.vec.Vec.push out v2
        let a2 ← a + 1#usize
        ok (out2, a2)
      else
        do
        let v1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) other.objections b
        let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
        let out2 ← alloc.vec.Vec.push out v2
        ok (out2, a)
    if theirs <= mine
    then let b1 ← b + 1#usize
         ok (cont (out1, a1, b1))
    else ok (cont (out1, a1, b))
  else
    let i1 := alloc.vec.Vec.len other.objections
    if b < i1
    then
      let s := alloc.vec.Vec.deref v
      let mine ← coordinator.code_at s a
      let s1 := alloc.vec.Vec.deref other.objections
      let theirs ← coordinator.code_at s1 b
      let (out1, a1) ←
        if mine <= theirs
        then
          do
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) v a
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
          let out2 ← alloc.vec.Vec.push out v2
          let a2 ← a + 1#usize
          ok (out2, a2)
        else
          do
          let v1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) other.objections b
          let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v1
          let out2 ← alloc.vec.Vec.push out v2
          ok (out2, a)
      if theirs <= mine
      then let b1 ← b + 1#usize
           ok (cont (out1, a1, b1))
      else ok (cont (out1, a1, b))
    else ok (done out)

/-- [gyre::coordinator::{gyre::coordinator::Book}::take_in]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Book.take_in_loop1
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (other : coordinator.Book)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a : Std.Usize) (b : Std.Usize)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (out1, a1, b1) => coordinator.Book.take_in_loop1.body v other out1 a1
      b1)
    (out, a, b)

/-- [gyre::coordinator::{gyre::coordinator::Book}::take_in]: loop body 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Book.take_in_loop2.body
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let s := alloc.vec.Vec.deref out
    let i1 ← i + 1#usize
    let i2 ← coordinator.made_by s i1
    if i2 > f
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v
          i
      let v1 := index_mut_back true
      ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [gyre::coordinator::{gyre::coordinator::Book}::take_in]: loop 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Book.take_in_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Bool)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (f : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, v1) => coordinator.Book.take_in_loop2.body out f iter1 v1)
    (iter, v)

/-- [gyre::coordinator::{gyre::coordinator::Book}::take_in]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Book.take_in
  (self : coordinator.Book) (other : coordinator.Book) (f : Std.Usize) :
  Result coordinator.Book
  := do
  let i := alloc.vec.Vec.len self.lied
  let (v, v1, v2, other1) ←
    coordinator.Book.take_in_loop0 { start := 0#usize, «end» := i } self.lied
      self.silent self.gone other
  let out ←
    coordinator.Book.take_in_loop1 self.objections other1 (alloc.vec.Vec.new
      (alloc.vec.Vec Std.U8)) 0#usize 0#usize
  let i1 := alloc.vec.Vec.len v
  let v3 ←
    coordinator.Book.take_in_loop2 { start := 0#usize, «end» := i1 } v out f
  ok { self with lied := v3, silent := v1, gone := v2, objections := out }

/-- [gyre::coordinator::{gyre::coordinator::Book}::merge]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Book.merge
  (self : coordinator.Book) (other : coordinator.Book) :
  Result (Bool × coordinator.Book)
  := do
  let i := alloc.vec.Vec.len self.lied
  let b ← coordinator.Book.fits self i
  if b
  then
    let b1 ← coordinator.Book.beside self other
    if b1
    then
      let self1 ← coordinator.Book.take_in self other self.f
      ok (true, self1)
    else ok (false, self)
  else ok (false, self)

/-- [gyre::coordinator::{impl core::clone::Clone for gyre::coordinator::Stage}::clone]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Stage.Insts.CoreCloneClone.clone
  (self : coordinator.Stage) : Result coordinator.Stage := do
  ok self

/-- Trait implementation: [gyre::coordinator::{impl core::clone::Clone for gyre::coordinator::Stage}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Stage.Insts.CoreCloneClone : core.clone.Clone coordinator.Stage
  := {
  clone := coordinator.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre::coordinator::{impl core::marker::Copy for gyre::coordinator::Stage}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Stage.Insts.CoreMarkerCopy : core.marker.Copy coordinator.Stage
  := {
  cloneInst := coordinator.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre::coordinator::{impl core::marker::StructuralPartialEq for gyre::coordinator::Stage}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Stage := {
}

/-- [gyre::coordinator::{impl core::cmp::Eq for gyre::coordinator::Stage}::assert_fields_are_eq]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre::coordinator::{impl core::cmp::Eq for gyre::coordinator::Stage}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Stage.Insts.CoreCmpEq : core.cmp.Eq coordinator.Stage := {
  partialEqInst := coordinator.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq :=
    coordinator.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre::coordinator::{impl core::clone::Clone for gyre::coordinator::Side}::clone]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Side.Insts.CoreCloneClone.clone
  (self : coordinator.Side) : Result coordinator.Side := do
  ok self

/-- Trait implementation: [gyre::coordinator::{impl core::clone::Clone for gyre::coordinator::Side}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Side.Insts.CoreCloneClone : core.clone.Clone coordinator.Side
  := {
  clone := coordinator.Side.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre::coordinator::{impl core::marker::Copy for gyre::coordinator::Side}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Side.Insts.CoreMarkerCopy : core.marker.Copy coordinator.Side
  := {
  cloneInst := coordinator.Side.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre::coordinator::{impl core::marker::StructuralPartialEq for gyre::coordinator::Side}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Side.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Side := {
}

/-- [gyre::coordinator::{impl core::cmp::PartialEq<gyre::coordinator::Side> for gyre::coordinator::Side}::eq]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Side.Insts.CoreCmpPartialEqSide.eq
  (self : coordinator.Side) (other : coordinator.Side) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [gyre::coordinator::{impl core::cmp::PartialEq<gyre::coordinator::Side> for gyre::coordinator::Side}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Side.Insts.CoreCmpPartialEqSide : core.cmp.PartialEq
  coordinator.Side coordinator.Side := {
  eq := coordinator.Side.Insts.CoreCmpPartialEqSide.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Side.Insts.CoreCmpPartialEqSide
}

/-- [gyre::coordinator::{impl core::cmp::Eq for gyre::coordinator::Side}::assert_fields_are_eq]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Side.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Side) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre::coordinator::{impl core::cmp::Eq for gyre::coordinator::Side}]
    Source: 'gyre/src/coordinator.rs' -/
@[reducible]
def _root_.gyre.coordinator.Side.Insts.CoreCmpEq : core.cmp.Eq coordinator.Side := {
  partialEqInst := coordinator.Side.Insts.CoreCmpPartialEqSide
  assert_fields_are_eq := coordinator.Side.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre::coordinator::put_hellos]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.put_hellos_loop.body
  (parties : Slice Std.U32) (hellos : Slice (Option (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize parties k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let o1 ← Slice.index_usize hellos i2
    match o1 with
    | none => ok (cont (iter1, out))
    | some hello =>
      let s := alloc.vec.Vec.deref hello
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [gyre::coordinator::put_hellos]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.put_hellos_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (parties : Slice Std.U32) (hellos : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.put_hellos_loop.body parties hellos iter1
      out1)
    (iter, out)

/-- [gyre::coordinator::put_hellos]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.put_hellos
  (out : alloc.vec.Vec Std.U8) (parties : Slice Std.U32)
  (hellos : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← wire.put_parties out parties
  let i := Slice.len parties
  coordinator.put_hellos_loop { start := 0#usize, «end» := i } out1 parties
    hellos

/-- [gyre::coordinator::hello_valid]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.hello_valid
  (who : task.Committee) (task1 : Array Std.U8 64#usize) (party : Std.U32)
  (hello : Option (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  match hello with
  | none => ok false
  | some bytes =>
    let i := alloc.vec.Vec.len bytes
    let i1 ← member.HELLO_BYTES
    if i = i1
    then
      let s := alloc.vec.Vec.deref bytes
      member.hello_holds who task1 party s 0#usize
    else ok false

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::new]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.new_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec Bool)
  (v3 : alloc.vec.Vec Bool) (v4 : alloc.vec.Vec Bool)
  (hellos : Slice (Option (alloc.vec.Vec Std.U8)))
  («name» : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (listed : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done listed)
  | some i2 =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v2 i2
    let (iter2, fit) ←
      if b
      then ok (iter1, false)
      else
        do
        let b1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v3
            i2
        if b1
        then ok (iter1, false)
        else
          let b2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v4
              i2
          let b3 : Bool ←
            if b2
            then ok false
            else
              do
              let i3 := alloc.vec.Vec.len listed
              let i4 ← i1 + i
              ok (i3 < i4)
          ok (iter1, b3)
    if fit
    then
      let i3 ← lift (UScalar.cast .U32 i2)
      let i4 ← i3 + 1#u32
      let o1 ← Slice.index_usize hellos i2
      let b1 ←
        coordinator.hello_valid
          {
            f := i,
            t := i1,
            label := a,
            origin := a1,
            parent := a2,
            keys := v,
            links := v1
          } «name» i4 o1
      if b1
      then
        let i5 ← lift (UScalar.cast .U32 i2)
        let i6 ← i5 + 1#u32
        let listed1 ← alloc.vec.Vec.push listed i6
        ok (cont (iter2, listed1))
      else ok (cont (iter2, listed))
    else ok (cont (iter2, listed))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::new]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.new_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v2 : alloc.vec.Vec Bool)
  (v3 : alloc.vec.Vec Bool) (v4 : alloc.vec.Vec Bool)
  (hellos : Slice (Option (alloc.vec.Vec Std.U8)))
  («name» : Array Std.U8 64#usize) (listed : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, listed1) => coordinator.Coordinator.new_loop0.body i i1 a a1
      a2 v v1 v2 v3 v4 hellos «name» iter1 listed1)
    (iter, listed)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::new]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.new_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (listed : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (start : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done start)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v k
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
        0#usize
    let «by» ← lift (UScalar.cast .U32 i)
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v k
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2
        1#usize
    let against ← lift (UScalar.cast .U32 i1)
    let s := alloc.vec.Vec.deref listed
    let i2 ← wire.place s «by»
    let i3 := alloc.vec.Vec.len listed
    if i2 < i3
    then
      let s1 := alloc.vec.Vec.deref listed
      let i4 ← wire.place s1 against
      let i5 := alloc.vec.Vec.len listed
      if i4 < i5
      then
        let v3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) v k
        let s2 := alloc.vec.Vec.deref v3
        let start1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 start s2
        ok (cont (iter1, start1))
      else ok (cont (iter1, start))
    else ok (cont (iter1, start))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::new]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (listed : alloc.vec.Vec Std.U32)
  (start : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, start1) => coordinator.Coordinator.new_loop1.body v listed
      iter1 start1)
    (iter, start)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::new]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.new
  (task1 : task.Task) (book : coordinator.Book)
  (hellos : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (Option coordinator.Coordinator)
  := do
  let b ← task.Task.valid task1
  if b
  then
    let i := Slice.len hellos
    let i1 := alloc.vec.Vec.len task1.committee.keys
    if i != i1
    then ok none
    else
      let i2 := Slice.len hellos
      let b1 ← coordinator.Book.fits book i2
      if b1
      then
        let a ← task.Committee.name task1.committee
        let b2 ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
            book.record a
        if b2
        then ok none
        else
          if book.f != task1.committee.f
          then ok none
          else
            let «name» ← task.Task.name task1
            let i3 := Slice.len hellos
            let listed ←
              coordinator.Coordinator.new_loop0
                { start := 0#usize, «end» := i3 } task1.committee.f
                task1.committee.t task1.committee.label task1.committee.origin
                task1.committee.parent task1.committee.keys
                task1.committee.links book.lied book.silent book.gone hellos
                «name» (alloc.vec.Vec.new Std.U32)
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ message.START ] :
                Array Std.U8 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let s := alloc.vec.Vec.deref listed
            let ret1 ← coordinator.put_hellos ret s hellos
            let i4 := alloc.vec.Vec.len book.objections
            let start ←
              coordinator.Coordinator.new_loop1
                { start := 0#usize, «end» := i4 } book.objections listed ret1
            let s1 ←
              alloc.vec.Vec.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) start
                { start := 1#usize }
            let o ← member.shape_of task1 s1
            let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let m := alloc.vec.Vec.len listed
              let (o1, newcomers) ←
                match task1.target with
                | none => ok (none, 0#usize)
                | some next =>
                  let newcomers1 := alloc.vec.Vec.len next.keys
                  ok (task1.target, newcomers1)
              let v ← alloc.vec.from_elem core.clone.CloneUsize 0#usize m
              let v1 ← alloc.vec.from_elem core.clone.CloneUsize 0#usize m
              let v2 ← alloc.vec.from_elem core.clone.CloneBool false m
              let v3 ← alloc.vec.from_elem core.clone.CloneBool false m
              let a1 := Array.repeat 64#usize 0#u8
              let a2 := Array.repeat 64#usize 0#u8
              let a3 := Array.repeat 64#usize 0#u8
              let a4 := Array.repeat 32#usize 0#u8
              let (_, made) ←
                coordinator.Coordinator.send
                  {
                    task := { task1 with target := o1 },
                    book,
                    stage := coordinator.Stage.Dealing,
                    shape := val,
                    newcomers,
                    members := listed,
                    headers := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
                    seals := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
                    objections := (alloc.vec.Vec.new Std.U32),
                    log := (alloc.vec.Vec.new coordinator.Entry),
                    seen := v,
                    sent := v1,
                    away := v2,
                    behind := v3,
                    view := a1,
                    idle_view := a2,
                    side := coordinator.Side.None,
                    lacking := (alloc.vec.Vec.new Std.U32),
                    held :=
                      (alloc.vec.Vec.new (Std.U32 × (alloc.vec.Vec Std.U8))),
                    vouched :=
                      {
                        entry := 0#usize,
                        senders := (alloc.vec.Vec.new Std.U32),
                        statements :=
                          (alloc.vec.Vec.new (Array Std.U8 64#usize)),
                        «at» := 0#usize
                      },
                    shadow := none,
                    live := 0#usize,
                    left := 0#usize,
                    sums := (alloc.vec.Vec.new Std.U32),
                    request :=
                      {
                        active := (alloc.vec.Vec.new Std.U32),
                        blocks := (alloc.vec.Vec.new Std.U32)
                      },
                    d := (alloc.vec.Vec.new (alloc.vec.Vec Std.U32)),
                    first := 0#usize,
                    tried := 0#usize,
                    mu := a3,
                    challenges := (alloc.vec.Vec.new finish.Challenge),
                    psi := (alloc.vec.Vec.new Std.U32),
                    doubts := (alloc.vec.Vec.new finish.Doubt),
                    rho := a4,
                    made := none,
                    givers := (alloc.vec.Vec.new Std.U32),
                    gifts := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                  } start (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                  coordinator.Stage.Dealing
              ok (some made)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                coordinator.Coordinator residual
      else ok none
  else ok none

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::book]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.impl.book
  (self : coordinator.Coordinator) : Result coordinator.Book := do
  ok self.book

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::merge]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.merge
  (self : coordinator.Coordinator) (other : coordinator.Book) :
  Result (Bool × coordinator.Coordinator)
  := do
  let (b, b1) ← coordinator.Book.merge self.book other
  ok (b, { self with book := b1 })

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::served]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.served_loop.body
  (b : coordinator.Book) (s : deal.Shape) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Bool) (s1 : coordinator.Side)
  (v2 : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
    let b1 ←
      coordinator.Side.Insts.CoreCmpPartialEqSide.eq s1 coordinator.Side.None
    let wanted : Bool ←
      if b1
      then ok true
      else
        do
        let s2 := alloc.vec.Vec.deref v2
        let i ← wire.place s2 party
        let i1 := alloc.vec.Vec.len v2
        ok (i < i1)
    if wanted
    then
      let i ← lift (UScalar.cast .Usize party)
      let i1 ← i - 1#usize
      let b2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) 
          b.lied i1
      if b2
      then ok (cont (iter1, out))
      else
        let s2 := alloc.vec.Vec.deref s.listed
        let i2 ← wire.place s2 party
        let b3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v1
            i2
        if b3
        then ok (cont (iter1, out))
        else let out1 ← alloc.vec.Vec.push out party
             ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::served]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.served_loop
  (iter : core.ops.range.Range Std.Usize) (b : coordinator.Book)
  (s : deal.Shape) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Bool)
  (s1 : coordinator.Side) (v2 : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.served_loop.body b s v v1 s1
      v2 iter1 out1)
    (iter, out)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::served]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.served
  (self : coordinator.Coordinator) : Result (alloc.vec.Vec Std.U32) := do
  let b ←
    coordinator.Side.Insts.CoreCmpPartialEqSide.eq self.side
      coordinator.Side.Attest
  if b
  then alloc.vec.CloneVec.clone core.clone.CloneU32 self.vouched.senders
  else
    let i := alloc.vec.Vec.len self.members
    coordinator.Coordinator.served_loop { start := 0#usize, «end» := i }
      self.book self.shape self.members self.behind self.side self.lacking
      (alloc.vec.Vec.new Std.U32)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::requests_to_attest]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.requests_to_attest_loop.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.U32 ×
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let y ←
      lift (Std.Array.to_slice
        (Array.make 9#usize [
           255#u8, 255#u8, 255#u8, 255#u8, 65#u8, 0#u8, 0#u8, 0#u8,
           message.ATTEST
           ] : Array Std.U8 9#usize))
    let ret := alloc.slice.Slice.into_vec y
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v1 k
    let s ← lift (Array.to_slice a)
    let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
    let out1 ← alloc.vec.Vec.push out (i, ret1)
    ok (cont (iter1, out1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::requests_to_attest]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.requests_to_attest_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (Array Std.U8 64#usize))
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.requests_to_attest_loop.body
      v v1 iter1 out1)
    (iter, out)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::requests_to_attest]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.requests_to_attest
  (self : coordinator.Coordinator) :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  := do
  let i := alloc.vec.Vec.len self.vouched.senders
  coordinator.Coordinator.requests_to_attest_loop
    { start := 0#usize, «end» := i } self.vouched.senders
    self.vouched.statements (alloc.vec.Vec.new (Std.U32 × (alloc.vec.Vec
    Std.U8)))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::outgoing]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.outgoing_loop0_loop0.body
  (t : task.Task) (b : coordinator.Book) (s : coordinator.Stage)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec coordinator.Entry) (v8 : alloc.vec.Vec Std.Usize)
  (v9 : alloc.vec.Vec Std.Usize) (v10 : alloc.vec.Vec Bool)
  (v11 : alloc.vec.Vec Bool) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (s1 : coordinator.Side)
  (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v14 : coordinator.Vouched) (o : Option work.Work) (i3 : Std.Usize)
  (i4 : Std.Usize) (v15 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v16 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i5 : Std.Usize)
  (i6 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v17 : alloc.vec.Vec finish.Challenge) (v18 : alloc.vec.Vec Std.U32)
  (v19 : alloc.vec.Vec finish.Doubt) (a4 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v20 : alloc.vec.Vec Std.U32)
  (v21 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (served : alloc.vec.Vec Std.U32)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (delivery : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done delivery)
  | some number =>
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        served k
    let delivery1 ←
      coordinator.Coordinator.frame
        {
          task := t,
          book := b,
          stage := s,
          shape :=
            {
              session := a,
              listed := v,
              spare := v1,
              objections := v2,
              f := i,
              len := i1
            },
          newcomers := i2,
          members := v3,
          headers := v4,
          seals := v5,
          objections := v6,
          log := v7,
          seen := v8,
          sent := v9,
          away := v10,
          behind := v11,
          view := a1,
          idle_view := a2,
          side := s1,
          lacking := v12,
          held := v13,
          vouched := v14,
          shadow := o,
          live := i3,
          left := i4,
          sums := v15,
          request := r,
          d := v16,
          first := i5,
          tried := i6,
          mu := a3,
          challenges := v17,
          psi := v18,
          doubts := v19,
          rho := a4,
          made := o1,
          givers := v20,
          gifts := v21
        } delivery number i7
    ok (cont (iter1, delivery1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::outgoing]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.outgoing_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (b : coordinator.Book) (s : coordinator.Stage) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v6 : alloc.vec.Vec Std.U32)
  (v7 : alloc.vec.Vec coordinator.Entry) (v8 : alloc.vec.Vec Std.Usize)
  (v9 : alloc.vec.Vec Std.Usize) (v10 : alloc.vec.Vec Bool)
  (v11 : alloc.vec.Vec Bool) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (s1 : coordinator.Side)
  (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v14 : coordinator.Vouched) (o : Option work.Work) (i3 : Std.Usize)
  (i4 : Std.Usize) (v15 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v16 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i5 : Std.Usize)
  (i6 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v17 : alloc.vec.Vec finish.Challenge) (v18 : alloc.vec.Vec Std.U32)
  (v19 : alloc.vec.Vec finish.Doubt) (a4 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v20 : alloc.vec.Vec Std.U32)
  (v21 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (served : alloc.vec.Vec Std.U32)
  (k : Std.Usize) (delivery : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, delivery1) =>
      coordinator.Coordinator.outgoing_loop0_loop0.body t b s a v v1 v2 i i1 i2
      v3 v4 v5 v6 v7 v8 v9 v10 v11 a1 a2 s1 v12 v13 v14 o i3 i4 v15 r v16 i5 i6
      a3 v17 v18 v19 a4 o1 v20 v21 served k iter1 delivery1)
    (iter, delivery)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::outgoing]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.outgoing_loop0.body
  (t : task.Task) (b : coordinator.Book) (s : coordinator.Stage)
  (s1 : deal.Shape) (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec coordinator.Entry) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec Std.Usize) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (s2 : coordinator.Side)
  (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v11 : coordinator.Vouched) (o : Option work.Work) (i1 : Std.Usize)
  (i2 : Std.Usize) (v12 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (i4 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec finish.Challenge) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec finish.Doubt) (a3 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v17 : alloc.vec.Vec Std.U32)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (served : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec (Std.U32 ×
    (alloc.vec.Vec Std.U8))))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some k =>
    let s3 := alloc.vec.Vec.deref s1.listed
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        served k
    let i6 ← wire.place s3 i5
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v7 i6
    if b1
    then
      let i7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          served k
      let out1 ← alloc.vec.Vec.push out (i7, alloc.vec.Vec.new Std.U8)
      ok (cont (iter1, out1))
    else
      let i7 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          v5 i6
      let i8 := alloc.vec.Vec.len v4
      let delivery ←
        coordinator.Coordinator.outgoing_loop0_loop0
          { start := i7, «end» := i8 } t b s s1.session s1.listed s1.spare
          s1.objections s1.f s1.len i v v1 v2 v3 v4 v5 v6 v7 v8 a a1 s2 v9 v10
          v11 o i1 i2 v12 r v13 i3 i4 a2 v14 v15 v16 a3 o1 v17 v18 served k
          (alloc.vec.Vec.new Std.U8)
      let i9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          served k
      let out1 ← alloc.vec.Vec.push out (i9, delivery)
      ok (cont (iter1, out1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::outgoing]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.outgoing_loop0
  (iter : core.ops.range.Range Std.Usize) (t : task.Task)
  (b : coordinator.Book) (s : coordinator.Stage) (s1 : deal.Shape)
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v3 : alloc.vec.Vec Std.U32)
  (v4 : alloc.vec.Vec coordinator.Entry) (v5 : alloc.vec.Vec Std.Usize)
  (v6 : alloc.vec.Vec Std.Usize) (v7 : alloc.vec.Vec Bool)
  (v8 : alloc.vec.Vec Bool) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (s2 : coordinator.Side)
  (v9 : alloc.vec.Vec Std.U32)
  (v10 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v11 : coordinator.Vouched) (o : Option work.Work) (i1 : Std.Usize)
  (i2 : Std.Usize) (v12 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v13 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (i4 : Std.Usize) (a2 : Array Std.U8 64#usize)
  (v14 : alloc.vec.Vec finish.Challenge) (v15 : alloc.vec.Vec Std.U32)
  (v16 : alloc.vec.Vec finish.Doubt) (a3 : Array Std.U8 32#usize)
  (o1 : Option finish.Key) (v17 : alloc.vec.Vec Std.U32)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (served : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.outgoing_loop0.body t b s s1
      i v v1 v2 v3 v4 v5 v6 v7 v8 a a1 s2 v9 v10 v11 o i1 i2 v12 r v13 i3 i4 a2
      v14 v15 v16 a3 o1 v17 v18 served iter1 out1)
    (iter, out)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::outgoing]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.outgoing
  (self : coordinator.Coordinator) :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  := do
  let b ←
    coordinator.Side.Insts.CoreCmpPartialEqSide.eq self.side
      coordinator.Side.Attest
  if b
  then coordinator.Coordinator.requests_to_attest self
  else
    let served ← coordinator.Coordinator.served self
    let i := alloc.vec.Vec.len served
    coordinator.Coordinator.outgoing_loop0 { start := 0#usize, «end» := i }
      self.task self.book self.stage self.shape self.newcomers self.members
      self.headers self.seals self.objections self.log self.seen self.sent
      self.away self.behind self.view self.idle_view self.side self.lacking
      self.held self.vouched self.shadow self.live self.left self.sums
      self.request self.d self.first self.tried self.mu self.challenges
      self.psi self.doubts self.rho self.made self.givers self.gifts served
      (alloc.vec.Vec.new (Std.U32 × (alloc.vec.Vec Std.U8)))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::arrange]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.arrange_loop0_loop0.body
  (served : alloc.vec.Vec Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  (found : Option (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) × (Option (alloc.vec.Vec
    Std.U8))) ((alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) ×
    (Option (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (replies, found))
  | some j =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        (Option (alloc.vec.Vec Std.U8)))) replies j
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        served k
    if i = i1
    then
      let b := core.option.Option.is_none found
      if b
      then
        let ((i2, o1), index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) replies j
        let (found1, o2) ←
          core.mem.take (core.option.Option.Insts.CoreDefaultDefault
            (alloc.vec.Vec Std.U8)) o1
        let replies1 := index_mut_back (i2, o2)
        ok (cont (iter1, replies1, found1))
      else ok (cont (iter1, replies, found))
    else ok (cont (iter1, replies, found))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::arrange]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.arrange_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  (served : alloc.vec.Vec Std.U32) (k : Std.Usize)
  (found : Option (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) × (Option
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, replies1, found1) =>
      coordinator.Coordinator.arrange_loop0_loop0.body served k iter1 replies1
      found1)
    (iter, replies, found)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::arrange]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.arrange_loop0.body
  (served : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  (out : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) × (alloc.vec.Vec (Std.U32 ×
    (Option (alloc.vec.Vec Std.U8))))) (alloc.vec.Vec (Std.U32 × (Option
    (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i := alloc.vec.Vec.len replies
    let (replies1, found) ←
      coordinator.Coordinator.arrange_loop0_loop0
        { start := 0#usize, «end» := i } replies served k none
    let empty : Bool ←
      match found with
      | none => ok true
      | some bytes => alloc.vec.Vec.is_empty Global bytes
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        served k
    if empty
    then
      let out1 ← alloc.vec.Vec.push out (i1, none)
      ok (cont (iter1, replies1, out1))
    else
      let out1 ← alloc.vec.Vec.push out (i1, found)
      ok (cont (iter1, replies1, out1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::arrange]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.arrange_loop0
  (iter : core.ops.range.Range Std.Usize)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  (served : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) :
  Result (alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, replies1, out1) => coordinator.Coordinator.arrange_loop0.body
      served iter1 replies1 out1)
    (iter, replies, out)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::arrange]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.arrange
  (self : coordinator.Coordinator)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) :
  Result (alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  := do
  let served ← coordinator.Coordinator.served self
  let i := alloc.vec.Vec.len served
  coordinator.Coordinator.arrange_loop0 { start := 0#usize, «end» := i }
    replies served (alloc.vec.Vec.new (Std.U32 × (Option (alloc.vec.Vec
    Std.U8))))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::back]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.back
  (self : coordinator.Coordinator) (i : Std.Usize) (bytes : Slice Std.U8) :
  Result coordinator.Coordinator
  := do
  let i1 := Slice.len bytes
  if i1 = 5#usize
  then
    let i2 ← Slice.index_usize bytes 0#usize
    if i2 = message.SEEN
    then
      let i3 ← Slice.index_usize bytes 1#usize
      let i4 ← Slice.index_usize bytes 2#usize
      let i5 ← Slice.index_usize bytes 3#usize
      let i6 ← Slice.index_usize bytes 4#usize
      let i7 ←
        lift (core.num.U32.from_le_bytes
          (Array.make 4#usize [ i3, i4, i5, i6 ]))
      let seen ← lift (UScalar.cast .Usize i7)
      let i8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.seen i
      if seen < i8
      then
        let i9 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            self.shape.listed i
        coordinator.Coordinator.name self i9
      else
        let i9 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            self.sent i
        if seen > i9
        then
          let i10 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
              self.shape.listed i
          coordinator.Coordinator.name self i10
        else
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) self.seen i
          let (_, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Bool) self.away i
          let v := index_mut_back seen
          let v1 := index_mut_back1 false
          ok { self with seen := v, away := v1 }
    else
      let i3 ← Slice.index_usize bytes 0#usize
      if i3 = message.LACK
      then
        let i4 ← Slice.index_usize bytes 1#usize
        let i5 ← Slice.index_usize bytes 2#usize
        let i6 ← Slice.index_usize bytes 3#usize
        let i7 ← Slice.index_usize bytes 4#usize
        let i8 ←
          lift (core.num.U32.from_le_bytes
            (Array.make 4#usize [ i4, i5, i6, i7 ]))
        let seen ← lift (UScalar.cast .Usize i8)
        let i9 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            self.seen i
        if seen < i9
        then
          let i10 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
              self.shape.listed i
          coordinator.Coordinator.name self i10
        else
          let i10 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) self.sent i
          if seen > i10
          then
            let i11 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U32) self.shape.listed i
            coordinator.Coordinator.name self i11
          else
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) self.seen i
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                Bool) self.away i
            let v := index_mut_back seen
            let v1 := index_mut_back1 false
            ok { self with seen := v, away := v1 }
      else ok self
  else ok self

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::may_lack]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.may_lack
  (self : coordinator.Coordinator) (k : Std.Usize) : Result Bool := do
  let i := alloc.vec.Vec.len self.log
  if k >= i
  then ok false
  else
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Entry) self.log k
    let kind ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        e.common 0#usize
    if kind = message.ECHOED
    then ok true
    else
      if kind = message.OPENED
      then ok true
      else
        if kind = message.VOTED
        then ok true
        else
          if kind = message.SIGN
          then ok true
          else ok (kind = message.SIGN_APPROVED)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::sort]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.sort_loop.body
  (last : Std.Usize) (next : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : coordinator.Coordinator)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  (answers : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec
    Std.U8)))) × (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))))
    ((alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) ×
    coordinator.Coordinator))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (answers, self))
  | some k =>
    let (party, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        (Option (alloc.vec.Vec Std.U8)))) replies k
    let s := alloc.vec.Vec.deref self.shape.listed
    let i ← wire.place s party
    let ((i1, o1), index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        (Option (alloc.vec.Vec Std.U8)))) replies k
    let (o2, o3) ←
      core.mem.take (core.option.Option.Insts.CoreDefaultDefault (alloc.vec.Vec
        Std.U8)) o1
    let bytes ←
      match o2 with
      | none => ok (alloc.vec.Vec.new Std.U8)
      | some bytes1 => ok bytes1
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.away i
    let (v, replies1) ←
      if b
      then let replies2 := index_mut_back (i1, o3)
           ok (self.sent, replies2)
      else
        do
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) self.sent i
        let v1 := index_mut_back1 next
        let replies2 := index_mut_back (i1, o3)
        ok (v1, replies2)
    let b1 ← alloc.vec.Vec.is_empty Global bytes
    if b1
    then
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.away i
      let i2 ← lift (UScalar.cast .Usize party)
      let i3 ← i2 - 1#usize
      let (_, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.book.silent i3
      let v1 := index_mut_back2 true
      let v2 := index_mut_back1 true
      ok (cont (iter1,
        {
          self
            with
            book := { self.book with silent := v1 }, sent := v, away := v2
        }, replies1, answers))
    else
      let i2 := alloc.vec.Vec.len bytes
      if i2 = 1#usize
      then
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            bytes 0#usize
        if i3 = message.DONE
        then
          let b2 ←
            core.cmp.PartialEq.ne.trait_default
              task.Kind.Insts.CoreCmpPartialEqKind self.task.kind
              task.Kind.Keygen
          if b2
          then
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                Bool) self.behind i
            let i4 ← lift (UScalar.cast .Usize party)
            let i5 ← i4 - 1#usize
            let (_, index_mut_back2) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                Bool) self.book.gone i5
            let v1 := index_mut_back2 true
            let v2 := index_mut_back1 true
            ok (cont (iter1,
              {
                self
                  with
                  book := { self.book with gone := v1 },
                  sent := v,
                  behind := v2
              }, replies1, answers))
          else
            let b3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
                self.away i
            if b3
            then
              let s1 := alloc.vec.Vec.deref bytes
              let self1 ←
                coordinator.Coordinator.back { self with sent := v } i s1
              ok (cont (iter1, self1, replies1, answers))
            else
              let i4 := alloc.vec.Vec.len bytes
              if i4 = 5#usize
              then
                let i5 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    Std.U8) bytes 0#usize
                if i5 = message.LACK
                then
                  let s1 := alloc.vec.Vec.deref bytes
                  let self1 ←
                    coordinator.Coordinator.back { self with sent := v } i s1
                  let i6 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.Usize) self1.seen i
                  let b4 ← coordinator.Coordinator.may_lack self1 i6
                  if b4
                  then
                    let i7 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                        self1.seen i
                    if i7 = last
                    then
                      let v1 ← alloc.vec.Vec.push self1.lacking party
                      ok (cont (iter1, { self1 with lacking := v1 }, replies1,
                        answers))
                    else
                      let (_, index_mut_back1) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice Bool)
                          self1.behind i
                      let v1 := index_mut_back1 true
                      ok (cont (iter1, { self1 with behind := v1 }, replies1,
                        answers))
                  else
                    let self2 ← coordinator.Coordinator.name self1 party
                    ok (cont (iter1, self2, replies1, answers))
                else
                  let (_, index_mut_back1) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice Std.Usize)
                      self.seen i
                  let (v1, v2) ←
                    if last > 0#usize
                    then
                      do
                      let s1 := alloc.vec.Vec.deref bytes
                      let a ← hash.digest message.OF_REPLY s1
                      let (e, index_mut_back2) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice
                          coordinator.Entry) self.log last
                      let (_, index_mut_back3) ←
                        alloc.vec.Vec.index_mut
                          (core.slice.index.SliceIndexUsizeSlice (Option (Array
                          Std.U8 64#usize))) e.replies i
                      let v3 := index_mut_back3 (some a)
                      let v4 := index_mut_back2 { e with replies := v3 }
                      let v5 := index_mut_back1 next
                      ok (v4, v5)
                    else let v3 := index_mut_back1 next
                         ok (self.log, v3)
                  let answers1 ← alloc.vec.Vec.push answers (party, bytes)
                  ok (cont (iter1,
                    { self with log := v1, seen := v2, sent := v }, replies1,
                    answers1))
              else
                let (_, index_mut_back1) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice Std.Usize) 
                    self.seen i
                let (v1, v2) ←
                  if last > 0#usize
                  then
                    do
                    let s1 := alloc.vec.Vec.deref bytes
                    let a ← hash.digest message.OF_REPLY s1
                    let (e, index_mut_back2) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice
                        coordinator.Entry) self.log last
                    let (_, index_mut_back3) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice (Option (Array
                        Std.U8 64#usize))) e.replies i
                    let v3 := index_mut_back3 (some a)
                    let v4 := index_mut_back2 { e with replies := v3 }
                    let v5 := index_mut_back1 next
                    ok (v4, v5)
                  else let v3 := index_mut_back1 next
                       ok (self.log, v3)
                let answers1 ← alloc.vec.Vec.push answers (party, bytes)
                ok (cont (iter1,
                  { self with log := v1, seen := v2, sent := v }, replies1,
                  answers1))
        else
          let b2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
              self.away i
          if b2
          then
            let s1 := alloc.vec.Vec.deref bytes
            let self1 ←
              coordinator.Coordinator.back { self with sent := v } i s1
            ok (cont (iter1, self1, replies1, answers))
          else
            let i4 := alloc.vec.Vec.len bytes
            if i4 = 5#usize
            then
              let i5 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.U8) bytes 0#usize
              if i5 = message.LACK
              then
                let s1 := alloc.vec.Vec.deref bytes
                let self1 ←
                  coordinator.Coordinator.back { self with sent := v } i s1
                let i6 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    Std.Usize) self1.seen i
                let b3 ← coordinator.Coordinator.may_lack self1 i6
                if b3
                then
                  let i7 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      Std.Usize) self1.seen i
                  if i7 = last
                  then
                    let v1 ← alloc.vec.Vec.push self1.lacking party
                    ok (cont (iter1, { self1 with lacking := v1 }, replies1,
                      answers))
                  else
                    let (_, index_mut_back1) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice Bool)
                        self1.behind i
                    let v1 := index_mut_back1 true
                    ok (cont (iter1, { self1 with behind := v1 }, replies1,
                      answers))
                else
                  let self2 ← coordinator.Coordinator.name self1 party
                  ok (cont (iter1, self2, replies1, answers))
              else
                let (_, index_mut_back1) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice Std.Usize) 
                    self.seen i
                let (v1, v2) ←
                  if last > 0#usize
                  then
                    do
                    let s1 := alloc.vec.Vec.deref bytes
                    let a ← hash.digest message.OF_REPLY s1
                    let (e, index_mut_back2) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice
                        coordinator.Entry) self.log last
                    let (_, index_mut_back3) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice (Option (Array
                        Std.U8 64#usize))) e.replies i
                    let v3 := index_mut_back3 (some a)
                    let v4 := index_mut_back2 { e with replies := v3 }
                    let v5 := index_mut_back1 next
                    ok (v4, v5)
                  else let v3 := index_mut_back1 next
                       ok (self.log, v3)
                let answers1 ← alloc.vec.Vec.push answers (party, bytes)
                ok (cont (iter1,
                  { self with log := v1, seen := v2, sent := v }, replies1,
                  answers1))
            else
              let (_, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  Std.Usize) self.seen i
              let (v1, v2) ←
                if last > 0#usize
                then
                  do
                  let s1 := alloc.vec.Vec.deref bytes
                  let a ← hash.digest message.OF_REPLY s1
                  let (e, index_mut_back2) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice coordinator.Entry)
                      self.log last
                  let (_, index_mut_back3) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice (Option (Array
                      Std.U8 64#usize))) e.replies i
                  let v3 := index_mut_back3 (some a)
                  let v4 := index_mut_back2 { e with replies := v3 }
                  let v5 := index_mut_back1 next
                  ok (v4, v5)
                else let v3 := index_mut_back1 next
                     ok (self.log, v3)
              let answers1 ← alloc.vec.Vec.push answers (party, bytes)
              ok (cont (iter1, { self with log := v1, seen := v2, sent := v },
                replies1, answers1))
      else
        let b2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
            self.away i
        if b2
        then
          let s1 := alloc.vec.Vec.deref bytes
          let self1 ← coordinator.Coordinator.back { self with sent := v } i s1
          ok (cont (iter1, self1, replies1, answers))
        else
          let i3 := alloc.vec.Vec.len bytes
          if i3 = 5#usize
          then
            let i4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U8) bytes 0#usize
            if i4 = message.LACK
            then
              let s1 := alloc.vec.Vec.deref bytes
              let self1 ←
                coordinator.Coordinator.back { self with sent := v } i s1
              let i5 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.Usize) self1.seen i
              let b3 ← coordinator.Coordinator.may_lack self1 i5
              if b3
              then
                let i6 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    Std.Usize) self1.seen i
                if i6 = last
                then
                  let v1 ← alloc.vec.Vec.push self1.lacking party
                  ok (cont (iter1, { self1 with lacking := v1 }, replies1,
                    answers))
                else
                  let (_, index_mut_back1) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice Bool) self1.behind
                      i
                  let v1 := index_mut_back1 true
                  ok (cont (iter1, { self1 with behind := v1 }, replies1,
                    answers))
              else
                let self2 ← coordinator.Coordinator.name self1 party
                ok (cont (iter1, self2, replies1, answers))
            else
              let (_, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  Std.Usize) self.seen i
              let (v1, v2) ←
                if last > 0#usize
                then
                  do
                  let s1 := alloc.vec.Vec.deref bytes
                  let a ← hash.digest message.OF_REPLY s1
                  let (e, index_mut_back2) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice coordinator.Entry)
                      self.log last
                  let (_, index_mut_back3) ←
                    alloc.vec.Vec.index_mut
                      (core.slice.index.SliceIndexUsizeSlice (Option (Array
                      Std.U8 64#usize))) e.replies i
                  let v3 := index_mut_back3 (some a)
                  let v4 := index_mut_back2 { e with replies := v3 }
                  let v5 := index_mut_back1 next
                  ok (v4, v5)
                else let v3 := index_mut_back1 next
                     ok (self.log, v3)
              let answers1 ← alloc.vec.Vec.push answers (party, bytes)
              ok (cont (iter1, { self with log := v1, seen := v2, sent := v },
                replies1, answers1))
          else
            let (_, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                Std.Usize) self.seen i
            let (v1, v2) ←
              if last > 0#usize
              then
                do
                let s1 := alloc.vec.Vec.deref bytes
                let a ← hash.digest message.OF_REPLY s1
                let (e, index_mut_back2) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice coordinator.Entry)
                    self.log last
                let (_, index_mut_back3) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice (Option (Array
                    Std.U8 64#usize))) e.replies i
                let v3 := index_mut_back3 (some a)
                let v4 := index_mut_back2 { e with replies := v3 }
                let v5 := index_mut_back1 next
                ok (v4, v5)
              else let v3 := index_mut_back1 next
                   ok (self.log, v3)
            let answers1 ← alloc.vec.Vec.push answers (party, bytes)
            ok (cont (iter1, { self with log := v1, seen := v2, sent := v },
              replies1, answers1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::sort]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.sort_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  (answers : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (last : Std.Usize) (next : Std.Usize) :
  Result ((alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) ×
    coordinator.Coordinator)
  := do
  loop
    (fun (iter1, self1, replies1, answers1) =>
      coordinator.Coordinator.sort_loop.body last next iter1 self1 replies1
      answers1)
    (iter, self, replies, answers)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::sort]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.sort
  (self : coordinator.Coordinator)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) :
  Result ((alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) ×
    coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.log
  let last ← i - 1#usize
  let next := alloc.vec.Vec.len self.log
  let i1 := alloc.vec.Vec.len replies
  coordinator.Coordinator.sort_loop { start := 0#usize, «end» := i1 }
    { self with lacking := (alloc.vec.Vec.new Std.U32) } replies
    (alloc.vec.Vec.new (Std.U32 × (alloc.vec.Vec Std.U8))) last next

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::ends]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.ends
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let (o, self1) ← coordinator.Coordinator.open self answers check.END_VALUES
  match o with
  | none => coordinator.Coordinator.vote self1
  | some p =>
    let (values, own) := p
    let s := alloc.vec.Vec.deref values
    let b ← check.ends_meet s
    if b
    then
      let b1 ←
        task.Kind.Insts.CoreCmpPartialEqKind.eq self1.task.kind
          task.Kind.Keygen
      if b1
      then
        if self1.live = 0#usize
        then coordinator.Coordinator.fail self1
        else
          let b2 ←
            task.Kind.Insts.CoreCmpPartialEqKind.eq self1.task.kind
              task.Kind.Keygen
          if b2
          then
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] :
                Array Std.U8 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            coordinator.Coordinator.send self1 ret own
              coordinator.Stage.EchoUse
          else
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] :
                Array Std.U8 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let (_, self2) ←
              coordinator.Coordinator.send self1 ret own coordinator.Stage.Idle
            ok (coordinator.Event.Ready, self2)
      else
        let b2 ←
          task.Kind.Insts.CoreCmpPartialEqKind.eq self1.task.kind
            task.Kind.Keygen
        if b2
        then
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] :
              Array Std.U8 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          coordinator.Coordinator.send self1 ret own coordinator.Stage.EchoUse
        else
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ message.OPENED ] :
              Array Std.U8 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let (_, self2) ←
            coordinator.Coordinator.send self1 ret own coordinator.Stage.Idle
          ok (coordinator.Event.Ready, self2)
    else coordinator.Coordinator.vote self1

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answer_place]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.answer_place_loop.body
  (v : alloc.vec.Vec Std.U32) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (before : Std.Usize)
  (all : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (before, all))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v j
    let i1 ← i % 256#u32
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
    let i3 ← i2 % 256#u32
    if i1 = i3
    then
      let i4 ← lift (UScalar.cast_fromBool .Usize (j < k))
      let before1 ← before + i4
      let all1 ← all + 1#usize
      ok (cont (iter1, before1, all1))
    else ok (cont (iter1, before, all))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answer_place]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.answer_place_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (k : Std.Usize) (before : Std.Usize) (all : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, before1, all1) =>
      coordinator.Coordinator.answer_place_loop.body v k iter1 before1 all1)
    (iter, before, all)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answer_place]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.answer_place
  (self : coordinator.Coordinator) (k : Std.Usize) :
  Result (Std.Usize × Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.objections
  coordinator.Coordinator.answer_place_loop { start := 0#usize, «end» := i }
    self.objections k 0#usize 0#usize

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::present]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.present_loop.body
  (b : coordinator.Book) (s : deal.Shape) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec coordinator.Entry) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
    let s1 := alloc.vec.Vec.deref s.listed
    let i ← wire.place s1 party
    let i1 ← lift (UScalar.cast .Usize party)
    let i2 ← i1 - 1#usize
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) 
        b.lied i2
    if b1
    then ok (cont (iter1, out))
    else
      let b2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) v3 i
      if b2
      then ok (cont (iter1, out))
      else
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v2 i
        let i4 := alloc.vec.Vec.len v1
        if i3 >= i4
        then let out1 ← alloc.vec.Vec.push out party
             ok (cont (iter1, out1))
        else ok (cont (iter1, out))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::present]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.present_loop
  (iter : core.ops.range.Range Std.Usize) (b : coordinator.Book)
  (s : deal.Shape) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec coordinator.Entry) (v2 : alloc.vec.Vec Std.Usize)
  (v3 : alloc.vec.Vec Bool) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.present_loop.body b s v v1 v2
      v3 iter1 out1)
    (iter, out)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::present]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.present
  (self : coordinator.Coordinator) : Result (alloc.vec.Vec Std.U32) := do
  let i := alloc.vec.Vec.len self.members
  coordinator.Coordinator.present_loop { start := 0#usize, «end» := i }
    self.book self.shape self.members self.log self.seen self.away
    (alloc.vec.Vec.new Std.U32)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::steady]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.steady_loop.body
  (self : coordinator.Coordinator) (present : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        present k
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← i1 - 1#usize
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.book.silent i2
    if b
    then ok (cont (iter1, out))
    else
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          present k
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::steady]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.steady_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (present : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.steady_loop.body self present
      iter1 out1)
    (iter, out)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::steady]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.steady
  (self : coordinator.Coordinator) : Result (alloc.vec.Vec Std.U32) := do
  let present ← coordinator.Coordinator.present self
  let i := alloc.vec.Vec.len present
  coordinator.Coordinator.steady_loop { start := 0#usize, «end» := i } self
    present (alloc.vec.Vec.new Std.U32)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answered]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.answered_loop0_loop0.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) («to» : Std.Usize)
  (dealer : Std.U32) (before : Std.Usize) (all : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (seals : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
    ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («from», seals, found))
  | some j =>
    let (_, bytes) ← Slice.index_usize answers j
    let (i, _) ← Slice.index_usize answers j
    if i = dealer
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          bytes 0#usize
      if i1 = message.ANSWER
      then
        let i2 := alloc.vec.Vec.len bytes
        let i3 ← transport.SEAL_BYTES
        let i4 ← all * i3
        let i5 ← 1#usize + i4
        if i2 = i5
        then
          let (v, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U32)) «from» «to»
          let v1 ← alloc.vec.Vec.push v dealer
          let (v2, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec Std.U8)) seals «to»
          let i6 ← transport.SEAL_BYTES
          let i7 ← before * i6
          let i8 ← 1#usize + i7
          let i9 ← before + 1#usize
          let i10 ← transport.SEAL_BYTES
          let i11 ← i9 * i10
          let i12 ← 1#usize + i11
          let s ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              Std.U8) bytes { start := i8, «end» := i12 }
          let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
          let seals1 := index_mut_back1 v3
          let from1 := index_mut_back v1
          ok (cont (iter1, from1, seals1, true))
        else ok (cont (iter1, «from», seals, found))
      else ok (cont (iter1, «from», seals, found))
    else ok (cont (iter1, «from», seals, found))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answered]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.answered_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (seals : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («to» : Std.Usize)
  (dealer : Std.U32) (before : Std.Usize) (all : Std.Usize) (found : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, from1, seals1, found1) =>
      coordinator.Coordinator.answered_loop0_loop0.body answers «to» dealer
      before all iter1 from1 seals1 found1)
    (iter, «from», seals, found)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answered]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.answered_loop0.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (seals : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool) (coordinator.Coordinator ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «from», seals, whole))
  | some k =>
    let s := alloc.vec.Vec.deref self.members
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.objections k
    let i1 ← i / 256#u32
    let «to» ← wire.place s i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.objections k
    let dealer ← i2 % 256#u32
    let (before, all) ← coordinator.Coordinator.answer_place self k
    let i3 := Slice.len answers
    let (from1, seals1, found) ←
      coordinator.Coordinator.answered_loop0_loop0
        { start := 0#usize, «end» := i3 } answers «from» seals «to» dealer
        before all false
    if found
    then ok (cont (iter1, self, from1, seals1, whole))
    else
      let self1 ← conduct.Coordinator.missed self dealer answers
      ok (cont (iter1, self1, from1, seals1, false))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answered]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.answered_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (seals : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (whole : Bool) :
  Result (coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, self1, from1, seals1, whole1) =>
      coordinator.Coordinator.answered_loop0.body answers iter1 self1 from1
      seals1 whole1)
    (iter, self, «from», seals, whole)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answered]: loop body 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.answered_loop1.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  («from» : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (seals : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some l =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) «from» l
    let s := alloc.vec.Vec.deref v2
    let out ← wire.put_parties (alloc.vec.Vec.new Std.U8) s
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) seals l
    let s1 := alloc.vec.Vec.deref v3
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    let out2 ← links.Request.put { active := v, blocks := v1 } out1
    let own1 ← alloc.vec.Vec.push own out2
    ok (cont (iter1, own1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answered]: loop 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.answered_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) («from» : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (seals : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, own1) => coordinator.Coordinator.answered_loop1.body v v1
      «from» seals iter1 own1)
    (iter, own)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::answered]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.answered
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.members
  let «from» ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
      (alloc.vec.Vec.new Std.U32) i
  let i1 := alloc.vec.Vec.len self.members
  let seals ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) i1
  let i2 := alloc.vec.Vec.len self.objections
  let (self1, from1, seals1, whole) ←
    coordinator.Coordinator.answered_loop0 { start := 0#usize, «end» := i2 }
      self answers «from» seals true
  let v ← coordinator.Coordinator.steady self1
  if whole
  then
    let v1 ←
      coordinator.Coordinator.present
        { self1 with request := { self1.request with active := v } }
    let i3 := alloc.vec.Vec.len v1
    if i3 < self1.task.committee.t
    then
      coordinator.Coordinator.fail
        { self1 with request := { self1.request with active := v } }
    else
      let i4 := alloc.vec.Vec.len v
      let i5 ← 2#usize * self1.shape.f
      if i4 <= i5
      then
        coordinator.Coordinator.fail
          { self1 with request := { self1.request with active := v } }
      else
        let i6 := alloc.vec.Vec.len self1.members
        let own ←
          coordinator.Coordinator.answered_loop1
            { start := 0#usize, «end» := i6 } v self1.request.blocks from1
            seals1 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
        let b ←
          task.Kind.Insts.CoreCmpPartialEqKind.eq self1.task.kind
            task.Kind.Reshare
        let next ←
          if b
          then ok coordinator.Stage.EchoView
          else ok coordinator.Stage.Products
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ message.ANSWERED ] :
            Array Std.U8 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        coordinator.Coordinator.send
          { self1 with request := { self1.request with active := v } } ret own
          next
  else
    coordinator.Coordinator.fail
      { self1 with request := { self1.request with active := v } }

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::after_products]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.after_products_loop0.body
  (ready : alloc.vec.Vec circuit.Ready) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        ready a
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 r.d
    let v2 ← alloc.vec.Vec.push v v1
    ok (cont (iter1, v2))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::after_products]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.after_products_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (ready : alloc.vec.Vec circuit.Ready) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.after_products_loop0.body ready
      iter1 v1)
    (iter, v)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::after_products]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.after_products_loop1.body
  (ready : alloc.vec.Vec circuit.Ready) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))) (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice circuit.Ready)
        ready a
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 r.d
    let v2 ← alloc.vec.Vec.push v v1
    ok (cont (iter1, v2))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::after_products]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.after_products_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (ready : alloc.vec.Vec circuit.Ready) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.after_products_loop1.body ready
      iter1 v1)
    (iter, v)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::after_products]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.after_products
  (self : coordinator.Coordinator) :
  Result ((Std.Usize × coordinator.Stage) × coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.sums
  let i1 ← self.left + i
  let (o, o1) := core.option.Option.take self.shadow
  match o with
  | none =>
    ok ((check.FOLD_VALUES, coordinator.Stage.Folding),
      { self with shadow := o1, left := i1 })
  | some shadow =>
    let (_, shadow1) ← work.Work.ask shadow
    let s := alloc.vec.Vec.deref self.sums
    let shadow2 ← work.Work.take shadow1 self.task s
    let i2 ← work.Work.impl.live shadow2
    let i3 ← work.Work.impl.taken shadow2
    let i4 ← work.rounds self.task.kind
    if i3 < i4
    then
      if i2 > 0#usize
      then
        let i5 ← work.Work.impl.taken shadow2
        let i6 ← work.opens self.task i5
        let i7 ← i2 * i6
        ok ((i7, coordinator.Stage.Products),
          { self with shadow := (some shadow2), live := i2, left := i1 })
      else
        let ready ← work.Work.ready shadow2
        let i5 := alloc.vec.Vec.len ready
        let v ←
          coordinator.Coordinator.after_products_loop0
            { start := 0#usize, «end» := i5 } self.d ready
        ok ((check.FOLD_VALUES, coordinator.Stage.Folding),
          { self with shadow := o1, live := i2, left := i1, d := v })
    else
      let ready ← work.Work.ready shadow2
      let i5 := alloc.vec.Vec.len ready
      let v ←
        coordinator.Coordinator.after_products_loop1
          { start := 0#usize, «end» := i5 } self.d ready
      ok ((check.FOLD_VALUES, coordinator.Stage.Folding),
        { self with shadow := o1, live := i2, left := i1, d := v })

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::new_round]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.new_round
  (self : coordinator.Coordinator) (n : Std.Usize) :
  Result coordinator.Coordinator
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  let v1 ← coordinator.Coordinator.steady { self with sums := v }
  let i := alloc.vec.Vec.len self.members
  let v2 ← wire.numbers i
  ok { self with sums := v, request := { active := v1, blocks := v2 } }

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::announce]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.announce
  (self : coordinator.Coordinator) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ message.SUMS ] : Array
      Std.U8 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s := alloc.vec.Vec.deref self.sums
  let i := alloc.vec.Vec.len self.sums
  let ret1 ← wire.pack ret s 0#usize i
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      ret1 { start := 1#usize }
  let a ← hash.view self.view message.SUMS s1
  let b ←
    coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
      coordinator.Stage.Products
  let (self1, (size, next)) ←
    if b
    then
      do
      let (p, self2) ←
        coordinator.Coordinator.after_products { self with view := a }
      ok (self2, p)
    else
      do
      let b1 ←
        coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
          coordinator.Stage.Last
      let (i1, i2, s2) ←
        if b1
        then ok (self.left, 0#usize, coordinator.Stage.EchoView)
        else
          do
          let i3 ← core.num.Usize.div_ceil self.left 16#usize
          let (i4, s3) ←
            if i3 = 1#usize
            then ok (check.LAST_VALUES, coordinator.Stage.Last)
            else ok (check.FOLD_VALUES, coordinator.Stage.Folding)
          ok (i3, i4, s3)
      ok ({ self with view := a, left := i1 }, (i2, s2))
  let b1 ←
    core.cmp.PartialEq.ne.trait_default
      coordinator.Stage.Insts.CoreCmpPartialEqStage next
      coordinator.Stage.Products
  if b1
  then
    let challenge ← hash.challenge self1.view
    let b2 ←
      coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self1.stage
        coordinator.Stage.Last
    if b2
    then
      let b3 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 challenge
          extension.ZERO
      if b3
      then coordinator.Coordinator.vote self1
      else
        let s2 ← lift (Array.to_slice challenge)
        let v ← wire.packed s2
        let s3 := alloc.vec.Vec.deref v
        let a1 ← hash.view self1.view message.CHALLENGE s3
        let self2 ←
          coordinator.Coordinator.new_round { self1 with view := a1 } size
        let ret2 ← links.Request.put self2.request ret1
        coordinator.Coordinator.send self2 ret2 (alloc.vec.Vec.new
          (alloc.vec.Vec Std.U8)) next
    else
      let s2 ← lift (Array.to_slice challenge)
      let v ← wire.packed s2
      let s3 := alloc.vec.Vec.deref v
      let a1 ← hash.view self1.view message.CHALLENGE s3
      let self2 ←
        coordinator.Coordinator.new_round { self1 with view := a1 } size
      let ret2 ← links.Request.put self2.request ret1
      coordinator.Coordinator.send self2 ret2 (alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8)) next
  else
    let self2 ← coordinator.Coordinator.new_round self1 size
    let ret2 ← links.Request.put self2.request ret1
    coordinator.Coordinator.send self2 ret2 (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U8)) next

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::owed]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.owed_loop.body
  (s : deal.Shape) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32) (party : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v3 k
    let i1 := alloc.vec.Vec.len v
    let i2 := alloc.vec.Vec.len v1
    let «at» ← links.Request.block { active := v2, blocks := v3 } i i1 s.f i2
    let s1 := alloc.vec.Vec.deref «at».group
    let i3 ← wire.place s1 party
    let i4 := alloc.vec.Vec.len «at».group
    if i3 < i4
    then
      let i5 ← «at».end - «at».start
      let count1 ← count + i5
      ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::owed]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.owed_loop
  (iter : core.ops.range.Range Std.Usize) (s : deal.Shape)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32) (party : Std.U32)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.Coordinator.owed_loop.body s v v1 v2 v3
      party iter1 count1)
    (iter, count)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::owed]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.owed
  (self : coordinator.Coordinator) (party : Std.U32) (bytes : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len self.request.blocks
  let count ←
    coordinator.Coordinator.owed_loop { start := 0#usize, «end» := i }
      self.shape self.members self.sums self.request.active self.request.blocks
      party 0#usize
  let i1 ← Slice.index_usize bytes 0#usize
  if i1 = message.PARTS
  then
    let i2 := Slice.len bytes
    let i3 ← wire.packed_len count
    let i4 ← 1#usize + i3
    if i2 = i4
    then wire.unpack bytes 1#usize count
    else ok none
  else ok none

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parts_loop0.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (complaint : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × Bool) (coordinator.Coordinator × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, parties, parts, complaint))
  | some k =>
    let (party, _) ← Slice.index_usize answers k
    let (_, bytes) ← Slice.index_usize answers k
    let s := alloc.vec.Vec.deref bytes
    let o1 ← coordinator.Coordinator.owed self party s
    match o1 with
    | none =>
      let i := alloc.vec.Vec.len bytes
      if i = 1#usize
      then
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
            bytes 0#usize
        if i1 = message.COMPLAINT
        then ok (cont (iter1, self, parties, parts, true))
        else
          let i2 := alloc.vec.Vec.len self.log
          if i2 = 2#usize
          then
            let i3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                Std.U8) bytes 0#usize
            if i3 = message.OBJECT
            then ok (cont (iter1, self, parties, parts, complaint))
            else
              let self1 ← coordinator.Coordinator.name self party
              ok (cont (iter1, self1, parties, parts, complaint))
          else
            let self1 ← coordinator.Coordinator.name self party
            ok (cont (iter1, self1, parties, parts, complaint))
      else
        let i1 := alloc.vec.Vec.len self.log
        if i1 = 2#usize
        then
          let i2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
              bytes 0#usize
          if i2 = message.OBJECT
          then ok (cont (iter1, self, parties, parts, complaint))
          else
            let self1 ← coordinator.Coordinator.name self party
            ok (cont (iter1, self1, parties, parts, complaint))
        else
          let self1 ← coordinator.Coordinator.name self party
          ok (cont (iter1, self1, parties, parts, complaint))
    | some values =>
      let parties1 ← alloc.vec.Vec.push parties party
      let parts1 ← alloc.vec.Vec.push parts values
      ok (cont (iter1, self, parties1, parts1, complaint))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parts_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (complaint : Bool) :
  Result (coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × Bool)
  := do
  loop
    (fun (iter1, self1, parties1, parts1, complaint1) =>
      coordinator.Coordinator.parts_loop0.body answers iter1 self1 parties1
      parts1 complaint1)
    (iter, self, parties, parts, complaint)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop body 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parts_loop1_loop0.body
  (parties : alloc.vec.Vec Std.U32) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done whole)
  | some g =>
    if whole
    then
      let s := alloc.vec.Vec.deref parties
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v g
      let i1 ← wire.place s i
      let i2 := alloc.vec.Vec.len parties
      ok (cont (iter1, i1 < i2))
    else ok (cont (iter1, false))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parts_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (parties : alloc.vec.Vec Std.U32)
  (v : alloc.vec.Vec Std.U32) (whole : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, whole1) => coordinator.Coordinator.parts_loop1_loop0.body
      parties v iter1 whole1)
    (iter, whole)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop body 4:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parts_loop1_loop1_loop0.body
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (read : alloc.vec.Vec Std.Usize) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some v1 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v v1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) parts j
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        read j
    let i3 ← i2 + v1
    let i4 ← i3 - i
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i4
    let i6 ← mldsa.ring.add i1 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        v1
    let v3 := index_mut_back i6
    ok (cont (iter1, v3))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop 4:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parts_loop1_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (read : alloc.vec.Vec Std.Usize) (i : Std.Usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.parts_loop1_loop1_loop0.body
      parts read i j iter1 v1)
    (iter, v)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop body 3:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parts_loop1_loop1.body
  (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U32)
  (read : alloc.vec.Vec Std.Usize) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.Usize) × Bool) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, read, whole))
  | some j =>
    let s := alloc.vec.Vec.deref v
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        parties j
    let i3 ← wire.place s i2
    let i4 := alloc.vec.Vec.len v
    if i3 < i4
    then
      if whole
      then
        let v2 ←
          coordinator.Coordinator.parts_loop1_loop1_loop0
            { start := i, «end» := i1 } v1 parts read i j
        let i5 ← i1 - i
        let (i6, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) read j
        let i7 ← i6 + i5
        let read1 := index_mut_back i7
        ok (cont (iter1, v2, read1, true))
      else
        let i5 ← i1 - i
        let (i6, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) read j
        let i7 ← i6 + i5
        let read1 := index_mut_back i7
        ok (cont (iter1, v1, read1, false))
    else ok (cont (iter1, v1, read, whole))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop 3:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parts_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (read : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (whole : Bool) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, v2, read1, whole1) =>
      coordinator.Coordinator.parts_loop1_loop1.body parties parts i i1 v1
      iter1 v2 read1 whole1)
    (iter, v, read, whole)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parts_loop1.body
  (s : deal.Shape) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (v3 : alloc.vec.Vec Std.U32)
  (read : alloc.vec.Vec Std.Usize) (missing : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32)) (deal.Shape
    × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, v3, missing))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 k
    let i1 := alloc.vec.Vec.len v
    let i2 := alloc.vec.Vec.len v3
    let «at» ← links.Request.block { active := v1, blocks := v2 } i i1 s.f i2
    let i3 := alloc.vec.Vec.len «at».group
    let whole ←
      coordinator.Coordinator.parts_loop1_loop0
        { start := 0#usize, «end» := i3 } parties «at».group true
    let i4 := alloc.vec.Vec.len parties
    let (v4, read1, whole1) ←
      coordinator.Coordinator.parts_loop1_loop1
        { start := 0#usize, «end» := i4 } v3 parties parts read «at».start
        «at».end «at».group whole
    if whole1
    then ok (cont (iter1, v4, read1, missing))
    else
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2
          k
      let missing1 ← alloc.vec.Vec.push missing i5
      ok (cont (iter1, v4, read1, missing1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parts_loop1
  (iter : core.ops.range.Range Std.Usize) (s : deal.Shape)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (read : alloc.vec.Vec Std.Usize) (missing : alloc.vec.Vec Std.U32) :
  Result (deal.Shape × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v4, read1, missing1) =>
      coordinator.Coordinator.parts_loop1.body s v v2 v3 parties parts iter1 v4
      read1 missing1)
    (iter, v1, read, missing)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop body 6:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parts_loop2_loop0.body
  (parties : alloc.vec.Vec Std.U32) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done whole)
  | some g =>
    if whole
    then
      let s := alloc.vec.Vec.deref parties
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v g
      let i1 ← wire.place s i
      let i2 := alloc.vec.Vec.len parties
      ok (cont (iter1, i1 < i2))
    else ok (cont (iter1, false))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop 6:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parts_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (parties : alloc.vec.Vec Std.U32)
  (v : alloc.vec.Vec Std.U32) (whole : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, whole1) => coordinator.Coordinator.parts_loop2_loop0.body
      parties v iter1 whole1)
    (iter, whole)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop body 8:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parts_loop2_loop1_loop0.body
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (read : alloc.vec.Vec Std.Usize) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some v1 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v v1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) parts j
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        read j
    let i3 ← i2 + v1
    let i4 ← i3 - i
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i4
    let i6 ← mldsa.ring.add i1 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        v1
    let v3 := index_mut_back i6
    ok (cont (iter1, v3))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop 8:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parts_loop2_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (read : alloc.vec.Vec Std.Usize) (i : Std.Usize) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.parts_loop2_loop1_loop0.body
      parts read i j iter1 v1)
    (iter, v)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop body 7:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parts_loop2_loop1.body
  (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i : Std.Usize)
  (i1 : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U32)
  (read : alloc.vec.Vec Std.Usize) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.Usize) × Bool) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.Usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, read, whole))
  | some j =>
    let s := alloc.vec.Vec.deref v
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        parties j
    let i3 ← wire.place s i2
    let i4 := alloc.vec.Vec.len v
    if i3 < i4
    then
      if whole
      then
        let v2 ←
          coordinator.Coordinator.parts_loop2_loop1_loop0
            { start := i, «end» := i1 } v1 parts read i j
        let i5 ← i1 - i
        let (i6, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) read j
        let i7 ← i6 + i5
        let read1 := index_mut_back i7
        ok (cont (iter1, v2, read1, true))
      else
        let i5 ← i1 - i
        let (i6, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            Std.Usize) read j
        let i7 ← i6 + i5
        let read1 := index_mut_back i7
        ok (cont (iter1, v1, read1, false))
    else ok (cont (iter1, v1, read, whole))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop 7:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parts_loop2_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (read : alloc.vec.Vec Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (v1 : alloc.vec.Vec Std.U32) (whole : Bool) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, v2, read1, whole1) =>
      coordinator.Coordinator.parts_loop2_loop1.body parties parts i i1 v1
      iter1 v2 read1 whole1)
    (iter, v, read, whole)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop body 5:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parts_loop2.body
  (s : deal.Shape) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (v3 : alloc.vec.Vec Std.U32)
  (read : alloc.vec.Vec Std.Usize) (missing : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.U32)) (deal.Shape
    × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, v3, missing))
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 k
    let i1 := alloc.vec.Vec.len v
    let i2 := alloc.vec.Vec.len v3
    let «at» ← links.Request.block { active := v1, blocks := v2 } i i1 s.f i2
    let i3 := alloc.vec.Vec.len «at».group
    let whole ←
      coordinator.Coordinator.parts_loop2_loop0
        { start := 0#usize, «end» := i3 } parties «at».group true
    let i4 := alloc.vec.Vec.len parties
    let (v4, read1, whole1) ←
      coordinator.Coordinator.parts_loop2_loop1
        { start := 0#usize, «end» := i4 } v3 parties parts read «at».start
        «at».end «at».group whole
    if whole1
    then ok (cont (iter1, v4, read1, missing))
    else
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2
          k
      let missing1 ← alloc.vec.Vec.push missing i5
      ok (cont (iter1, v4, read1, missing1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]: loop 5:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parts_loop2
  (iter : core.ops.range.Range Std.Usize) (s : deal.Shape)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (v3 : alloc.vec.Vec Std.U32)
  (parties : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (read : alloc.vec.Vec Std.Usize) (missing : alloc.vec.Vec Std.U32) :
  Result (deal.Shape × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v4, read1, missing1) =>
      coordinator.Coordinator.parts_loop2.body s v v2 v3 parties parts iter1 v4
      read1 missing1)
    (iter, v1, read, missing)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parts]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.parts
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let i := Slice.len answers
  let (self1, parties, parts, complaint) ←
    coordinator.Coordinator.parts_loop0 { start := 0#usize, «end» := i } self
      answers (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U32)) false
  let (objected, self2) ← coordinator.Coordinator.impl.objections self1 answers
  if complaint
  then
    if objected
    then
      let i1 := alloc.vec.Vec.len parties
      let read ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i1
      let i2 := alloc.vec.Vec.len self2.request.blocks
      let (s, v, missing) ←
        coordinator.Coordinator.parts_loop1 { start := 0#usize, «end» := i2 }
          self2.shape self2.members self2.sums self2.request.active
          self2.request.blocks parties parts read (alloc.vec.Vec.new Std.U32)
      let v1 ←
        coordinator.Coordinator.present { self2 with shape := s, sums := v }
      let i3 := alloc.vec.Vec.len v1
      if i3 < self2.task.committee.t
      then coordinator.Coordinator.fail { self2 with shape := s, sums := v }
      else
        let v2 ←
          coordinator.Coordinator.steady { self2 with shape := s, sums := v }
        let i4 := alloc.vec.Vec.len v2
        let i5 ← 2#usize * s.f
        if i4 <= i5
        then coordinator.Coordinator.fail { self2 with shape := s, sums := v }
        else
          coordinator.Coordinator.ask_answers
            {
              self2
                with
                shape := s,
                sums := v,
                request := { self2.request with blocks := missing }
            }
    else coordinator.Coordinator.vote self2
  else
    let i1 := alloc.vec.Vec.len parties
    let read ← alloc.vec.from_elem core.clone.CloneUsize 0#usize i1
    let i2 := alloc.vec.Vec.len self2.request.blocks
    let (s, v, missing) ←
      coordinator.Coordinator.parts_loop2 { start := 0#usize, «end» := i2 }
        self2.shape self2.members self2.sums self2.request.active
        self2.request.blocks parties parts read (alloc.vec.Vec.new Std.U32)
    let v1 ←
      coordinator.Coordinator.present { self2 with shape := s, sums := v }
    let i3 := alloc.vec.Vec.len v1
    if i3 < self2.task.committee.t
    then coordinator.Coordinator.fail { self2 with shape := s, sums := v }
    else
      let v2 ←
        coordinator.Coordinator.steady { self2 with shape := s, sums := v }
      let i4 := alloc.vec.Vec.len v2
      let i5 ← 2#usize * s.f
      if i4 <= i5
      then coordinator.Coordinator.fail { self2 with shape := s, sums := v }
      else
        if objected
        then
          coordinator.Coordinator.ask_answers
            {
              self2
                with
                shape := s,
                sums := v,
                request := { self2.request with blocks := missing }
            }
        else
          let b ← alloc.vec.Vec.is_empty Global missing
          if b
          then
            coordinator.Coordinator.announce
              { self2 with shape := s, sums := v }
          else
            let v3 ←
              coordinator.Coordinator.steady
                { self2 with shape := s, sums := v }
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ message.AGAIN ] :
                Array Std.U8 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let ret1 ←
              links.Request.put { active := v3, blocks := missing } ret
            coordinator.Coordinator.send
              {
                self2
                  with
                  shape := s,
                  sums := v,
                  request := { active := v3, blocks := missing }
              } ret1 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) self2.stage

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::seals_in]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.seals_in_loop.body
  (v : alloc.vec.Vec Std.U32) (dealer : Std.U32) (bytes : Slice Std.U8)
  (starts : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    if i1 = dealer
    then
      let a := Array.repeat 1600#usize 0#u8
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else
      let i2 ← Slice.index_usize starts i
      let i3 ← Slice.index_usize starts i
      let i4 ← transport.SEAL_BYTES
      let i5 ← i3 + i4
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := i2, «end» := i5 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::seals_in]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.seals_in_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (dealer : Std.U32) (bytes : Slice Std.U8) (starts : Slice Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.seals_in_loop.body v dealer
      bytes starts iter1 out1)
    (iter, out)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::seals_in]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.seals_in
  (self : coordinator.Coordinator) (dealer : Std.U32) (bytes : Slice Std.U8)
  (starts : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.shape.listed
  coordinator.Coordinator.seals_in_loop { start := 0#usize, «end» := i }
    self.shape.listed dealer bytes starts (alloc.vec.Vec.new Std.U8)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parcels_fit]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parcels_fit_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (dealer : Std.U32) (bytes : Slice Std.U8) (size : Std.Usize)
  (starts : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i2 =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    if party != dealer
    then
      let i3 ← 1#usize + size
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := 1#usize, «end» := i3 }
      let i4 ← Slice.index_usize starts i2
      let i5 ← i2 + 1#usize
      let i6 ← Slice.index_usize starts i5
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := i4, «end» := i6 }
      let b ←
        deal.parcel_fits
          {
            session := a,
            listed := v,
            spare := v1,
            objections := v2,
            f := i,
            len := i1
          } dealer party s s1
      if b
      then ok (cont (iter1, ok1))
      else ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parcels_fit]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parcels_fit_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (dealer : Std.U32) (bytes : Slice Std.U8) (size : Std.Usize)
  (starts : Slice Std.Usize) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => coordinator.Coordinator.parcels_fit_loop.body a v v1
      v2 i i1 dealer bytes size starts iter1 ok2)
    (iter, ok1)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parcels_fit]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.parcels_fit
  (self : coordinator.Coordinator) (dealer : Std.U32) (bytes : Slice Std.U8)
  (size : Std.Usize) (starts : Slice Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.shape.listed
  coordinator.Coordinator.parcels_fit_loop { start := 0#usize, «end» := i }
    self.shape.session self.shape.listed self.shape.spare self.shape.objections
    self.shape.f self.shape.len dealer bytes size starts true

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parcels]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.parcels_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (dealer : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done starts)
  | some i2 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i2
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let i5 ←
      deal.Shape.parcel_len
        {
          session := a,
          listed := v,
          spare := v1,
          objections := v2,
          f := i,
          len := i1
        } dealer i4
    let i6 ← i3 + i5
    let starts1 ← alloc.vec.Vec.push starts i6
    ok (cont (iter1, starts1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parcels]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.parcels_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (dealer : Std.U32) (starts : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, starts1) => coordinator.Coordinator.parcels_loop.body a v v1
      v2 i i1 dealer iter1 starts1)
    (iter, starts)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::parcels]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.parcels
  (self : coordinator.Coordinator) (dealer : Std.U32) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i ← deal.Shape.header_len self.shape
  let i1 ← 1#usize + i
  let i2 ← i1 + task.ID_SIG_BYTES
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i3 := alloc.vec.Vec.len self.shape.listed
  coordinator.Coordinator.parcels_loop { start := 0#usize, «end» := i3 }
    self.shape.session self.shape.listed self.shape.spare self.shape.objections
    self.shape.f self.shape.len dealer ret

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealing_holds]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.dealing_holds
  (self : coordinator.Coordinator) (dealer : Std.U32) (bytes : Slice Std.U8) :
  Result Bool
  := do
  let starts ← coordinator.Coordinator.parcels self dealer
  let size ← deal.Shape.header_len self.shape
  let i ← Slice.index_usize bytes 0#usize
  if i != message.DEAL
  then ok false
  else
    let i1 := Slice.len bytes
    let i2 := alloc.vec.Vec.len starts
    let i3 ← i2 - 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i3
    if i1 != i4
    then ok false
    else
      let i5 ← 1#usize + size
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := 1#usize, «end» := i5 }
      let b ← deal.header_parses self.shape s
      if b
      then
        let i6 ← 1#usize + size
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := 1#usize, «end» := i6 }
        let what ← deal.Shape.named self.shape message.OF_HEADER dealer s1
        let i7 ← 1#usize + size
        let i8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            starts 0#usize
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := i7, «end» := i8 }
        let b1 ←
          task.Committee.signed self.task.committee dealer message.HEADER what
            s2
        if b1
        then
          let s3 := alloc.vec.Vec.deref starts
          coordinator.Coordinator.parcels_fit self dealer bytes size s3
        else ok false
      else ok false

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.dealt_loop0.body
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (dealers : alloc.vec.Vec Std.U32) (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.Usize)) (coordinator.Coordinator × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, dealers, places))
  | some k =>
    let (i, _) ← Slice.index_usize answers k
    let (_, v) ← Slice.index_usize answers k
    let s := alloc.vec.Vec.deref v
    let b ← coordinator.Coordinator.dealing_holds self i s
    if b
    then
      let (i1, _) ← Slice.index_usize answers k
      let dealers1 ← alloc.vec.Vec.push dealers i1
      let places1 ← alloc.vec.Vec.push places k
      ok (cont (iter1, self, dealers1, places1))
    else
      let (i1, _) ← Slice.index_usize answers k
      let self1 ← coordinator.Coordinator.name self i1
      ok (cont (iter1, self1, dealers, places))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.dealt_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (dealers : alloc.vec.Vec Std.U32) (places : alloc.vec.Vec Std.Usize) :
  Result (coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, self1, dealers1, places1) =>
      coordinator.Coordinator.dealt_loop0.body answers iter1 self1 dealers1
      places1)
    (iter, self, dealers, places)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop body 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.dealt_loop1_loop0.body
  (v : alloc.vec.Vec Std.U32) (dealers : alloc.vec.Vec Std.U32)
  (bytes : alloc.vec.Vec Std.U8) (starts : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some l =>
    let s := alloc.vec.Vec.deref v
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        dealers l
    let i1 ← wire.place s i
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) own l
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i1
    let i3 ← i1 + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := i2, «end» := i4 }
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s1
    let own1 := index_mut_back v2
    ok (cont (iter1, own1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop 2:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.dealt_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (dealers : alloc.vec.Vec Std.U32)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (bytes : alloc.vec.Vec Std.U8)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, own1) => coordinator.Coordinator.dealt_loop1_loop0.body v
      dealers bytes starts iter1 own1)
    (iter, own)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.dealt_loop1.body
  (k : task.Kind) (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option task.Sharing)
  (i2 : Std.Usize) (i3 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (b : coordinator.Book) (s : coordinator.Stage)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U8) (v4 : alloc.vec.Vec Std.U32) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec Std.U32) (v7 : alloc.vec.Vec coordinator.Entry)
  (v8 : alloc.vec.Vec Std.Usize) (v9 : alloc.vec.Vec Std.Usize)
  (v10 : alloc.vec.Vec Bool) (v11 : alloc.vec.Vec Bool)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (s1 : coordinator.Side) (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v14 : coordinator.Vouched) (o2 : Option work.Work) (i7 : Std.Usize)
  (i8 : Std.Usize) (v15 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v16 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i9 : Std.Usize)
  (i10 : Std.Usize) (a6 : Array Std.U8 64#usize)
  (v17 : alloc.vec.Vec finish.Challenge) (v18 : alloc.vec.Vec Std.U32)
  (v19 : alloc.vec.Vec finish.Doubt) (a7 : Array Std.U8 32#usize)
  (o3 : Option finish.Key) (v20 : alloc.vec.Vec Std.U32)
  (v21 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (dealers : alloc.vec.Vec Std.U32) (places : alloc.vec.Vec Std.Usize)
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v22 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v23 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (common : alloc.vec.Vec Std.U8)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (v22, v23, common, own))
  | some k1 =>
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places k1
    let (_, bytes) ← Slice.index_usize answers i11
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        dealers k1
    let starts ←
      coordinator.Coordinator.parcels
        {
          task :=
            {
              kind := k,
              committee :=
                {
                  f := i,
                  t := i1,
                  label := a,
                  origin := a1,
                  parent := a2,
                  keys := v,
                  links := v1
                },
              sharing := o,
              attempts := i2,
              at_once := i3,
              form := f,
              target := o1
            },
          book := b,
          stage := s,
          shape :=
            {
              session := a3,
              listed := v2,
              spare := v3,
              objections := v4,
              f := i4,
              len := i5
            },
          newcomers := i6,
          members := v5,
          headers := v22,
          seals := v23,
          objections := v6,
          log := v7,
          seen := v8,
          sent := v9,
          away := v10,
          behind := v11,
          view := a4,
          idle_view := a5,
          side := s1,
          lacking := v12,
          held := v13,
          vouched := v14,
          shadow := o2,
          live := i7,
          left := i8,
          sums := v15,
          request := r,
          d := v16,
          first := i9,
          tried := i10,
          mu := a6,
          challenges := v17,
          psi := v18,
          doubts := v19,
          rho := a7,
          made := o3,
          givers := v20,
          gifts := v21
        } i12
    let i13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts 0#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := 1#usize, «end» := i13 }
    let common1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s2
    let i14 ←
      deal.Shape.header_len
        {
          session := a3,
          listed := v2,
          spare := v3,
          objections := v4,
          f := i4,
          len := i5
        }
    let i15 ← 1#usize + i14
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := 1#usize, «end» := i15 }
    let v24 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
    let v25 ← alloc.vec.Vec.push v22 v24
    let i16 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        dealers k1
    let s4 := alloc.vec.Vec.deref bytes
    let s5 := alloc.vec.Vec.deref starts
    let v26 ←
      coordinator.Coordinator.seals_in
        {
          task :=
            {
              kind := k,
              committee :=
                {
                  f := i,
                  t := i1,
                  label := a,
                  origin := a1,
                  parent := a2,
                  keys := v,
                  links := v1
                },
              sharing := o,
              attempts := i2,
              at_once := i3,
              form := f,
              target := o1
            },
          book := b,
          stage := s,
          shape :=
            {
              session := a3,
              listed := v2,
              spare := v3,
              objections := v4,
              f := i4,
              len := i5
            },
          newcomers := i6,
          members := v5,
          headers := v25,
          seals := v23,
          objections := v6,
          log := v7,
          seen := v8,
          sent := v9,
          away := v10,
          behind := v11,
          view := a4,
          idle_view := a5,
          side := s1,
          lacking := v12,
          held := v13,
          vouched := v14,
          shadow := o2,
          live := i7,
          left := i8,
          sums := v15,
          request := r,
          d := v16,
          first := i9,
          tried := i10,
          mu := a6,
          challenges := v17,
          psi := v18,
          doubts := v19,
          rho := a7,
          made := o3,
          givers := v20,
          gifts := v21
        } i16 s4 s5
    let v27 ← alloc.vec.Vec.push v23 v26
    let own1 ←
      coordinator.Coordinator.dealt_loop1_loop0
        { start := 0#usize, «end» := d } v2 dealers own bytes starts
    ok (cont (iter1, v25, v27, common1, own1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.dealt_loop1
  (iter : core.ops.range.Range Std.Usize) (k : task.Kind) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option task.Sharing)
  (i2 : Std.Usize) (i3 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (b : coordinator.Book) (s : coordinator.Stage)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U8) (v4 : alloc.vec.Vec Std.U32) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v8 : alloc.vec.Vec Std.U32)
  (v9 : alloc.vec.Vec coordinator.Entry) (v10 : alloc.vec.Vec Std.Usize)
  (v11 : alloc.vec.Vec Std.Usize) (v12 : alloc.vec.Vec Bool)
  (v13 : alloc.vec.Vec Bool) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (s1 : coordinator.Side)
  (v14 : alloc.vec.Vec Std.U32)
  (v15 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v16 : coordinator.Vouched) (o2 : Option work.Work) (i7 : Std.Usize)
  (i8 : Std.Usize) (v17 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i9 : Std.Usize)
  (i10 : Std.Usize) (a6 : Array Std.U8 64#usize)
  (v19 : alloc.vec.Vec finish.Challenge) (v20 : alloc.vec.Vec Std.U32)
  (v21 : alloc.vec.Vec finish.Doubt) (a7 : Array Std.U8 32#usize)
  (o3 : Option finish.Key) (v22 : alloc.vec.Vec Std.U32)
  (v23 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (dealers : alloc.vec.Vec Std.U32) (places : alloc.vec.Vec Std.Usize)
  (d : Std.Usize) (common : alloc.vec.Vec Std.U8)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v24, v25, common1, own1) =>
      coordinator.Coordinator.dealt_loop1.body k i i1 a a1 a2 v v1 o i2 i3 f o1
      b s a3 v2 v3 v4 i4 i5 i6 v5 v8 v9 v10 v11 v12 v13 a4 a5 s1 v14 v15 v16 o2
      i7 i8 v17 r v18 i9 i10 a6 v19 v20 v21 a7 o3 v22 v23 answers dealers
      places d iter1 v24 v25 common1 own1)
    (iter, v6, v7, common, own)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop body 3:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.dealt_loop2.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some l =>
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) own l
    let v3 ← links.Request.put { active := v, blocks := v1 } v2
    let own1 := index_mut_back v3
    ok (cont (iter1, own1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop 3:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.dealt_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, own1) => coordinator.Coordinator.dealt_loop2.body v v1 iter1
      own1)
    (iter, own)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop body 5:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.dealt_loop3_loop0.body
  (v : alloc.vec.Vec Std.U32) (dealers : alloc.vec.Vec Std.U32)
  (bytes : alloc.vec.Vec Std.U8) (starts : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some l =>
    let s := alloc.vec.Vec.deref v
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        dealers l
    let i1 ← wire.place s i
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) own l
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i1
    let i3 ← i1 + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := i2, «end» := i4 }
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s1
    let own1 := index_mut_back v2
    ok (cont (iter1, own1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop 5:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.dealt_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (dealers : alloc.vec.Vec Std.U32)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (bytes : alloc.vec.Vec Std.U8)
  (starts : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, own1) => coordinator.Coordinator.dealt_loop3_loop0.body v
      dealers bytes starts iter1 own1)
    (iter, own)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop body 4:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.dealt_loop3.body
  (k : task.Kind) (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option task.Sharing)
  (i2 : Std.Usize) (i3 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (b : coordinator.Book) (s : coordinator.Stage)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U8) (v4 : alloc.vec.Vec Std.U32) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec Std.U32) (v7 : alloc.vec.Vec coordinator.Entry)
  (v8 : alloc.vec.Vec Std.Usize) (v9 : alloc.vec.Vec Std.Usize)
  (v10 : alloc.vec.Vec Bool) (v11 : alloc.vec.Vec Bool)
  (a4 : Array Std.U8 64#usize) (a5 : Array Std.U8 64#usize)
  (s1 : coordinator.Side) (v12 : alloc.vec.Vec Std.U32)
  (v13 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v14 : coordinator.Vouched) (o2 : Option work.Work) (i7 : Std.Usize)
  (i8 : Std.Usize) (v15 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v16 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i9 : Std.Usize)
  (i10 : Std.Usize) (a6 : Array Std.U8 64#usize)
  (v17 : alloc.vec.Vec finish.Challenge) (v18 : alloc.vec.Vec Std.U32)
  (v19 : alloc.vec.Vec finish.Doubt) (a7 : Array Std.U8 32#usize)
  (o3 : Option finish.Key) (v20 : alloc.vec.Vec Std.U32)
  (v21 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (dealers : alloc.vec.Vec Std.U32) (places : alloc.vec.Vec Std.Usize)
  (d : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v22 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v23 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (common : alloc.vec.Vec Std.U8)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done (v22, v23, common, own))
  | some k1 =>
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        places k1
    let (_, bytes) ← Slice.index_usize answers i11
    let i12 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        dealers k1
    let starts ←
      coordinator.Coordinator.parcels
        {
          task :=
            {
              kind := k,
              committee :=
                {
                  f := i,
                  t := i1,
                  label := a,
                  origin := a1,
                  parent := a2,
                  keys := v,
                  links := v1
                },
              sharing := o,
              attempts := i2,
              at_once := i3,
              form := f,
              target := o1
            },
          book := b,
          stage := s,
          shape :=
            {
              session := a3,
              listed := v2,
              spare := v3,
              objections := v4,
              f := i4,
              len := i5
            },
          newcomers := i6,
          members := v5,
          headers := v22,
          seals := v23,
          objections := v6,
          log := v7,
          seen := v8,
          sent := v9,
          away := v10,
          behind := v11,
          view := a4,
          idle_view := a5,
          side := s1,
          lacking := v12,
          held := v13,
          vouched := v14,
          shadow := o2,
          live := i7,
          left := i8,
          sums := v15,
          request := r,
          d := v16,
          first := i9,
          tried := i10,
          mu := a6,
          challenges := v17,
          psi := v18,
          doubts := v19,
          rho := a7,
          made := o3,
          givers := v20,
          gifts := v21
        } i12
    let i13 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        starts 0#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := 1#usize, «end» := i13 }
    let common1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 common s2
    let i14 ←
      deal.Shape.header_len
        {
          session := a3,
          listed := v2,
          spare := v3,
          objections := v4,
          f := i4,
          len := i5
        }
    let i15 ← 1#usize + i14
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        bytes { start := 1#usize, «end» := i15 }
    let v24 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
    let v25 ← alloc.vec.Vec.push v22 v24
    let i16 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        dealers k1
    let s4 := alloc.vec.Vec.deref bytes
    let s5 := alloc.vec.Vec.deref starts
    let v26 ←
      coordinator.Coordinator.seals_in
        {
          task :=
            {
              kind := k,
              committee :=
                {
                  f := i,
                  t := i1,
                  label := a,
                  origin := a1,
                  parent := a2,
                  keys := v,
                  links := v1
                },
              sharing := o,
              attempts := i2,
              at_once := i3,
              form := f,
              target := o1
            },
          book := b,
          stage := s,
          shape :=
            {
              session := a3,
              listed := v2,
              spare := v3,
              objections := v4,
              f := i4,
              len := i5
            },
          newcomers := i6,
          members := v5,
          headers := v25,
          seals := v23,
          objections := v6,
          log := v7,
          seen := v8,
          sent := v9,
          away := v10,
          behind := v11,
          view := a4,
          idle_view := a5,
          side := s1,
          lacking := v12,
          held := v13,
          vouched := v14,
          shadow := o2,
          live := i7,
          left := i8,
          sums := v15,
          request := r,
          d := v16,
          first := i9,
          tried := i10,
          mu := a6,
          challenges := v17,
          psi := v18,
          doubts := v19,
          rho := a7,
          made := o3,
          givers := v20,
          gifts := v21
        } i16 s4 s5
    let v27 ← alloc.vec.Vec.push v23 v26
    let own1 ←
      coordinator.Coordinator.dealt_loop3_loop0
        { start := 0#usize, «end» := d } v2 dealers own bytes starts
    ok (cont (iter1, v25, v27, common1, own1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop 4:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.dealt_loop3
  (iter : core.ops.range.Range Std.Usize) (k : task.Kind) (i : Std.Usize)
  (i1 : Std.Usize) (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : Option task.Sharing)
  (i2 : Std.Usize) (i3 : Std.Usize) (f : circuit.Form)
  (o1 : Option task.Committee) (b : coordinator.Book) (s : coordinator.Stage)
  (a3 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U8) (v4 : alloc.vec.Vec Std.U32) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (v5 : alloc.vec.Vec Std.U32)
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (v8 : alloc.vec.Vec Std.U32)
  (v9 : alloc.vec.Vec coordinator.Entry) (v10 : alloc.vec.Vec Std.Usize)
  (v11 : alloc.vec.Vec Std.Usize) (v12 : alloc.vec.Vec Bool)
  (v13 : alloc.vec.Vec Bool) (a4 : Array Std.U8 64#usize)
  (a5 : Array Std.U8 64#usize) (s1 : coordinator.Side)
  (v14 : alloc.vec.Vec Std.U32)
  (v15 : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (v16 : coordinator.Vouched) (o2 : Option work.Work) (i7 : Std.Usize)
  (i8 : Std.Usize) (v17 : alloc.vec.Vec Std.U32) (r : links.Request)
  (v18 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i9 : Std.Usize)
  (i10 : Std.Usize) (a6 : Array Std.U8 64#usize)
  (v19 : alloc.vec.Vec finish.Challenge) (v20 : alloc.vec.Vec Std.U32)
  (v21 : alloc.vec.Vec finish.Doubt) (a7 : Array Std.U8 32#usize)
  (o3 : Option finish.Key) (v22 : alloc.vec.Vec Std.U32)
  (v23 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8)))
  (dealers : alloc.vec.Vec Std.U32) (places : alloc.vec.Vec Std.Usize)
  (d : Std.Usize) (common : alloc.vec.Vec Std.U8)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, v24, v25, common1, own1) =>
      coordinator.Coordinator.dealt_loop3.body k i i1 a a1 a2 v v1 o i2 i3 f o1
      b s a3 v2 v3 v4 i4 i5 i6 v5 v8 v9 v10 v11 v12 v13 a4 a5 s1 v14 v15 v16 o2
      i7 i8 v17 r v18 i9 i10 a6 v19 v20 v21 a7 o3 v22 v23 answers dealers
      places d iter1 v24 v25 common1 own1)
    (iter, v6, v7, common, own)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop body 6:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.dealt_loop4.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done own)
  | some l =>
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) own l
    let v3 ← links.Request.put { active := v, blocks := v1 } v2
    let own1 := index_mut_back v3
    ok (cont (iter1, own1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]: loop 6:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.dealt_loop4
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (own : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, own1) => coordinator.Coordinator.dealt_loop4.body v v1 iter1
      own1)
    (iter, own)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::dealt]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.dealt
  (self : coordinator.Coordinator)
  (answers : Slice (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let i := Slice.len answers
  let (self1, dealers, places) ←
    coordinator.Coordinator.dealt_loop0 { start := 0#usize, «end» := i } self
      answers (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.Usize)
  let d := alloc.vec.Vec.len dealers
  if d < self1.task.committee.t
  then coordinator.Coordinator.fail self1
  else
    let i1 := alloc.vec.Vec.len self1.shape.listed
    let attempts ← task.Task.attempts_with self1.task i1 d
    let b ←
      task.Kind.Insts.CoreCmpPartialEqKind.eq self1.task.kind task.Kind.Sign
    if b
    then
      if attempts = 0#usize
      then coordinator.Coordinator.fail self1
      else
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ message.TEST ] : Array
            Std.U8 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        let s := alloc.vec.Vec.deref dealers
        let ret1 ← wire.put_parties ret s
        let own ←
          alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
            (alloc.vec.Vec.new Std.U8) d
        let (v, v1, common, own1) ←
          coordinator.Coordinator.dealt_loop1 { start := 0#usize, «end» := d }
            self1.task.kind self1.task.committee.f self1.task.committee.t
            self1.task.committee.label self1.task.committee.origin
            self1.task.committee.parent self1.task.committee.keys
            self1.task.committee.links self1.task.sharing self1.task.attempts
            self1.task.at_once self1.task.form self1.task.target self1.book
            self1.stage self1.shape.session self1.shape.listed
            self1.shape.spare self1.shape.objections self1.shape.f
            self1.shape.len self1.newcomers self1.members self1.headers
            self1.seals self1.objections self1.log self1.seen self1.sent
            self1.away self1.behind self1.view self1.idle_view self1.side
            self1.lacking self1.held self1.vouched self1.shadow self1.live
            self1.left self1.sums self1.request self1.d self1.first self1.tried
            self1.mu self1.challenges self1.psi self1.doubts self1.rho
            self1.made self1.givers self1.gifts answers dealers places d ret1
            own
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) common { start := 1#usize }
        let i2 ← deal.Shape.header_len self1.shape
        let a ← task.Task.first_view self1.task self1.shape.session s1 i2
        let b1 ←
          core.cmp.PartialEq.ne.trait_default
            task.Kind.Insts.CoreCmpPartialEqKind self1.task.kind
            task.Kind.Reshare
        let (o, i3) ←
          if b1
          then
            do
            let i4 ← task.Task.work_values self1.task
            let zeros ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i4
            let s2 := alloc.vec.Vec.deref zeros
            let w ← work.Work.new self1.task attempts s2 0#usize
            let b2 ←
              task.Kind.Insts.CoreCmpPartialEqKind.eq self1.task.kind
                task.Kind.Sign
            let i5 ← if b2
                     then ok attempts
                     else ok 1#usize
            ok (some w, i5)
          else ok (self1.shadow, self1.live)
        let i4 ← work.opens self1.task 0#usize
        let i5 ← i3 * i4
        let self2 ←
          coordinator.Coordinator.new_round
            {
              self1
                with
                members := dealers,
                headers := v,
                seals := v1,
                view := a,
                shadow := o,
                live := i3
            } i5
        let i6 := alloc.vec.Vec.len self2.request.active
        let i7 ← 2#usize * self2.shape.f
        if i6 <= i7
        then coordinator.Coordinator.fail self2
        else
          let own2 ←
            coordinator.Coordinator.dealt_loop2
              { start := 0#usize, «end» := d } self2.request.active
              self2.request.blocks own1
          let b2 ←
            task.Kind.Insts.CoreCmpPartialEqKind.eq self2.task.kind
              task.Kind.Reshare
          let next ←
            if b2
            then ok coordinator.Stage.EchoView
            else ok coordinator.Stage.Products
          coordinator.Coordinator.send self2 common own2 next
    else
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ message.TEST ] : Array
          Std.U8 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let s := alloc.vec.Vec.deref dealers
      let ret1 ← wire.put_parties ret s
      let own ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) d
      let (v, v1, common, own1) ←
        coordinator.Coordinator.dealt_loop3 { start := 0#usize, «end» := d }
          self1.task.kind self1.task.committee.f self1.task.committee.t
          self1.task.committee.label self1.task.committee.origin
          self1.task.committee.parent self1.task.committee.keys
          self1.task.committee.links self1.task.sharing self1.task.attempts
          self1.task.at_once self1.task.form self1.task.target self1.book
          self1.stage self1.shape.session self1.shape.listed self1.shape.spare
          self1.shape.objections self1.shape.f self1.shape.len self1.newcomers
          self1.members self1.headers self1.seals self1.objections self1.log
          self1.seen self1.sent self1.away self1.behind self1.view
          self1.idle_view self1.side self1.lacking self1.held self1.vouched
          self1.shadow self1.live self1.left self1.sums self1.request 
          self1.d self1.first self1.tried self1.mu self1.challenges self1.psi
          self1.doubts self1.rho self1.made self1.givers self1.gifts answers
          dealers places d ret1 own
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) common { start := 1#usize }
      let i2 ← deal.Shape.header_len self1.shape
      let a ← task.Task.first_view self1.task self1.shape.session s1 i2
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          task.Kind.Insts.CoreCmpPartialEqKind self1.task.kind
          task.Kind.Reshare
      let (o, i3) ←
        if b1
        then
          do
          let i4 ← task.Task.work_values self1.task
          let zeros ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i4
          let s2 := alloc.vec.Vec.deref zeros
          let w ← work.Work.new self1.task attempts s2 0#usize
          let b2 ←
            task.Kind.Insts.CoreCmpPartialEqKind.eq self1.task.kind
              task.Kind.Sign
          let i5 ← if b2
                   then ok attempts
                   else ok 1#usize
          ok (some w, i5)
        else ok (self1.shadow, self1.live)
      let i4 ← work.opens self1.task 0#usize
      let i5 ← i3 * i4
      let self2 ←
        coordinator.Coordinator.new_round
          {
            self1
              with
              members := dealers,
              headers := v,
              seals := v1,
              view := a,
              shadow := o,
              live := i3
          } i5
      let i6 := alloc.vec.Vec.len self2.request.active
      let i7 ← 2#usize * self2.shape.f
      if i6 <= i7
      then coordinator.Coordinator.fail self2
      else
        let own2 ←
          coordinator.Coordinator.dealt_loop4 { start := 0#usize, «end» := d }
            self2.request.active self2.request.blocks own1
        let b2 ←
          task.Kind.Insts.CoreCmpPartialEqKind.eq self2.task.kind
            task.Kind.Reshare
        let next ←
          if b2
          then ok coordinator.Stage.EchoView
          else ok coordinator.Stage.Products
        coordinator.Coordinator.send self2 common own2 next

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::rejoin]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.rejoin_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.lacking k
    let self1 ← coordinator.Coordinator.name self i
    ok (cont (iter1, self1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::rejoin]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.rejoin_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.rejoin_loop0.body iter1
      self1)
    (iter, self)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::rejoin]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.rejoin_loop1.body
  (late : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (held : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) (a : Std.Usize)
  (b : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) ×
    (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec
    (Std.U32 × (alloc.vec.Vec Std.U8))) × Std.Usize × Std.Usize) (alloc.vec.Vec
    (Std.U32 × (alloc.vec.Vec Std.U8))))
  := do
  let i := alloc.vec.Vec.len held
  if a < i
  then
    let i1 := alloc.vec.Vec.len late
    if b = i1
    then
      let (i2, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
          (alloc.vec.Vec Std.U8))) held a
      let ((i3, v), index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.U32
          × (alloc.vec.Vec Std.U8))) held a
      let (v1, v2) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
      let out1 ← alloc.vec.Vec.push out (i2, v1)
      let a1 ← a + 1#usize
      let held1 := index_mut_back (i3, v2)
      ok (cont (late, held1, out1, a1, b))
    else
      let i2 := alloc.vec.Vec.len held
      if a < i2
      then
        let (i3, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            (alloc.vec.Vec Std.U8))) held a
        let (i4, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            (alloc.vec.Vec Std.U8))) late b
        if i3 < i4
        then
          let (i5, _) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32
              × (alloc.vec.Vec Std.U8))) held a
          let ((i6, v), index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Std.U32 × (alloc.vec.Vec Std.U8))) held a
          let (v1, v2) ←
            core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
          let out1 ← alloc.vec.Vec.push out (i5, v1)
          let a1 ← a + 1#usize
          let held1 := index_mut_back (i6, v2)
          ok (cont (late, held1, out1, a1, b))
        else
          let (i5, _) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32
              × (alloc.vec.Vec Std.U8))) late b
          let ((i6, v), index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Std.U32 × (alloc.vec.Vec Std.U8))) late b
          let (v1, v2) ←
            core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
          let out1 ← alloc.vec.Vec.push out (i5, v1)
          let b1 ← b + 1#usize
          let late1 := index_mut_back (i6, v2)
          ok (cont (late1, held, out1, a, b1))
      else
        let (i3, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            (alloc.vec.Vec Std.U8))) late b
        let ((i4, v), index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Std.U32 × (alloc.vec.Vec Std.U8))) late b
        let (v1, v2) ←
          core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
        let out1 ← alloc.vec.Vec.push out (i3, v1)
        let b1 ← b + 1#usize
        let late1 := index_mut_back (i4, v2)
        ok (cont (late1, held, out1, a, b1))
  else
    let i1 := alloc.vec.Vec.len late
    if b < i1
    then
      let i2 := alloc.vec.Vec.len late
      if b = i2
      then
        let (i3, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            (alloc.vec.Vec Std.U8))) held a
        let ((i4, v), index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Std.U32 × (alloc.vec.Vec Std.U8))) held a
        let (v1, v2) ←
          core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
        let out1 ← alloc.vec.Vec.push out (i3, v1)
        let a1 ← a + 1#usize
        let held1 := index_mut_back (i4, v2)
        ok (cont (late, held1, out1, a1, b))
      else
        let i3 := alloc.vec.Vec.len held
        if a < i3
        then
          let (i4, _) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32
              × (alloc.vec.Vec Std.U8))) held a
          let (i5, _) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32
              × (alloc.vec.Vec Std.U8))) late b
          if i4 < i5
          then
            let (i6, _) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (Std.U32 × (alloc.vec.Vec Std.U8))) held a
            let ((i7, v), index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Std.U32 × (alloc.vec.Vec Std.U8))) held a
            let (v1, v2) ←
              core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
            let out1 ← alloc.vec.Vec.push out (i6, v1)
            let a1 ← a + 1#usize
            let held1 := index_mut_back (i7, v2)
            ok (cont (late, held1, out1, a1, b))
          else
            let (i6, _) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (Std.U32 × (alloc.vec.Vec Std.U8))) late b
            let ((i7, v), index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Std.U32 × (alloc.vec.Vec Std.U8))) late b
            let (v1, v2) ←
              core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
            let out1 ← alloc.vec.Vec.push out (i6, v1)
            let b1 ← b + 1#usize
            let late1 := index_mut_back (i7, v2)
            ok (cont (late1, held, out1, a, b1))
        else
          let (i4, _) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32
              × (alloc.vec.Vec Std.U8))) late b
          let ((i5, v), index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              (Std.U32 × (alloc.vec.Vec Std.U8))) late b
          let (v1, v2) ←
            core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
          let out1 ← alloc.vec.Vec.push out (i4, v1)
          let b1 ← b + 1#usize
          let late1 := index_mut_back (i5, v2)
          ok (cont (late1, held, out1, a, b1))
    else ok (done out)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::rejoin]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.rejoin_loop1
  (late : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (held : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) (a : Std.Usize)
  (b : Std.Usize) :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (late1, held1, out1, a1, b1) =>
      coordinator.Coordinator.rejoin_loop1.body late1 held1 out1 a1 b1)
    (late, held, out, a, b)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::rejoin]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.rejoin
  (self : coordinator.Coordinator)
  (late : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) :
  Result ((alloc.vec.Vec (Std.U32 × (alloc.vec.Vec Std.U8))) ×
    coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.lacking
  let self1 ←
    coordinator.Coordinator.rejoin_loop0 { start := 0#usize, «end» := i } self
  let (held, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Std.U32 ×
      (alloc.vec.Vec Std.U8))) self1.held
  let out ←
    coordinator.Coordinator.rejoin_loop1 late held (alloc.vec.Vec.new (Std.U32
      × (alloc.vec.Vec Std.U8))) 0#usize 0#usize
  ok (out, { self1 with side := coordinator.Side.None, held := v })

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::ended]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.ended
  (self : coordinator.Coordinator) (reply : Option (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  match reply with
  | none => ok false
  | some bytes =>
    let i := alloc.vec.Vec.len bytes
    if i = 1#usize
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          bytes 0#usize
      if i1 = message.DONE
      then
        core.cmp.PartialEq.ne.trait_default
          task.Kind.Insts.CoreCmpPartialEqKind self.task.kind task.Kind.Keygen
      else ok false
    else ok false

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::signature_of]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.signature_of
  (self : coordinator.Coordinator) (k : Std.Usize)
  (reply : Option (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match reply with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some bytes =>
    let i := alloc.vec.Vec.len bytes
    let i1 ← 1#usize + task.ID_SIG_BYTES
    if i = i1
    then
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          bytes 0#usize
      if i2 = message.ATTESTED
      then
        let party ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            self.vouched.senders k
        let what ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) self.vouched.statements k
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) bytes { start := 1#usize }
        let b ←
          task.Committee.signed self.task.committee party message.STATEMENT
            what s
        if b
        then
          let s1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
              Std.U8) bytes { start := 1#usize }
          alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        else ok (alloc.vec.Vec.new Std.U8)
      else ok (alloc.vec.Vec.new Std.U8)
    else ok (alloc.vec.Vec.new Std.U8)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::attested]: loop body 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.attested_loop0.body
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (signers : alloc.vec.Vec Std.U32) (signatures : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
    (coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, signers, signatures))
  | some k =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.vouched.senders k
    let (_, o1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        (Option (alloc.vec.Vec Std.U8)))) replies k
    let signature ← coordinator.Coordinator.signature_of self k o1
    let b ← alloc.vec.Vec.is_empty Global signature
    if b
    then
      let (_, o2) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
          (Option (alloc.vec.Vec Std.U8)))) replies k
      let b1 ← coordinator.Coordinator.ended self o2
      if b1
      then
        let i ← lift (UScalar.cast .Usize party)
        let i1 ← i - 1#usize
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            self.book.gone i1
        let v := index_mut_back true
        ok (cont (iter1, { self with book := { self.book with gone := v } },
          signers, signatures))
      else
        let (_, o3) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
            (Option (alloc.vec.Vec Std.U8)))) replies k
        let b2 := core.option.Option.is_some o3
        if b2
        then
          let self1 ← coordinator.Coordinator.name self party
          ok (cont (iter1, self1, signers, signatures))
        else
          let i ← lift (UScalar.cast .Usize party)
          let i1 ← i - 1#usize
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Bool) self.book.silent i1
          let v := index_mut_back true
          ok (cont (iter1,
            { self with book := { self.book with silent := v } }, signers,
            signatures))
    else
      let signers1 ← alloc.vec.Vec.push signers party
      let s := alloc.vec.Vec.deref signature
      let signatures1 ←
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 signatures s
      ok (cont (iter1, self, signers1, signatures1))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::attested]: loop 0:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.attested_loop0
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8))))
  (signers : alloc.vec.Vec Std.U32) (signatures : alloc.vec.Vec Std.U8) :
  Result (coordinator.Coordinator × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, self1, signers1, signatures1) =>
      coordinator.Coordinator.attested_loop0.body replies iter1 self1 signers1
      signatures1)
    (iter, self, signers, signatures)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::attested]: loop body 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.gyre.coordinator.Coordinator.attested_loop1.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : coordinator.Vouched) (signers : alloc.vec.Vec Std.U32)
  (signatures : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec coordinator.Entry) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Entry)) ((alloc.vec.Vec coordinator.Entry) ×
    coordinator.Vouched))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v3, v2))
  | some k =>
    let s := alloc.vec.Vec.deref v
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 k
    let l ← wire.place s i
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Entry) v3 v2.entry
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) e.own l
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v4 { «end» := v2.at }
    let own ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let s2 := alloc.vec.Vec.deref signers
    let own1 ← wire.put_parties own s2
    let s3 := alloc.vec.Vec.deref signatures
    let own2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 own1 s3
    let (e1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        coordinator.Entry) v3 v2.entry
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) e1.own l
    let v5 := index_mut_back1 own2
    let v6 := index_mut_back { e1 with own := v5 }
    ok (cont (iter1, v6))

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::attested]: loop 1:
    Source: 'gyre/src/coordinator.rs' -/
@[rust_loop]
def _root_.gyre.coordinator.Coordinator.attested_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec coordinator.Entry) (v2 : alloc.vec.Vec Std.U32)
  (v3 : coordinator.Vouched) (signers : alloc.vec.Vec Std.U32)
  (signatures : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec coordinator.Entry) × coordinator.Vouched)
  := do
  loop
    (fun (iter1, v4) => coordinator.Coordinator.attested_loop1.body v v2 v3
      signers signatures iter1 v4)
    (iter, v1)

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::attested]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.attested
  (self : coordinator.Coordinator)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let i := alloc.vec.Vec.len self.vouched.senders
  let (self1, signers, signatures) ←
    coordinator.Coordinator.attested_loop0 { start := 0#usize, «end» := i }
      self replies (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new Std.U8)
  let i1 := alloc.vec.Vec.len signers
  if i1 < self1.task.committee.t
  then coordinator.Coordinator.fail self1
  else
    let i2 := alloc.vec.Vec.len self1.lacking
    let (v, v1) ←
      coordinator.Coordinator.attested_loop1 { start := 0#usize, «end» := i2 }
        self1.members self1.log self1.lacking self1.vouched signers signatures
    ok (coordinator.Event.Continue,
      { self1 with log := v, side := coordinator.Side.Again, vouched := v1 })

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::needs_signatures]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.needs_signatures
  (self : coordinator.Coordinator) (answers : Std.Usize) : Result Bool := do
  let short : Bool ←
    if answers < self.task.committee.t
    then ok true
    else
      do
      let b ←
        coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
          coordinator.Stage.Seeds
      if b
      then ok true
      else
        coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
          coordinator.Stage.Ends
  if short
  then
    let b ← alloc.vec.Vec.is_empty Global self.lacking
    if b
    then ok false
    else
      let i ← self.vouched.entry + 1#usize
      let i1 := alloc.vec.Vec.len self.log
      ok (i = i1)
  else ok false

/-- [gyre::coordinator::{gyre::coordinator::Coordinator}::incoming]:
    Source: 'gyre/src/coordinator.rs' -/
def _root_.gyre.coordinator.Coordinator.incoming
  (self : coordinator.Coordinator)
  (replies : alloc.vec.Vec (Std.U32 × (Option (alloc.vec.Vec Std.U8)))) :
  Result (coordinator.Event × coordinator.Coordinator)
  := do
  let b ←
    coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
      coordinator.Stage.Idle
  if b
  then ok (coordinator.Event.Ready, self)
  else
    let b1 ←
      coordinator.Stage.Insts.CoreCmpPartialEqStage.eq self.stage
        coordinator.Stage.Over
    if b1
    then ok (coordinator.Event.Failed, self)
    else
      let replies1 ← coordinator.Coordinator.arrange self replies
      let b2 ←
        coordinator.Side.Insts.CoreCmpPartialEqSide.eq self.side
          coordinator.Side.Attest
      if b2
      then coordinator.Coordinator.attested self replies1
      else
        let (answers, self1) ← coordinator.Coordinator.sort self replies1
        let b3 ←
          coordinator.Side.Insts.CoreCmpPartialEqSide.eq self1.side
            coordinator.Side.Again
        if b3
        then
          let (answers1, self2) ← coordinator.Coordinator.rejoin self1 answers
          match self2.stage with
          | coordinator.Stage.Dealing =>
            let s := alloc.vec.Vec.deref answers1
            coordinator.Coordinator.dealt self2 s
          | coordinator.Stage.Answers =>
            let s := alloc.vec.Vec.deref answers1
            coordinator.Coordinator.answered self2 s
          | coordinator.Stage.Products =>
            let s := alloc.vec.Vec.deref answers1
            coordinator.Coordinator.parts self2 s
          | coordinator.Stage.Folding =>
            let s := alloc.vec.Vec.deref answers1
            coordinator.Coordinator.parts self2 s
          | coordinator.Stage.Last =>
            let s := alloc.vec.Vec.deref answers1
            coordinator.Coordinator.parts self2 s
          | coordinator.Stage.EchoView =>
            let b4 ←
              task.Kind.Insts.CoreCmpPartialEqKind.eq self2.task.kind
                task.Kind.Reshare
            let next ←
              if b4
              then ok coordinator.Stage.EchoUse
              else ok coordinator.Stage.Ends
            let s := alloc.vec.Vec.deref answers1
            coordinator.Coordinator.echoes self2 s next
          | coordinator.Stage.Ends =>
            let s := alloc.vec.Vec.deref answers1
            coordinator.Coordinator.ends self2 s
          | coordinator.Stage.Idle =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.in_use self2 s
          | coordinator.Stage.EchoUse =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.in_use self2 s
          | coordinator.Stage.First =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.in_use self2 s
          | coordinator.Stage.Second =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.in_use self2 s
          | coordinator.Stage.Third =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.in_use self2 s
          | coordinator.Stage.Settle =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.in_use self2 s
          | coordinator.Stage.Storing =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.in_use self2 s
          | coordinator.Stage.Giving =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.in_use self2 s
          | coordinator.Stage.Votes =>
            let s := alloc.vec.Vec.deref answers1
            coordinator.Coordinator.relay self2 s message.VOTED
              coordinator.Stage.Seeds
          | coordinator.Stage.Seeds =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.replay self2 s
          | coordinator.Stage.Over =>
            let s := alloc.vec.Vec.deref answers1
            conduct.Coordinator.in_use self2 s
        else
          let i := alloc.vec.Vec.len answers
          let b4 ← coordinator.Coordinator.needs_signatures self1 i
          if b4
          then
            ok (coordinator.Event.Continue,
              { self1 with side := coordinator.Side.Attest, held := answers })
          else
            match self1.stage with
            | coordinator.Stage.Dealing =>
              let s := alloc.vec.Vec.deref answers
              coordinator.Coordinator.dealt self1 s
            | coordinator.Stage.Answers =>
              let s := alloc.vec.Vec.deref answers
              coordinator.Coordinator.answered self1 s
            | coordinator.Stage.Products =>
              let s := alloc.vec.Vec.deref answers
              coordinator.Coordinator.parts self1 s
            | coordinator.Stage.Folding =>
              let s := alloc.vec.Vec.deref answers
              coordinator.Coordinator.parts self1 s
            | coordinator.Stage.Last =>
              let s := alloc.vec.Vec.deref answers
              coordinator.Coordinator.parts self1 s
            | coordinator.Stage.EchoView =>
              let b5 ←
                task.Kind.Insts.CoreCmpPartialEqKind.eq self1.task.kind
                  task.Kind.Reshare
              let next ←
                if b5
                then ok coordinator.Stage.EchoUse
                else ok coordinator.Stage.Ends
              let s := alloc.vec.Vec.deref answers
              coordinator.Coordinator.echoes self1 s next
            | coordinator.Stage.Ends =>
              let s := alloc.vec.Vec.deref answers
              coordinator.Coordinator.ends self1 s
            | coordinator.Stage.Idle =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.in_use self1 s
            | coordinator.Stage.EchoUse =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.in_use self1 s
            | coordinator.Stage.First =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.in_use self1 s
            | coordinator.Stage.Second =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.in_use self1 s
            | coordinator.Stage.Third =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.in_use self1 s
            | coordinator.Stage.Settle =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.in_use self1 s
            | coordinator.Stage.Storing =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.in_use self1 s
            | coordinator.Stage.Giving =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.in_use self1 s
            | coordinator.Stage.Votes =>
              let s := alloc.vec.Vec.deref answers
              coordinator.Coordinator.relay self1 s message.VOTED
                coordinator.Stage.Seeds
            | coordinator.Stage.Seeds =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.replay self1 s
            | coordinator.Stage.Over =>
              let s := alloc.vec.Vec.deref answers
              conduct.Coordinator.in_use self1 s

end gyre
