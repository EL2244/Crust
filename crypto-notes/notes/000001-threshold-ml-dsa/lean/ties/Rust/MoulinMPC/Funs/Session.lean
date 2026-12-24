-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Channel
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Gather
import Rust.MoulinMPC.Funs.Parties
import Rust.MoulinMPC.Funs.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::session::Session::served]:
    Source: 'moulin/mpc/src/session.rs' -/
@[trait_default]
def _root_.moulin_mpc.session.Session.served.default
  {Self : Type} {Clause0_Context : Type} (Clause0_AtParty : Type)
  (Clause0_AtCoordinator : Type) (self : Self) (_context : Clause0_Context) :
  Result Bool
  := do
  ok true

/-- [moulin_mpc::session::advance]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.advance
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator) (session1 : S)
  (context : Clause0_Context) (incoming : Slice Std.U8) :
  Result ((core.result.Result (session.Step Clause0_AtParty) error.Abort) × S)
  := do
  let (c, channel_back) ← SessionInst.channel session1
  let (r, c1) ← channel.Channel.receive c incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let session2 := channel_back c1
    let (r1, session3) ← SessionInst.step session2 context val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | session.Next.Round round =>
        let (c2, channel_back1) ← SessionInst.channel session3
        let (o, c3) ← channel.Channel.send c2 round
        match o with
        | none =>
          let session4 := channel_back1 c3
          ok (core.result.Result.Ok session.Step.Listen, session4)
        | some message =>
          let session4 := channel_back1 c3
          ok (core.result.Result.Ok (session.Step.Send message), session4)
      | session.Next.Store bytes round =>
        let (c2, channel_back1) ← SessionInst.channel session3
        let (o, c3) ← channel.Channel.send c2 round
        let r2 ← error.due o
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let session4 := channel_back1 c3
          ok (core.result.Result.Ok (session.Step.Store bytes val2), session4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (session.Step Clause0_AtParty) (core.convert.FromSame
              error.Abort) residual
          let session4 := channel_back1 c3
          ok (r3, session4)
      | session.Next.Last round =>
        let (c2, channel_back1) ← SessionInst.channel session3
        let v ← channel.Channel.message c2 round
        let session4 := channel_back1 c2
        ok (core.result.Result.Ok (session.Step.Last v), session4)
      | session.Next.Done =>
        let (r2, session4) ← SessionInst.party_result session3
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (session.Step.Done val2), session4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (session.Step Clause0_AtParty) (core.convert.FromSame
              error.Abort) residual
          ok (r3, session4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Step Clause0_AtParty) (core.convert.FromSame error.Abort)
          residual
      ok (r2, session3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Step Clause0_AtParty) (core.convert.FromSame error.Abort)
        residual
    let session2 := channel_back c1
    ok (r1, session2)

/-- [moulin_mpc::session::goes_on]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.goes_on
  {T : Type} (step : core.result.Result (session.Step T) error.Abort) :
  Result Bool
  := do
  match step with
  | core.result.Result.Ok s =>
    match s with
    | session.Step.Send _ => ok true
    | session.Step.Listen => ok true
    | session.Step.Store _ _ => ok true
    | session.Step.Last _ => ok false
    | session.Step.Done _ => ok false
  | core.result.Result.Err _ => ok false

/-- [moulin_mpc::session::{moulin_mpc::session::Party<S>}::begin]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Party.begin
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator) (session1 : S)
  (first : channel.Round) :
  Result (core.result.Result ((session.Party S) × (alloc.vec.Vec Std.U8))
    error.Abort)
  := do
  let (c, channel_back) ← SessionInst.channel session1
  let (o, c1) ← channel.Channel.send c first
  let r ← error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let session2 := channel_back c1
    ok (core.result.Result.Ok ({ session := (some session2) }, val))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((session.Party S) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      error.Abort) residual

/-- [moulin_mpc::session::{moulin_mpc::session::Party<S>}::served]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Party.served
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator)
  (self : session.Party S) (context : Clause0_Context) :
  Result Bool
  := do
  match self.session with
  | none => ok true
  | some session1 => SessionInst.served session1 context

/-- [moulin_mpc::session::{moulin_mpc::session::Party<S>}::round]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Party.round
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator)
  (self : session.Party S) (context : Clause0_Context)
  (incoming : Slice Std.U8) :
  Result ((core.result.Result (session.Step Clause0_AtParty) error.Abort) ×
    (session.Party S))
  := do
  let b ← session.Party.served SessionInst self context
  let r ← error.check error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, o1) := core.option.Option.take self.session
    let r1 ← error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (step, session1) ← session.advance SessionInst val context incoming
      let b1 ← session.goes_on step
      if b1
      then ok (step, { session := (some session1) })
      else ok (step, { session := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let step ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Step Clause0_AtParty) (core.convert.FromSame error.Abort)
          residual
      ok (step, { session := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let step ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Step Clause0_AtParty) (core.convert.FromSame error.Abort)
        residual
    ok (step, self)

/-- [moulin_mpc::session::{moulin_mpc::session::Replies}::of]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Replies.of
  (landed : channel.Landed) («private» : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  :
  Result session.Replies
  := do
  let p ← channel.Landed.impl.parties landed
  let thin ←
    if p.new > 0#usize
    then channel.Landed.thinned landed
    else ok (alloc.vec.Vec.new Std.U8)
  let s ← channel.Landed.all_common landed
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let p1 ← channel.Landed.impl.parties landed
  let i := alloc.vec.Vec.len p1.signers
  ok { common := v, thin, «private», new := i }

/-- [moulin_mpc::session::{moulin_mpc::session::Replies}::alike]: loop body 0:
    Source: 'moulin/mpc/src/session.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.session.Replies.alike_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (alike : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done alike)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let b ← alloc.vec.Vec.is_empty Global v1
    ok (cont (iter1, alike && b))

/-- [moulin_mpc::session::{moulin_mpc::session::Replies}::alike]: loop 0:
    Source: 'moulin/mpc/src/session.rs' -/
@[rust_loop]
def _root_.moulin_mpc.session.Replies.alike_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (alike : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, alike1) => session.Replies.alike_loop.body v iter1 alike1)
    (iter, alike)

/-- [moulin_mpc::session::{moulin_mpc::session::Replies}::alike]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Replies.alike (self : session.Replies) : Result Bool := do
  let alike ← alloc.vec.Vec.is_empty Global self.thin
  let i := alloc.vec.Vec.len self.private
  session.Replies.alike_loop { start := 0#usize, «end» := i } self.private
    alike

/-- [moulin_mpc::session::{moulin_mpc::session::Replies}::common]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Replies.impl.common
  (self : session.Replies) (place : Std.Usize) : Result (Slice Std.U8) := do
  if place >= self.new
  then ok (alloc.vec.Vec.deref self.thin)
  else ok (alloc.vec.Vec.deref self.common)

/-- [moulin_mpc::session::{moulin_mpc::session::Replies}::private]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Replies.impl.private
  (self : session.Replies) (place : Std.Usize) : Result (Slice Std.U8) := do
  let i := alloc.vec.Vec.len self.private
  if place < i
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.private place
    ok (alloc.vec.Vec.deref v)
  else
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.common { «end» := 0#usize }

/-- [moulin_mpc::session::{moulin_mpc::session::Replies}::to]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Replies.to
  (self : session.Replies) (place : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← session.Replies.impl.common self place
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← session.Replies.impl.private self place
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1

/-- [moulin_mpc::session::{moulin_mpc::session::Coordinator<S>}::begin]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Coordinator.begin
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator) (session1 : S)
  (first : channel.Round) :
  Result (session.Coordinator S)
  := do
  let (c, channel_back) ← SessionInst.channel session1
  let p ← parties.Parties.Insts.CoreCloneClone.clone c.parties
  let gather1 ← gather.Gather.new first.fields p
  let session2 := channel_back c
  ok { session := session2, gather := (some gather1), last := false }

/-- [moulin_mpc::session::{moulin_mpc::session::Coordinator<S>}::owing]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Coordinator.owing
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator)
  (self : session.Coordinator S) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  match self.gather with
  | none => ok (alloc.vec.Vec.new Std.Usize)
  | some gather1 => gather.Gather.owing gather1

/-- [moulin_mpc::session::{moulin_mpc::session::Coordinator<S>}::take]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Coordinator.take
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator)
  (self : session.Coordinator S) (place : Std.Usize) (message : Slice Std.U8) :
  Result ((core.result.Result Unit error.Abort) × (session.Coordinator S))
  := do
  match self.gather with
  | none => ok (core.result.Result.Err error.Abort.OutOfTurn, self)
  | some gather1 =>
    let (r, gather2) ← gather.Gather.take gather1 place message
    ok (r, { self with gather := (some gather2) })

/-- [moulin_mpc::session::{moulin_mpc::session::Coordinator<S>}::open]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Coordinator.open
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator)
  (self : session.Coordinator S) (round : channel.Round) (last : Bool) :
  Result ((Option Clause0_AtCoordinator) × (session.Coordinator S))
  := do
  let (c, channel_back) ← SessionInst.channel self.session
  let p ← parties.Parties.Insts.CoreCloneClone.clone c.parties
  let g ← gather.Gather.new round.fields p
  let t := channel_back c
  ok (none, { session := t, gather := (some g), last })

/-- [moulin_mpc::session::{moulin_mpc::session::Coordinator<S>}::readers]: loop body 0:
    Source: 'moulin/mpc/src/session.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.session.Coordinator.readers_loop.body
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some place =>
    let places1 ← alloc.vec.Vec.push places place
    ok (cont (iter1, places1))

/-- [moulin_mpc::session::{moulin_mpc::session::Coordinator<S>}::readers]: loop 0:
    Source: 'moulin/mpc/src/session.rs' -/
@[rust_loop]
def _root_.moulin_mpc.session.Coordinator.readers_loop
  (iter : core.ops.range.Range Std.Usize) (places : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, places1) => session.Coordinator.readers_loop.body iter1
      places1)
    (iter, places)

/-- [moulin_mpc::session::{moulin_mpc::session::Coordinator<S>}::readers]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Coordinator.readers
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator)
  (self : session.Coordinator S) (landed : channel.Landed) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  if self.last
  then ok (alloc.vec.Vec.new Std.Usize)
  else
    let p ← channel.Landed.impl.parties landed
    let s ← channel.Landed.impl.fields landed
    let s1 ← wire.readers s
    let group ← parties.Parties.places p s1
    session.Coordinator.readers_loop group (alloc.vec.Vec.new Std.Usize)

/-- [moulin_mpc::session::{moulin_mpc::session::Coordinator<S>}::close]:
    Source: 'moulin/mpc/src/session.rs' -/
def _root_.moulin_mpc.session.Coordinator.close
  {S : Type} {Clause0_Context : Type} {Clause0_AtParty : Type}
  {Clause0_AtCoordinator : Type} (SessionInst : session.Session S
  Clause0_Context Clause0_AtParty Clause0_AtCoordinator)
  (self : session.Coordinator S) (context : Clause0_Context) :
  Result ((core.result.Result (session.Turn Clause0_AtCoordinator) error.Abort)
    × (session.Coordinator S))
  := do
  let v ← session.Coordinator.owing SessionInst self
  let b ← alloc.vec.Vec.is_empty Global v
  let r ← error.check error.Abort.OutOfTurn b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (o, o1) := core.option.Option.take self.gather
    let r1 ← error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ← gather.Gather.products val
      let handed ← SessionInst.hand_out self.session s
      let (landed, «private») ← gather.Gather.close val handed
      let readers ←
        session.Coordinator.readers SessionInst { self with gather := o1 }
          landed
      let replies ← session.Replies.of landed «private»
      let (c, channel_back) ← SessionInst.channel self.session
      let c1 ← channel.Channel.absorb c landed
      let t := channel_back c1
      let (r2, t1) ← SessionInst.step t context landed
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | session.Next.Round round =>
          let (done1, self1) ←
            session.Coordinator.open SessionInst
              { self with session := t1, gather := o1 } round false
          ok (core.result.Result.Ok { readers, replies, done := done1 }, self1)
        | session.Next.Store _ round =>
          let (done1, self1) ←
            session.Coordinator.open SessionInst
              { self with session := t1, gather := o1 } round false
          ok (core.result.Result.Ok { readers, replies, done := done1 }, self1)
        | session.Next.Last round =>
          let (done1, self1) ←
            session.Coordinator.open SessionInst
              { self with session := t1, gather := o1 } round true
          ok (core.result.Result.Ok { readers, replies, done := done1 }, self1)
        | session.Next.Done =>
          let (r3, t2) ← SessionInst.coordinator_result t1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            ok (core.result.Result.Ok
              { readers, replies, done := (some val2) },
              { self with session := t2, gather := o1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (session.Turn Clause0_AtCoordinator) (core.convert.FromSame
                error.Abort) residual
            ok (r4, { self with session := t2, gather := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (session.Turn Clause0_AtCoordinator) (core.convert.FromSame
            error.Abort) residual
        ok (r3, { self with session := t1, gather := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (session.Turn Clause0_AtCoordinator) (core.convert.FromSame
          error.Abort) residual
      ok (r2, { self with gather := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (session.Turn Clause0_AtCoordinator) (core.convert.FromSame
        error.Abort) residual
    ok (r1, self)

end moulin_mpc
