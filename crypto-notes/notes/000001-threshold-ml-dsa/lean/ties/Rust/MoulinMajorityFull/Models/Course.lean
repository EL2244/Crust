import Rust.MoulinMajorityFull.Funs.CoordinatorRun
import Rust.MoulinMajorityFull.Types.LinkLine
/-! # The models of Course and Replay in coordinator/channel.rs

Each is a run that waits, and its step runs the translated code from its start on all answers so far. A course runs
coordinator::run on a new relay, and a replay runs batch::replayed_on on a link with no host. The coordinator's steps
leave a finding only as they end, so a step that runs them again leaves it once.

*Left out*, as for a party's chain: the tests after a step for a tripped guard and for a spent draw (the model fails
at the first and does not return at the second), a step with no answer at a wait, which Rust refuses and the model
repeats, and a step after the end, which panics in Rust. By reading, no caller makes either step. This takes the first
step of a replay to wait, since Inquiry::start does not read its result. -/
open Rust
open moulin_majority_full.quorum
open Aeneas Aeneas.Std Result Refine.MoulinMajorityFull

namespace moulin_majority_full.coordinator.channel
variable [X : MoulinMajority.Rust.Ext]
/-- A course that has taken no step. -/
def Course.new (group : alloc.sync.Arc Quorum) (start : Array (Array U8 64#usize) 2#usize) (work : Job) : Result Course :=
  ok { group, start, job := work }
/-- Runs the job from its start on all rounds received so far, and stands where the channel stopped or the job ended. -/
def Course.run (c : Course) (inbound : Option Inbound) :
    Result (core.result.Result (link.line.Stand Outbound Finished) End × Course) := do
  let tape := c.tape ++ inbound.toList
  let sid ← Array.index_usize c.start 0#usize
  let digest ← Array.index_usize c.start 1#usize
  let relay ← Relay.new { past := tape } c.group sid digest
  let (r, relay) ← coordinator.run relay c.job
  ok (match relay.channel.out, r with
    | some b, _ => .Ok (.Waiting b)
    | none, .Ok done => .Ok (.Done done)
    | none, .Err e => .Err e, { c with tape, held := relay.channel.left })
/-- Joins and takes the findings that the last step left. -/
def Course.left (c : Course) : Result (plan.Finding × Course) := do
  let none' ← nothing
  let y ← c.held.foldlM join none'
  ok (y, { c with held := [] })
/-- A replay that has taken no step. -/
def Replay.new (task : task.Task) (group : alloc.sync.Arc Quorum) («class» place : Usize) (nonce : alloc.vec.Vec U8)
    (seeds : secret.Secret (alloc.vec.Vec U8)) (keys : alloc.vec.Vec U8)
    (deals : Option (alloc.sync.Arc packed.deal.PackedDeals)) : Result Replay :=
  ok { task, group, «class», place, nonce, seeds, keys, deals }
/-- A reply as a line holds it. -/
def gotOf (r : Option link.Reply) : Got := r.map fun r => (bytes r.common.val.val, bytes r.private.val, r.round.val)
/-- Runs the party's batch from its start on all replies so far, on a line with no host. -/
def Replay.run (p : Replay) (answer : Option (Option link.Reply)) :
    Result (core.result.Result (link.line.Stand (Option (alloc.vec.Vec U8)) Unit) End × Replay) := do
  let tape := p.tape ++ (answer.map gotOf).toList
  let line : Line := { past := tape.map .got, host := none }
  let link ← link.Link.replaying line p.group p.place (alloc.vec.Vec.deref p.keys) p.deals
  let (r, link) ← batch.replayed_on link p.task p.class p.nonce p.seeds
  let p := { p with tape }
  match (show Line from link.line).out, r with
  | some (some m), _ => do
    let m ← vec m
    ok (.Ok (.Waiting (some m)), p)
  | some none, _ => ok (.Ok (.Waiting none), p)
  | none, .Ok _ => ok (.Ok (.Done ()), p)
  | none, .Err e => ok (.Err e, p)
end moulin_majority_full.coordinator.channel
