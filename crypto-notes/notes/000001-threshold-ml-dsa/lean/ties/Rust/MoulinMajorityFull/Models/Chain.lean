import Rust.MoulinMajorityFull.Models.Line
import Rust.MoulinMajorityFull.Types.LinkLine
/-! # The model of a run that waits between messages

A chain is a run and the answers that its line has had. A step runs the translated code from its start on these
answers and the new one, and stands where the line stopped. This reads the executor of link/line.rs on four premises,
which the calls of participant.rs meet by reading: the first step gets no answer, each later step gets one, no step
follows the end, and each step gets the host on which the chain was made.

Where a premise fails, model and Rust part. Rust binds the process when the chain is made, and the model reads the
host of each step. A step after the end panics in Rust, and the model gives NoRun or the old result. A first step with
an answer ends in Source in the model, and Rust goes on. A later step with no answer gives NoRun and changes nothing
in both. Rust also tests after each step that no guard has tripped and no draw has run out of its stream. The model
does not, since its hold fails and its spend does not return. -/
open Common
open Aeneas Aeneas.Std Result Refine.MoulinMajorityFull

/-- The model's chain, and whether it has taken a step. -/
structure moulin_majority_full.participant.host.Chain (Done : Type) where
  (c : Refine.MoulinMajorityFull.Chain (Line → Result (core.result.Result Done End × Line))) (started : Bool)

namespace moulin_majority_full.participant.host.Chain
variable {Done : Type}
/-- An outgoing message of the model as Rust's. It fails unless the length fits a word. -/
def sentOf : Option Bytes → Result (Option (alloc.vec.Vec U8))
  | none => ok none
  | some b => do let v ← _root_.Rust.vec b; ok (some v)
/-- One step of the run on an answer. -/
def run (self : Chain Done) (host : Host) (got : Option (Option link.Reply)) :
    Result (core.result.Result (link.line.Stand (Option (alloc.vec.Vec U8)) Done) End × Chain Done × Host) :=
  if self.started && got.isNone then ok (.Err .NoRun, self, host) else do
  let (s, c, h) ← Chain.step (fun f l => f l) self.c host (got.map link.line.got)
  match s with
  | .waiting m => do let m ← sentOf m; ok (.Ok (.Waiting m), ⟨c, true⟩, h)
  | .done o => ok (.Ok (.Done o), ⟨c, true⟩, h)
  | .ended e => ok (.Err e, ⟨c, true⟩, h)
/-- What the run left as it ended early. The slot is then empty. -/
def left (self : Chain Done) : Result (Option (Option (alloc.vec.Vec U8)) × Chain Done) :=
  match self.c.left with
  | some m => do let v ← sentOf m; ok (some v, { self with c := { self.c with left := none } })
  | none => ok (none, self)
end moulin_majority_full.participant.host.Chain
