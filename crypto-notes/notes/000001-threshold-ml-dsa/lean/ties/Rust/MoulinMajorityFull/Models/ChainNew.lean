import Rust.MoulinMajorityFull.Funs.ParticipantRuns
import Rust.MoulinMajorityFull.Models.Chain
/-! # The model of Chain::new

The run forms its link on the line and then runs the translated code of its task, as Chain::new writes it. Forming the
link makes no call on the line. If it gave an error, the run would end there. -/
open Aeneas Aeneas.Std Result Refine.MoulinMajorityFull

namespace moulin_majority_full.participant.host.ChainDone
variable [X : MoulinMajority.Rust.Ext]
/-- The translated run on a line, with the line that its link holds at the end. -/
def runOn (duty : runs.Duty) (l : Line) :
    Result (core.result.Result runs.Done End × Line) := do
  let made ← runs.link_of l duty
  match made with
  | core.result.Result.Ok link => do let (r, link) ← runs.run link duty; ok (r, link.line)
  | core.result.Result.Err e => ok (core.result.Result.Err e, { past := [], host := none, stopped := true })
/-- A chain that has taken no step. -/
def new (_ : host.Host) (duty : runs.Duty) : Result (host.Chain runs.Done) :=
  ok ⟨{ duty := ChainDone.runOn duty }, false⟩
end moulin_majority_full.participant.host.ChainDone
