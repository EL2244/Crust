import Gyre.Async.Proof.Runs.RunDef
import Gyre.Async.Proof.Signing.From
set_option linter.unusedSectionVars false
namespace Gyre.Async
namespace Corrupt
open Gyre.Async.Basic Gyre.Async.JoinRun
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P}

theorem from_of_steps {σ0 σ : State P A} (h0 : σ0.Start) (h : Steps c Faults.none σ0 σ) : c.From Faults.none σ := by
  induction h with
  | refl => exact .refl h0
  | tail _ h ih => exact .tail ih h

end Corrupt
end Gyre.Async
