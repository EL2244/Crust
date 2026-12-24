import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Engine.WholeAdds
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.KeyTests
open Common.Hop MoulinUnaided.Whole.Parts.Layouts
noncomputable section
namespace Moulin.Proof.Real
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (M O)
open Moulin.Engine.Maj
open Common (Layer Nothing onBelow)
open Common.Hop (lasts)
open Common.Hop (Solver)
open Moulin.Proof.Box (X)
open MoulinUnaided.Whole.Parts.Layouts (tally)
variable {G : Setup} {α : Type} {last : α → State G → X Bool}
variable (hl : ∀ a s, Law.Calls (fun _ => true) (last a s) (1024 + tally s))
include hl
omit hl
theorem brokenAt_calls (a) (s : State G) : Law.Calls (fun _ => true) (brokenAt a s) (1024 + tally s) :=
  calls_le (m := 0) (expand_calls _) (fun _ => trivial) (by unfold tally; omega)
theorem unfitAt_calls (a) (s : State G) : Law.Calls (fun _ => true) (unfitAt a s) (1024 + tally s) :=
  calls_le (m := 0) (expand_calls _) (fun _ => trivial) (by unfold tally; omega)
end Moulin.Proof.Real
