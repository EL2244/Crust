import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Majority.Roster.FlatPlanBase
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Finset Function Common
variable {r r' : ℕ}

theorem Couples.of_eq {β γ : Type} {p p' : PMF β} {q q' : PMF γ} {r} (e : p = p') (e' : q = q') (h : Couples p' q' r) : Couples p q r :=
  e ▸ e' ▸ h

end MoulinUnaided.Whole.Marking
