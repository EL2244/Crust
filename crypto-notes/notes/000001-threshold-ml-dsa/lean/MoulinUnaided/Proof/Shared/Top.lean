import Moulin.Proof.Engine.Form
import Moulin.Proof.Engine.HintTop
import Moulin.Proof.Engine.Tail
import MoulinUnaided.Proof.Shared.Bridge
import MoulinUnaided.Proof.Shared.EndRows
import MoulinUnaided.Proof.Shared.EndSum
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared

theorem whole_of (h2 : Stops) (h4 : Splits) (h5 : Isolates) (h9 : Hops) (h10 : Redraws) : Whole :=
  End.whole End.plants h2 End.draws h4 h5 (Hiding.covers_of Hint.hints) (Hiding.forms_of Hint.hints Tail.tails)
    Tail.tails h9 h10 End.ends
theorem gives_of (h2 : Stops) (h4 : Splits) (h5 : Isolates) (h9 : Hops) (h10 : Redraws) : Realizes :=
  Bridge.gives (whole_of h2 h4 h5 h9 h10)
end MoulinUnaided.Engine.Shared
