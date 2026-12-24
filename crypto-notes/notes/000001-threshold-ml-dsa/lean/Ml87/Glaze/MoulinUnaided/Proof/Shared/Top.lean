import Ml87.Glaze.Moulin.Proof.Engine.Form
import Ml87.Glaze.Moulin.Proof.Engine.HintTop
import Ml87.Glaze.Moulin.Proof.Engine.Tail
import Ml87.Glaze.MoulinUnaided.Proof.Shared.Bridge
import Ml87.Glaze.MoulinUnaided.Proof.Shared.EndRows
import Ml87.Glaze.MoulinUnaided.Proof.Shared.EndSum
-- A copy of `MoulinUnaided.Proof.Shared.Top`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared

theorem whole_of (h2 : Stops) (h4 : Splits) (h5 : Isolates) (h9 : Hops) (h10 : Redraws) : Whole :=
  End.whole End.plants h2 End.draws h4 h5 (Hiding.covers_of Hint.hints) (Hiding.forms_of Hint.hints Tail.tails)
    Tail.tails h9 h10 End.ends
theorem gives_of (h2 : Stops) (h4 : Splits) (h5 : Isolates) (h9 : Hops) (h10 : Redraws) : Realizes :=
  Bridge.gives (whole_of h2 h4 h5 h9 h10)
end MoulinUnaided.Engine.Shared
