import Moulin.Proof.Engine.Form
import Moulin.Proof.Engine.HintTop
import Moulin.Proof.Engine.Tail
import MoulinUnaided.Proof.Shared.LaxBridge
import MoulinUnaided.Proof.Shared.LaxEnd
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Lax

theorem gives_of (h2 : Stops) (h4 : Splits) (h5 : Isolates) (h9 : Hops) (h10 : Redraws) : GivesLax :=
  gives (whole plants h2 draws h4 h5 (Hiding.covers_of Hint.hints) (Hiding.forms_of Hint.hints Tail.tails)
    Tail.tails h9 h10 ends)
end MoulinUnaided.Engine.Shared.Lax
