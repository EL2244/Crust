import Block.Engine.Proof.Form
import Block.Engine.Proof.HintTop
import Block.Engine.Proof.Shared.Bridge
import Block.Engine.Proof.Shared.EndRows
import Block.Engine.Proof.Shared.EndSum
import Block.Engine.Proof.Tail
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine.Shared

theorem whole_of (h2 : Stops) (h4 : Splits) (h5 : Isolates) (h9 : Hops) (h10 : Redraws) : Whole :=
  End.whole End.plants h2 End.draws h4 h5 (Hiding.covers_of Hint.hints) (Hiding.forms_of Hint.hints Tail.tails)
    Tail.tails h9 h10 End.ends
theorem gives_of (h2 : Stops) (h4 : Splits) (h5 : Isolates) (h9 : Hops) (h10 : Redraws) : Realizes :=
  Bridge.gives (whole_of h2 h4 h5 h9 h10)
end MoulinBlock.Engine.Shared
