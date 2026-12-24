import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Engine.Program
import Moulin.Model.Window.Defs
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
variable {G : Setup}

def cast (t : Moulin.Engine.Task G) : List (Party G) := honest t.old ++ honest (t.new \ t.old)
end MoulinUnaided.Engine.Witness
