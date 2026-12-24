import Refine.MoulinMajority.Join.Read
import Refine.MoulinMajority.Join.Same
import Refine.MoulinMajority.Proof.All
import Refine.MoulinMajority.Witness.Wide
open Refine.Moulin
namespace Refine.MoulinMajority

/-- The code answers as the game on bytes does. -/
theorem same : Matches := matches_of party_all
/-- Each share that the code stores in the game reads. -/
theorem allRead : AllRead := allRead_of party_all
/-- The premises of the bounds hold at 2^52 moves, the cap of the figure. -/
theorem premisesAtFullSize : WideMet := wideMet
end Refine.MoulinMajority
