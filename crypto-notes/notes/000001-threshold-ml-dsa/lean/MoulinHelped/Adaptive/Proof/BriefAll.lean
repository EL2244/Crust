import MoulinHelped.Adaptive.Proof.BriefBox
import MoulinHelped.Adaptive.Proof.BriefFactor
import MoulinHelped.Adaptive.Proof.BriefLie
import MoulinHelped.Adaptive.Proof.BriefMoves
import MoulinHelped.Adaptive.Proof.BriefRules
/-! # Rounds of four in the game with a buffer -/
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive
open Queue
theorem briefsHeld : BriefsHeld := briefsHeld_of factor rules (moves_of lasts caught shows) honest
end MoulinHelped.Adaptive
