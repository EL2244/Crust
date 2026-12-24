import Graupel.Moves.Proof.BlindBox
import Graupel.Moves.Proof.DealtBox
import Graupel.Moves.Proof.SumAll
/-! # Across resharing under adaptive corruption: the step from sums to one ideal signer -/
namespace Graupel.Reshare.Moves.Sums

theorem smudged : Smudged := smudged_of Deal.dealt Blind.blinded
end Graupel.Reshare.Moves.Sums
