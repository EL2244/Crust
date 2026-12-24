import Ogive.Proof.Adaptive.ThreeTop
import Ogive.Proof.Adaptive.Cells
import Ogive.Proof.Adaptive.Costs
import Ogive.Proof.Adaptive.Sums
/-! # Three signers under adaptive corruption: the claims -/
namespace Ogive.Three.Adaptive
theorem guesses : Guess := guess_of Adaptive.goals sums moves cells follows
theorem covers : Covers := covers_of Adaptive.goals sums moves cells leads
theorem unforgeable (static : Three.Unforgeable) : Unforgeable := unforgeable_of guesses costs static
theorem inNumbers (static : Three.InNumbers) : InNumbers := inNumbers_of guesses costs static
end Ogive.Three.Adaptive
