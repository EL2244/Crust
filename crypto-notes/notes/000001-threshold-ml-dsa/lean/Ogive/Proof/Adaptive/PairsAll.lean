import Ogive.Proof.Adaptive.PairsFollows
import Ogive.Proof.Adaptive.PairsLeads
import Ogive.Proof.Adaptive.Costs
import Ogive.Proof.Adaptive.Sums
/-! # Two pairs under adaptive corruption: the claims -/
namespace Ogive.Pairs.Adaptive
theorem guesses : Guess := guess_of Adaptive.goals sums moves follows
theorem covers : Covers := covers_of Adaptive.goals sums moves leads
theorem unforgeable (static : Pairs.Unforgeable) : Unforgeable := unforgeable_of guesses costs static
theorem inNumbers (static : Pairs.InNumbers) : InNumbers := inNumbers_of guesses costs static
end Ogive.Pairs.Adaptive
