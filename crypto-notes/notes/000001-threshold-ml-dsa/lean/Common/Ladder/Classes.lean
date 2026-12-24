import Common.Ladder.Proof.Classes
/-! # The Rényi factor for Gaussians with the classes averaged -/
namespace Common.Ladder.Classes

/-- The Renyi clause of the reduction from Hint-MLWE holds with any bounds on the class sums at all centres. -/
theorem hintClasses : HintClasses := Ladder.hintClasses
/-- The plain factor of that reduction holds with any bounds on the class masses at all centres. -/
theorem hintMasses : HintMasses := Ladder.hintMasses
/-- The bits lost by that factor at five widths from 4 to 7. -/
theorem massSizes : MassSizes := Ladder.massSizes
/-- The class sums of a Gaussian in closed form, with the true exponent at large orders. -/
theorem sharpSum : SharpSum := Ladder.sharpSum
/-- The Renyi clauses for Gaussian MLWE, Gaussian keys and Hint-MLWE with that exponent. -/
theorem sharpRenyi : SharpRenyi := Ladder.sharpRenyi
/-- The bits lost at six widths from 3.5 to 7. -/
theorem sharpSizes : SharpSizes := Ladder.sharpSizes
/-- The widths up to which each bound is void, and the widths at which it has content. -/
theorem lowWidths : LowWidths := Ladder.lowWidths
end Common.Ladder.Classes
