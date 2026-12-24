import Glaze.Game.Proof.Fixed.BaseDefs
/-! # The bound at the variances of the rows with cells of 11 bits, part 3 of 4 -/
namespace Glaze.Game.Fixed
set_option maxRecDepth 100000

/-- One theorem, so that the checks run in turn and hold the memory of one. -/
theorem underC :
    Under ((14399998720, 5), 58638216178) ∧
    Under ((5208262320, 60), 320876357049) ∧
    Under ((13806248464, 6), 142352064182) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Glaze.Game.Fixed
